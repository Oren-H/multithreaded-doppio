import ConLecheX86.F2.Prove.Head.ArmBase
import ConLecheX86.F2.Prove.Head.ArmSteps
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Gen.HideBV
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-! ## Slots' addresses -/

theorem slotAt_toNat {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {i : Nat} (hi : i ≤ 1024) : (slotAt b i).toNat = b.toNat + 128 + 4 * i := by
  simp only [slotAt, Area.off, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

theorem slotAt_inj {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {i j : Nat} (hi : i ≤ 1024) (hj : j ≤ 1024) : slotAt b i = slotAt b j ↔ i = j := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [slotAt_toNat hb hi, slotAt_toNat hb hj] at this; lia
  · rintro rfl; rfl

/-- The slot above. -/
theorem slotAt_succ (b : BitVec 64) (i : Nat) : slotAt b i + 4#64 = slotAt b (i + 1) := by
  have h := slotAt_pred (b := b) (i := i + 1) (by lia)
  rw [Nat.add_sub_cancel] at h
  rw [← h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- Is there room for `n` slots below the slot `i`? -/
theorem slot_room {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) (hl : 266240 ≤ b.toNat) {i n : Nat} (hi : i ≤ 1024) (hn : n ≤ 66592) :
    (slotAt b i - BitVec.ofNat 64 (4 * n)).ult (b + 128#64) = decide (i < n) := by
  have h1 := slotAt_toNat hb hi
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h1, decide_eq_decide]
  lia

theorem slotAt_sub {b : BitVec 64} {i n : Nat} (h : n ≤ i) : slotAt b i - BitVec.ofNat 64 (4 * n) = slotAt b (i - n) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by lia⟩
  simp only [slotAt, Area.off, Nat.add_sub_cancel]
  rw [show 128 + 4 * (j + n) = (128 + 4 * j) + 4 * n by lia, ← BitVec.ofNat_add_ofNat]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem slotAt_shift (b : BitVec 64) {i j k : Nat} (h : j ≤ k) : slotAt b i + (slotAt b j - slotAt b k) = slotAt b i - BitVec.ofNat 64 (4 * (k - j)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by lia⟩
  rw [show j + d - j = d by lia]
  simp only [slotAt, Area.off]
  rw [show 128 + 4 * (j + d) = (128 + 4 * j) + 4 * d by lia, ← BitVec.ofNat_add_ofNat]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem slot_wr [XHost] {b e : BitVec 64} (ha : AreaAcc b) {i : Nat} (hi : i < 1024) (h : IsSlot e b i) : WrOK e 4 := by
  refine ha.1.within ?_
  rw [h.eq]
  have h1 := slotAt_toNat ha.2 (show i ≤ 1024 by lia)
  have h2 := (slotAt b i).isLt
  simp only [BitVec.toNat_sub, h1]
  lia

theorem slot2_wr [XHost] {b e : BitVec 64} (ha : AreaAcc b) {i : Nat} (hi : i < 1024) (h : IsSlot2 e b i) : WrOK e 4 := by
  refine ha.1.within ?_
  rw [h.eq]
  have h1 := slotAt_toNat ha.2 (show i ≤ 1024 by lia)
  have h3 := ha.2
  simp only [BitVec.toNat_sub, BitVec.toNat_add, h1, BitVec.toNat_ofNat]
  lia

theorem rec_wr [XHost] {b e : BitVec 64} (ha : AreaAcc b) {o k m : Nat} (ho : RecIn o) (hk : 4 * k + m ≤ 16) (h : IsRec e b o k) : WrOK e m := by
  refine ha.1.within ?_
  rw [h.eq]
  have h1 := ho.hi; have h3 := ha.2
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem area_congr {b : BitVec 64} {A B : Area} (h1 : A.hp = B.hp) (h2 : A.rc = B.rc) : AreaC b A = AreaC b B := by simp only [AreaC, h1, h2]

/-- The room that a let asks, as the text computes it. -/
theorem let_need (b : BitVec 64) {i k n : Nat} (h : i ≤ k) :
    slotAt b i - (slotAt b k - slotAt b i + BitVec.ofNat 64 n * 4#64 + 4#64) = slotAt b i - BitVec.ofNat 64 (4 * (k - i + 1 + n)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by lia⟩
  rw [show i + d - i = d by lia]
  have e1 : slotAt b (i + d) = slotAt b i + BitVec.ofNat 64 (4 * d) := by
    simp only [slotAt, Area.off]
    rw [show 128 + 4 * (i + d) = (128 + 4 * i) + 4 * d by lia, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc]
  rw [e1]
  have e2 : BitVec.ofNat 64 (4 * (d + 1 + n)) = BitVec.ofNat 64 (4 * d) + BitVec.ofNat 64 n * 4#64 + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  rw [e2]
  generalize slotAt b i = x
  generalize BitVec.ofNat 64 (4 * d) = u
  generalize BitVec.ofNat 64 n * 4#64 = w
  rw [show x + u - x = u by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

section
variable [XHost]

/-! ## Leaving an inner table -/

/-- An exit of an arm's own table to the machine's. -/
theorem exit_out {ι : Type} {C' : Cuts ι} {T : MachineState → Prop} {n' : Nat} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' T) a s M) : ExitS (fun a s' => Runs a s' (C'.Tgt T n')) a s M :=
  fun m hm => runs_trans (h m hm) (fun _ hst => Runs.done (Or.inl hst))

/-! ## What stays -/

/-- The registers that no instruction of an arm changes. -/
structure Rg (t : MachineData) (b : BitVec 64) (q : MachineData) : Prop where
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15

variable {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {wm : WMem (KView.withEnv W)}

theorem Facts.rg {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q) : Rg t b q := ⟨h.rbp, h.rsp, h.df, h.r14, h.r15⟩

/-- The ghost with another area and another header. -/
def G.put (g : G W) (A : Area) (w : HW) : G W := { g with s := { g.s with A := A }, w := w }

/-- **The note stays true** when no slot of the area at or above the arguments' end changes and that end does not go up. -/
theorem noteAt_step {l l' : Lab} (hl : l = .disp ∨ l = .ldisp) {s s' : MS} {w w' : HW} {st st' : Store} {k k' : (KView.withEnv W).Kept}
    (h : NoteAt wm l s w st k) (hA : ∀ i, s.sb ≤ i → i < 1024 → s.A.h i ≠ 0 → s'.A.h i = s.A.h i) (hsb : s'.sb ≤ s.sb) (hnt : w'.nt = w.nt)
    (hg : wm.gen k' = wm.gen k) (hw : wm.walk k' = wm.walk k) (hwf : st.WF2) (hwf' : st'.WF2) (hx : st.Ext st') : NoteAt wm l' s' w' st' k' := by
  have h0 : NoteOK wm s.sb w.nt s.A st k := by rcases hl with rfl | rfl <;> exact h
  have h1 : NoteOK wm s.sb w'.nt s'.A st' k' := by
    rw [hnt]
    intro e he hn
    rw [hg] at hn
    obtain ⟨h5, n, As, h1, h2, h3, h4⟩ := h0 e he hn
    simp only [Area.nSlots] at he
    have hh : ∀ j, j < n → s'.A.h (e - 1 - j) = s.A.h (e - 1 - j) := fun j hj => hA _ (by lia) (by lia) (h2 j hj).1
    have hb := hsBelow_congr (by lia) hh
    refine ⟨by rw [hg]; exact h5, n, As, h1, fun j hj => ?_, ?_, ?_⟩
    · rw [hh j hj]
      obtain ⟨X, hX⟩ := argsDec_slot (by lia) h3 hj
      exact ⟨(h2 j hj).1, by rw [ConLecheX86.Link.Head.lbr_ext hx hX]; exact (h2 j hj).2⟩
    · rw [hb]; exact ConLecheX86.Link.ArgsDec.ext h3 hx
    · rw [hb, hg, hw]; exact h4.ext (by simp [Area.hsBelow]) hwf.toWF h3 hwf'.toWF hx
  cases l' <;> first | trivial | exact h1.mono hsb | exact h1.mono (Nat.zero_le _)

/-- **A step that calls nothing.** -/
theorem Did.same {l l' : Lab} (hl : l = .disp ∨ l = .ldisp) {g : G W} {q₀ : MachineData} (hf : Facts L hs K C wm n y t b M l g q₀) {s' : MS} {w' : HW}
    {q : MachineData} (hr : Rg t b q)
    (hstep : wmStepF2 L (runP K C n y) l g.s g.σ = .ok ((l', s'), g.σ)) (hhead : HeadRegs b g.σ.store g.x.env (runP K C n y) l' s' q)
    (hhw : HwOK (runP K C n y) b l' s' w') (hlive : LiveE g.σ.store s'.t)
    (hA : ∀ i, g.s.sb ≤ i → i < 1024 → s'.A.h i = g.s.A.h i) (hsb : s'.sb ≤ g.s.sb) (hnt : w'.nt = g.w.nt) :
    Did L K C wm n y t b l g l' ⟨s', g.σ, g.x, g.φ, w'⟩ q where
  step := hstep
  paid := by rcases hl with rfl | rfl <;> (intro h; rcases h with h | h <;> cases h)
  round := by rcases hl with rfl | rfl <;> (intro h; cases h)
  rbp := hr.rbp
  rsp := hr.rsp
  df := hr.df
  r14 := hr.r14
  r15 := hr.r15
  head := hhead
  hw := hhw
  rep := hf.rep
  geom := KGeom.refl _
  ext := Store.Ext.refl _
  fuel := Nat.le_refl _
  pads := KPadsKept.refl _ _
  live := hlive
  note := noteAt_step hl hf.note (fun i h1 h2 _ => hA i h1 h2) hsb hnt rfl rfl hf.rep.1.wf2 hf.rep.1.wf2 (Store.Ext.refl _)

theorem _root_.ConLecheX86.F2.Prove.Head.HwOK.next {P : WmP} {l l' : Lab} {s s' : MS} {w : HW} (h : HwOK P b l s w) (hl : l = .disp ∨ l = .ldisp)
    {sb nx c nt lw : BitVec 64} (hmode : s'.mode = s.mode) (hsb : sb = slotAt b s'.sb) (hnx : nx = BitVec.ofNat 64 s'.A.nx) (hu : s'.u = s.u)
    (hc : cntOK l'.looseC s'.c c) (hlw : l' = .ldisp → lw.setWidth 32 = BitVec.ofNat 32 s'.L)
    (he0 : s'.e0 = s.e0 := by rfl) :
    HwOK P b l' s' { w with sb := sb, nx := nx, c := c, nt := nt, l := lw } where
  d := h.d
  want := h.want
  sn := h.sn
  i := h.i
  mode := by rw [hmode]; exact h.mode
  rk := ⟨fun hm => h.rk.1 (hmode ▸ hm), fun hm => by rw [he0]; exact h.rk.2 (hmode ▸ hm)⟩
  sb := fun _ => hsb
  nx := fun _ => hnx
  c := fun _ => hc
  u := fun _ => by
    have := h.u (by rcases hl with rfl | rfl <;> (intro h; cases h))
    rcases this with h1 | ⟨h1, _⟩
    · exact .inl (by rw [hu]; exact h1)
    · rcases hl with rfl | rfl <;> cases h1
  l := hlw

theorem HwOK.c_eq {P : WmP} {l : Lab} {s : MS} {w : HW} (h : HwOK P b l s w) (hl : l = .disp ∨ l = .ldisp) : w.c = BitVec.ofNat 64 s.c := by
  rcases h.c (by rcases hl with rfl | rfl <;> (intro h; cases h)) with h1 | ⟨h1, _⟩
  · exact h1
  · rcases hl with rfl | rfl <;> exact h1.elim

/-! ## What `Safe` says of the head -/

/-- The head's variables stand in its environment: the range is one that is known, and the environment has that many slots, all of the area, none below the
arguments' end. -/
theorem _root_.ConLecheX86.Link.Head.Safe.range {P : WmP} {st : Store} {l : Lab} {s : MS} (hwf : st.WF) (h : Safe P st l s) (hl : l = .disp ∨ l = .ldisp) :
    st.lbr s.t < satLbr ∧ (st.lbr s.t ≠ 0 → st.lbr s.t + s.sb ≤ s.e ∧ s.e ≤ 1024) := by
  have key : ∀ L, HeadR P.fe st s.sb L s → st.lbr s.t < satLbr ∧ (st.lbr s.t ≠ 0 → st.lbr s.t + s.sb ≤ s.e ∧ s.e ≤ 1024) := by
    rintro L ⟨T, T', V, X, h1, h2, h3, h4, h5, -⟩
    refine ⟨h2, fun h0 => ?_⟩
    have hb : T.bvarBound ≤ V.length := by
      rw [← (relOK_safe P.fe).range h3]; exact bounded_iff.mp ((relOK_safe P.fe).bound h4)
    have hl : st.lbr s.t = T.bvarBound := (ConLecheX86.Link.lbr_spec hwf h1).2 h2
    have hV : V ≠ [] := by rintro rfl; simp only [List.length_nil] at hb; lia
    have h6 := EnvR.length_le h5 hV
    obtain ⟨v, hv⟩ : ∃ v, V[0]? = some v := by
      cases V with
      | nil => exact absurd rfl hV
      | cons v V => exact ⟨v, rfl⟩
    have h7 := (EnvR.get h5 hv).2.2
    have h8 : s.e - 1 - 0 < 1024 := by cases h7 <;> assumption
    lia
  rcases hl with rfl | rfl
  · exact key _ h.at'
  · exact key _ h.at'.1

end

end ConLecheX86.F2.Prove.Head
