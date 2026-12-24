import ConLecheX86.F2.Prove.Head.RegRecrChain
import ConLecheX86.F2.Prove.F7.Infer.AppMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

theorem low32_ofNat {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 v)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

/-- The arguments counted by their bytes: one waits. -/
theorem slots_one {b : BitVec 64} {i j : Nat} (h : j ≤ i) (hi : i ≤ 1024) : slotAt b i - slotAt b j = 4#64 ↔ i - j = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by lia⟩
  have e : slotAt b (j + d) - slotAt b j = BitVec.ofNat 64 (4 * d) := by
    simp only [slotAt, Area.off]
    rw [show 128 + 4 * (j + d) = (128 + 4 * j) + 4 * d by lia, ← BitVec.ofNat_add_ofNat]
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, Nat.add_sub_cancel_left]
  constructor
  · intro h1; have := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat] at this; lia
  · rintro rfl; rfl

/-- A free slot stands below the first argument. -/
theorem slots_free {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {i : Nat} (hi : i ≤ 1024) (h : (b + 132#64).ult (slotAt b i) = true) : 1 < i := by
  simp only [BitVec.ult, decide_eq_true_eq] at h
  rw [slotAt_toNat hb hi, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  lia

theorem slots_full {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {i : Nat} (hi : i ≤ 1024) (h : (b + 132#64).ult (slotAt b i) = false) : i ≤ 1 := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  rw [slotAt_toNat hb hi, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  lia

theorem wantGet_some {e : Bool} {fe : EnvV} {p q : Handle} {σ : RState} (h : wantGetH e fe p σ = .ok (some q, σ)) : σ.getW p = some q := by
  have h1 : wantGetH e fe p σ = .ok (if e || !fe.ovl.isEmpty then none else σ.getW p, σ) := rfl
  rw [h1] at h
  have h2 := congrArg Prod.fst (Except.ok.inj h)
  dsimp only at h2
  split at h2
  · cases h2
  · exact h2

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

theorem wpS_rax {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {v : BitVec 64}
    (h : s.regs.rax.toBitVec = v) (hw : wpS p Q E { s with regs := { s.regs with rax := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rax := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

theorem wpS_rdi {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {v : BitVec 64}
    (h : s.regs.rdi.toBitVec = v) (hw : wpS p Q E { s with regs := { s.regs with rdi := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rdi := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

set_option maxHeartbeats 1000000 in
/-- **`kr_x_get` at the memo of the kept forms, called on the way**: nothing changes. -/
theorem wpS_want {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hG : ChainGet W) {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s) {k : Handle}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "kr_x_get").toBitVec)
    (hmem : P ⊢ Mem y R ra t b g') (hdi : s.regs.rdi.toBitVec.toNat = k) (hsi : s.regs.rsi.toBitVec.toNat = 4) (hlk : LiveE g'.σ.store k)
    {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (o : Option Handle), wantGetH y.e y.fe k g'.σ = .ok (o, g'.σ) → (afterCall s s').regs.rax.toBitVec.toNat = o.getD 0 →
      o.getD 0 < 2 ^ 32 → Way wm y t b g g' (afterCall s s') → wpS rest Q E (afterCall s s') (SepProp.Satisfies (Mem y R ra t b g'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨hal, hlo, harea⟩ := h.stk w.rsp (u := 72) (by decide)
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  have hφ := Nat.le_trans (Nat.le_trans w.fuel h.fuel) h.run.top
  refine wpS_callQ (KView.withEnv W) htgt hG.get ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, k⟩
    (F := (HwC b g'.w ∗ AreaC b g'.s.A) ∗ (WFrame ra t ∗ R)) ?_ h14 h15 ⟨hdi, hsi, hlk⟩ trivial w.rep hφ hφ h.run.slack hlo
    (KAcc.of_geom h.acc w.geom) trivial harea hal w.df ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    simp only [Mem, KAt]
    rw [w.rsp]
    xent
  · rintro s' o σ' x' φ' h1 ⟨h2, h3⟩ - - - - - ⟨rfl, rfl, rfl⟩
    refine wpS_conseq ?_ (hret s' o h1 h2 h3 ⟨w.rbp, w.rsp, rfl, w.r14, w.r15, w.rep, w.geom, w.ext, w.fuel, w.pads, w.note⟩)
    intro m hm
    refine Satisfies.mono ?_ hm
    simp only [Mem, KAt]
    rw [w.rsp]
    xent
  · intro ra' a' s' hg hm'
    exact hE _ _ (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg w.r14 w.r15 Kept.intro) (any_absorb (any_absorb hm')))

theorem ent_of_eq {P Q : SepProp} (e : P = Q) : P ⊢ Q := by rw [e]; exact fun _ h => h

theorem sat_of_eq {P Q : SepProp} {m : DataMem} (e : P = Q) (h : m ⊨ Q) : m ⊨ P := by rw [e]; exact h

theorem wpS_of_eq {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (e : P = P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by rw [e]; exact h

/-- **The cells that the chain does not touch.** -/
def ChF (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (x : KImg (KView.withEnv W)) (φ : Nat) (w : HW) : SepProp :=
  (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 y.S x.img.tapp ∗ HotCellsLam2 y.S x.img.tlam ∗ HotCellsPi2 y.S x.img.tpi) ∗
    ((KView.withEnv W).T.cells y.S x.tv ∗ (KView.withEnv W).envCells y.S y.B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ (KView.withEnv W).keptCells y.S y.B x.kept) ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
    ((b ↦₆₄ w.d) ∗ ((b + 8#64) ↦₆₄ w.want) ∗ ((b + 16#64) ↦₆₄ w.sn) ∗ ((b + 24#64) ↦₆₄ w.i) ∗ ((b + 56#64) ↦₆₄ w.nt) ∗ ((b + 64#64) ↦₆₄ w.l) ∗ ((b + 72#64) ↦₆₄ w.w72) ∗
      ((b + 80#64) ↦₆₄ w.w80) ∗ ((b + 88#64) ↦₆₄ w.w88) ∗ ((b + 96#64) ↦₆₄ w.w96) ∗ ((b + 104#64) ↦₆₄ w.mode) ∗ ((b + 112#64) ↦₆₄ w.u) ∗ ((b + 120#64) ↦₆₄ w.rk)) ∗
    (WFrame ra t ∗ R)

/-- **The memory as the chain sees it**: the nodes, three words of the header, the area; the rest in one piece. -/
theorem mem_ch {B : BitVec 64} (hB : B = y.B) (g' : G W) (s' : MS) (sb nx c : BitVec 64) :
    Mem y R ra t b { g' with s := s', w := { g'.w with sb := sb, nx := nx, c := c } } =
      (X86WP.Heap.pointsToWords32 B g'.x.img.us ∗ ((b + 32#64) ↦₆₄ sb) ∗ ((b + 40#64) ↦₆₄ nx) ∗ ((b + 48#64) ↦₆₄ c) ∗ AreaC b s'.A ∗ ChF y R ra t b g'.x g'.φ g'.w) := by
  subst hB
  simp only [Mem, KCells, StoreCells2, HwC, ChF]
  ac_rfl

/-- **The note stays true** when no slot of the area at or above the arguments' end changes. -/
theorem NoteOK.slotsUp {lo : Nat} {nt : BitVec 64} {A A' : Area} {st : Store} {k : (KView.withEnv W).Kept} (h : NoteOK wm lo nt A st k)
    (hh : ∀ i, lo ≤ i → i < 1024 → A'.h i = A.h i) : NoteOK wm lo nt A' st k := by
  intro e he hn
  obtain ⟨h5, n, As, k1, k2, k3, k4⟩ := h e he hn
  simp only [Area.nSlots] at he
  have hh' : ∀ j, j < n → A'.h (e - 1 - j) = A.h (e - 1 - j) := fun j hj => hh _ (by lia) (by lia)
  have hb := hsBelow_congr (by lia) hh'
  exact ⟨h5, n, As, k1, fun j hj => by rw [hh' j hj]; exact k2 j hj, by rw [hb]; exact k3, by rw [hb]; exact k4⟩

/-- The next round's place, behind the store of the argument's slot: another area with the same next record. -/
theorem ChS.slot {g g' : G W} {c : Nat} {s q : MachineData} (h : ChS K C wm n y t b g g' c s) {A' : Area} (hA : A'.Wf) (hnx : A'.nx = g'.s.A.nx)
    (hh : ∀ i, g'.s.sb ≤ i → i < 1024 → A'.h i = g'.s.A.h i) (h1 : q.regs.rbp = s.regs.rbp) (h2 : q.regs.rsp = s.regs.rsp) (h3 : q.df = s.df)
    (h4 : q.regs.r14 = s.regs.r14) (h5 : q.regs.r15 = s.regs.r15) (h6 : q.regs.rax = s.regs.rax) (h7 : q.regs.r13 = s.regs.r13) (h8 : q.regs.r12 = s.regs.r12) :
    ChS K C wm n y t b g { g' with s := { g'.s with A := A' } } c q where
  way := h.way.upd { g'.s with A := A' } g'.w h1 h2 h3 h4 h5 (h.way.note.slotsUp hh)
  awf := hA
  hw := h.hw.area hnx g'.w.nt
  lam := h.lam
  ab := h.ab
  sb := h.sb
  c := h.c
  rax := by rw [h6]; exact h.rax
  r13 := by rw [h7]; exact h.r13
  r12 := by rw [h8]; exact h.r12

set_option maxHeartbeats 4000000 in
/-- **`wm_run__rec_xv`**: the argument has no variable: its slot. -/
theorem r_xv {k : Nat} (hk : XInfixAt code_wm_run k) {T : MachineState → Prop} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .recr g q₀)
    (g' : G W) (c : Nat) (x : Handle) : (chT L K C wm n y R ra t b g).Region T (.xv g' c x) := by
  xenter hk
  obtain ⟨hS, hlt, hcx, hx, heq⟩ := hpre
  obtain rfl := hS.way.rbp
  have hac := h.run.acc
  have hsb := hS.sb
  have hwA := hS.awf
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g'.s.a := ⟨hS.r13⟩
  have ha1 := slot_wr hac (show g'.s.a < 1024 by lia) (IsSlot.here hp1)
  have hxv : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = x := by rw [hcx]; exact low32_ofNat hx
  simp only [Mem] at hmem ⊢
  xrun hk
  xcut (.xs { g' with s := { g'.s with A := g'.s.A.setH g'.s.a x } } c)
  · exact ⟨hS.slot (hwA.setH _ _) rfl (fun i h1 _ => Area.h_setH_ne _ (by lia)) rfl rfl rfl rfl rfl rfl rfl rfl, heq⟩
  · rw [hxv] at hm
    simp only [Mem]
    xsep hm
  all_goals lia

set_option maxHeartbeats 4000000 in
theorem r_x0 {k : Nat} (hk : XInfixAt code_wm_run k) {T : MachineState → Prop} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .recr g q₀)
    (g' : G W) (c : Nat) : (chT L K C wm n y R ra t b g).Region T (.x0 g' c) := by
  xenter hk
  obtain ⟨hS, hab, he, hsb, heq⟩ := hpre
  obtain rfl := hS.way.rbp
  have hac := h.run.acc
  have hwA := hS.awf
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g'.s.a := ⟨hS.r13⟩
  have hp2 : PtrAt s.regs.r12.toBitVec s.regs.rbp.toBitVec (g'.s.sb + 1) := ⟨by rw [hS.r12, he]⟩
  have ha1 := slot_wr hac (show g'.s.a < 1024 by lia) (IsSlot.here hp1)
  have ha2 := slot2_wr hac (show g'.s.a < 1024 by lia) (IsSlot2.here hp1)
  have ha3 := RdOK.of_wr (slot_wr hac (show g'.s.sb < 1024 by lia) (IsSlot.pred hp2 (by lia)))
  have ha4 := RdOK.of_wr (slot2_wr hac (show g'.s.sb < 1024 by lia) (IsSlot2.pred hp2 (by lia)))
  simp only [Mem] at hmem ⊢
  xrun hk
  xcut (.xs { g' with s := { g'.s with A := g'.s.A.copy g'.s.a g'.s.sb } } c)
  · exact ⟨hS.slot (Area.wf_copy hwA _ _) rfl (fun i h1 h2 => Area.h_copy_ne _ (by lia) h2) rfl rfl rfl rfl rfl rfl rfl rfl, heq⟩
  · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
    simp only [Mem]
    xsep hm
  all_goals lia

set_option maxHeartbeats 8000000 in
/-- **The next link's push**, behind the last test: the argument of the form's body into the free slot, the one argument that waited for the environment. -/
theorem xs_push {k : Nat} (hk : XInfixAt code_wm_run k) {T : MachineState → Prop} {n₁ : Nat} {g g' : G W} {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .recr g q₀) {c : Nat} {ty bd H x q : Handle} {s : MachineData} {Q : MachineData → Prop} (w : Way wm y t b g g' s)
    (hwA : g'.s.A.Wf) (hhw : HwOK (runP K C n y) b .disp { g'.s with c := c + 1 } g'.w) (hlt : g'.s.a < g'.s.sb) (hsb : g'.s.sb ≤ 1024) (hc : c + 1 ≤ 4096)
    (hfree : 1 < g'.s.a) (hrm' : g'.s.A.nx ≤ 24848) (hv : g'.σ.store.viewE? g'.s.t = some (.lam ty bd)) (hvb : g'.σ.store.viewE? bd = some (.app H x))
    (hvq : ∃ ty' b', g'.σ.store.viewE? q = some (.lam ty' b'))
    (hlink : ∀ {s'' : MS}, chainPush g'.s q x g'.σ = .ok (s'', g'.σ) → wmStepF2 L (runP K C n y) .recr g.s g.σ = rChain (runP K C n y) c s'' g'.σ)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 q) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 g'.s.t) (hr13 : s.regs.r13.toBitVec = slotAt b g'.s.a)
    (hn₁ : 2 * c + 2 < n₁) :
    wpS (⸨prog|
  movl 8(%r15,%rbx,4), %ecx
  movl 8(%r15,%rcx,4), %ecx
  leaq 4(%r13), %r12
  movq %r13, 32(%rbp)
  subq $4, %r13
  cmpw $0, 2(%r15,%rcx,4)
  je wm_run__rec_xv
  cmpb $1, (%r15,%rcx,4)
  je wm_run__rec_x0
  movq 40(%rbp), %rdx
  movl %ecx, (%rbp,%rdx)
  movq %r12, %r9
  subq %rbp, %r9
  movl %r9d, 4(%rbp,%rdx)
  movq $0, 8(%rbp,%rdx)
  movl $0, (%r13)
  movl %edx, 4096(%r13)
  addq $16, %rdx
  movq %rdx, 40(%rbp)
  jmp wm_run__rec_xs⸩) Q (fun a s' => Runs a s' ((chT L K C wm n y R ra t b g).Tgt T n₁)) s
      (SepProp.Satisfies (Mem y R ra t b { g' with w := { g'.w with c := g'.w.c - 1#64 } })) := by
  obtain rfl := w.rbp
  have hac := h.run.acc
  have hok := w.rep.1
  have h15s : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [h15s]; exact (KAcc.of_geom h.acc w.geom).1.2.1
  have hM := fun (s' : MS) (sb nx c : BitVec 64) => mem_ch (R := R) (ra := ra) (t := t) (b := s.regs.rbp.toBitVec) h15s g' s' sb nx c
  have hwc : g'.w.c = BitVec.ofNat 64 (c + 1) := hhw.c_eq (.inl rfl)
  have hnx : g'.w.nx = BitVec.ofNat 64 g'.s.A.nx := hhw.nx (by intro h; cases h)
  have hnl := hwA.lo
  have hab := Nat.le_of_lt hlt
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  obtain ⟨-, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hbd, -⟩ := nodeLam hok hv
  obtain ⟨-, hspb, hb32⟩ := nodeTag hok hvb
  obtain ⟨-, hx1, -, hlx, -⟩ := nodeApp hok hvb
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  obtain ⟨htx, hspx, hx32⟩ := nodeTag hok hvx
  obtain ⟨hlbx, -⟩ := nodeLbr hok hvx
  have hx64 := ofNat64_toNat hx32
  have hb64 := ofNat64_toNat hb32
  have hbx' : s.regs.rbx.toBitVec.toNat = g'.s.t := by rw [hbx, ofNat64_toNat ht32]
  have h13' : s.regs.r13.toBitVec - 4#64 = slotAt s.regs.rbp.toBitVec (g'.s.a - 1) := by rw [hr13, slotAt_pred (by lia)]
  have h12' : s.regs.r13.toBitVec + 4#64 = slotAt s.regs.rbp.toBitVec (g'.s.a + 1) := by rw [hr13, slotAt_succ]
  refine wpS_of_eq (hM g'.s g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
  have hnext : ∀ (q' : MachineData), q'.regs.rax.toBitVec = BitVec.ofNat 64 q → q'.regs.r13.toBitVec = s.regs.r13.toBitVec - 4#64 →
      q'.regs.r12.toBitVec = s.regs.r13.toBitVec + 4#64 → q'.regs.rbp = s.regs.rbp → q'.regs.rsp = s.regs.rsp → q'.df = false → q'.regs.r14 = s.regs.r14 →
      q'.regs.r15 = s.regs.r15 → ChS K C wm n y t s.regs.rbp.toBitVec g
        { g' with s := { g'.s with t := q, e := g'.s.a + 1, sb := g'.s.a, a := g'.s.a - 1 }, w := { g'.w with sb := s.regs.r13.toBitVec, c := g'.w.c - 1#64 } } c q' :=
    fun q' e1 e2 e3 e4 e5 e6 e7 e8 =>
      { way := w.upd _ _ e4 e5 (e6.trans w.df.symm) e7 e8 (w.note.mono hab)
        awf := hwA
        hw := hhw.next (.inl rfl) rfl hr13 hnx rfl (.inl (by rw [hwc]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by intro h; cases h)
        lam := hvq
        ab := Nat.sub_le _ _
        sb := by show g'.s.a ≤ 1024; lia
        c := by lia
        rax := e1
        r13 := e2.trans h13'
        r12 := e3.trans h12' }
  xstep 2
  refine wpS_rcx (v := BitVec.ofNat 64 bd) ?_ ?_
  · show BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = _
    rw [hbx']; exact zext hbd
  xstep 2
  refine wpS_rcx (v := BitVec.ofNat 64 x) ?_ ?_
  · show BitVec.setWidth 64 (g'.x.img.us.getD ((BitVec.ofNat 64 bd).toNat + 2) 0#32) = _
    rw [hb64]; exact zext hx1
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g'.s.a := ⟨hr13⟩
  have ha1 := slot_wr hac (by lia) (IsSlot.pred hp1 (by lia))
  have ha2 := slot2_wr hac (by lia) (IsSlot2.pred hp1 (by lia))
  have hrI : RecIn g'.s.A.nx := ⟨hnl, hrm', hwA.al⟩
  have hp2 : PtrRec s.regs.rbp.toBitVec g'.w.nx s.regs.rbp.toBitVec g'.s.A.nx := ⟨by rw [hnx]⟩
  have ha3 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w0 hp2)
  have ha4 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w1 hp2)
  have ha5 := rec_wr (m := 8) hac hrI (by lia) (IsRec.w2 hp2)
  have hoe : (BitVec.setWidth 32 (s.regs.r13.toBitVec + 4#64 - s.regs.rbp.toBitVec)).toNat = Area.off (g'.s.a + 1) := by
    rw [h12']
    simp only [slotAt]
    rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off (g'.s.a + 1)) - s.regs.rbp.toBitVec = BitVec.ofNat 64 (Area.off (g'.s.a + 1)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact low32_ofNat (by simp only [Area.off]; lia)
  have hon : (BitVec.setWidth 32 g'.w.nx).toNat = g'.s.A.nx := by rw [hnx]; exact low32_ofNat (by lia)
  have hnx' : g'.w.nx + 16#64 = BitVec.ofNat 64 (g'.s.A.nx + 16) := by rw [hnx, ← BitVec.ofNat_add_ofNat]
  xrun hk
  ·
    rename_i hrx
    have hx0 : g'.σ.store.lbr x = 0 := by rw [← hlbx, ← range0]; rw [hx64] at hrx; exact hrx
    xcut (.xv { g' with s := { g'.s with t := q, e := g'.s.a + 1, sb := g'.s.a, a := g'.s.a - 1 }, w := { g'.w with sb := s.regs.r13.toBitVec, c := g'.w.c - 1#64 } } c x)
    · exact ⟨hnext _ hax rfl rfl rfl rfl w.df rfl rfl, by show g'.s.a - 1 < g'.s.a; lia, rfl, hx32, hlink (chainPush_closed hx0)⟩
    · refine sat_of_eq (hM { g'.s with t := q, e := g'.s.a + 1, sb := g'.s.a, a := g'.s.a - 1 } s.regs.r13.toBitVec g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
    all_goals lia
  ·
    rename_i hrx htx1
    have hx0 : g'.σ.store.lbr x ≠ 0 := by
      intro h0
      rw [← hlbx, ← range0] at h0
      rw [hx64, h0] at hrx; exact absurd hrx (by decide)
    rw [hx64, tag8 (by decide), htx] at htx1
    obtain ⟨j, rfl⟩ := isBvar htx1
    xcut (.x0 { g' with s := { g'.s with t := q, e := g'.s.a + 1, sb := g'.s.a, a := g'.s.a - 1 }, w := { g'.w with sb := s.regs.r13.toBitVec, c := g'.w.c - 1#64 } } c)
    · exact ⟨hnext _ hax rfl rfl rfl rfl w.df rfl rfl, by show g'.s.a - 1 + 1 = g'.s.a; lia, rfl, by show g'.s.a < 1024; lia, hlink (chainPush_bvar hx0 hvx)⟩
    · refine sat_of_eq (hM { g'.s with t := q, e := g'.s.a + 1, sb := g'.s.a, a := g'.s.a - 1 } s.regs.r13.toBitVec g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
    all_goals lia
  ·
    rename_i hrx htx1
    have hx0 : g'.σ.store.lbr x ≠ 0 := by
      intro h0
      rw [← hlbx, ← range0] at h0
      rw [hx64, h0] at hrx; exact absurd hrx (by decide)
    have hnb : ∀ j, vx ≠ .bvar j := by
      rintro j rfl
      have h1 : BitVec.setWidth 8 (g'.x.img.us.getD x 0#32) = 1#8 := (tag8 (by decide)).mpr htx
      rw [hx64, h1] at htx1; exact absurd htx1 (by decide)
    have hW : ((g'.s.A.newRec x (g'.s.a + 1) 0).setRec (g'.s.a - 1) g'.s.A.nx).Wf := by
      have h1 : (((((g'.s.A.setR g'.s.A.nx 0 x).setR g'.s.A.nx 1 (Area.off (g'.s.a + 1))).setR g'.s.A.nx 2 0).setR g'.s.A.nx 3 0).setH (g'.s.a - 1) 0).setP (g'.s.a - 1)
          g'.s.A.nx |>.Wf := (((((hwA.setR _ _ _).setR _ _ _).setR _ _ _).setR _ _ _).setH _ _).setP _ _
      exact ⟨h1.hp, h1.rc, by show Area.recLo ≤ g'.s.A.nx + 16; lia, by show g'.s.A.nx + 16 ≤ Area.recHi + 16; simp only [Area.recHi]; lia,
        by show (g'.s.A.nx + 16) % 16 = 0; have := hwA.al; lia⟩
    xcut (.xs { g' with s := { g'.s with t := q, e := g'.s.a + 1, sb := g'.s.a, a := g'.s.a - 1, A := (g'.s.A.newRec x (g'.s.a + 1) 0).setRec (g'.s.a - 1) g'.s.A.nx },
                        w := { g'.w with sb := s.regs.r13.toBitVec, c := g'.w.c - 1#64, nx := g'.w.nx + 16#64 } } c)
    · refine ⟨?_, hlink (chainPush_rec hx0 hvx hnb)⟩
      exact
      { way := w.upd _ _ rfl rfl rfl rfl rfl ((w.note.mono hab).slotsUp fun i h1 h2 => by
          show (((g'.s.A.newRec x (g'.s.a + 1) 0).setH (g'.s.a - 1) 0).setP (g'.s.a - 1) g'.s.A.nx).h i = _
          rw [Area.h_setP (by simp only [Area.nSlots]; lia), Area.h_setH_ne _ (by lia)]; rfl)
        awf := hW
        hw := hhw.next (.inl rfl) rfl hr13 hnx' rfl (.inl (by rw [hwc]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by intro h; cases h)
        lam := hvq
        ab := Nat.sub_le _ _
        sb := by show g'.s.a ≤ 1024; lia
        c := by lia
        rax := hax
        r13 := h13'
        r12 := h12' }
    · rw [hoe, hon, low32_ofNat hx32] at hm
      refine sat_of_eq (hM { g'.s with t := q, e := g'.s.a + 1, sb := g'.s.a, a := g'.s.a - 1, A := (g'.s.A.newRec x (g'.s.a + 1) 0).setRec (g'.s.a - 1) g'.s.A.nx } s.regs.r13.toBitVec (g'.w.nx + 16#64) (g'.w.c - 1#64)) ?_
      rw [area_congr (A := (g'.s.A.newRec x (g'.s.a + 1) 0).setRec (g'.s.a - 1) g'.s.A.nx) (B := (((((g'.s.A.setR g'.s.A.nx 0 x).setR g'.s.A.nx 1
        (Area.off (g'.s.a + 1))).setR g'.s.A.nx 2 0).setR g'.s.A.nx 3 0).setH (g'.s.a - 1) 0).setP (g'.s.a - 1) g'.s.A.nx) rfl rfl]
      xsep hm
    all_goals lia

set_option maxHeartbeats 8000000 in
/-- **`wm_run__rec_xs`**: a step paid, and one more link, or the end. -/
theorem r_xs {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hG : ChainGet W)
    {post : MachineState → Prop} (hpost : EndsAt t R post) {n₀ : Nat} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .recr g q₀)
    (hms : wmMeas g.σ.store g.φ .recr g.s ≤ n₀ + 1) (g' : G W) (c : Nat) :
    (chT L K C wm n y R ra t b g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.xs g' c) := by
  xenter hk
  obtain ⟨hS, heq⟩ := hpre
  have w := hS.way
  obtain rfl := w.rbp
  have hac := h.run.acc
  have hsb := hS.sb
  have hab := hS.ab
  have hwA := hS.awf
  have hok := w.rep.1
  have h15s : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [h15s]; exact (KAcc.of_geom h.acc w.geom).1.2.1
  obtain ⟨ty, bd, hv⟩ := hS.lam
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hbd, hlbd⟩ := nodeLam hok hv
  have hwc : g'.w.c = BitVec.ofNat 64 c := hS.hw.c_eq (.inl rfl)
  have hwsb : g'.w.sb = slotAt s.regs.rbp.toBitVec g'.s.sb := hS.hw.sb (by intro h; cases h)
  have hnx : g'.w.nx = BitVec.ofNat 64 g'.s.A.nx := hS.hw.nx (by intro h; cases h)
  have hr13 := hS.r13
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have hlam : ∀ (q : MachineData) (P : DataMem → Prop) (c' : Nat), c = c' + 1 → q.regs.rbx.toBitVec = BitVec.ofNat 64 g'.s.t → q.regs.r13 = s.regs.r13 →
      q.regs.r12 = s.regs.r12 → q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      rChain (runP K C n y) c g'.s g'.σ = .ok ((.disp, { g'.s with c := c' }), g'.σ) →
      (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec { g' with s := { g'.s with c := c' }, w := { g'.w with c := g'.w.c - 1#64 } }) →
      ExitS (fun a s' => Runs a s' ((chT L K C wm n y R ra t s.regs.rbp.toBitVec g).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) (2 * c + 1)))
        (Kraken.Labels.label! "wm_run__lam") q P := by
    intro q P c' hc e1 e2 e3 e4 e5 e6 e7 e8 hr hP
    refine rc_exit (exit_arm keeps falls h hms false (.lam ty bd) rfl rfl fun m hm => ⟨{ g' with s := { g'.s with c := c' }, w := { g'.w with c := g'.w.c - 1#64 } }, ?_, hv, hP m hm⟩)
    refine Way.did (w.upd _ _ e4 e5 e6 e7 e8 w.note) (by intro h; cases h) (by intro h; cases h) (heq.trans hr) (by show (g'.σ.store.viewE? _).isSome; rw [hv]; rfl)
      ⟨e1, by show q.regs.r13.toBitVec = _; rw [e2]; exact hS.r13, by show q.regs.r12.toBitVec = _; rw [e3]; exact hS.r12, trivial⟩ ?_
    exact hS.hw.next (.inl rfl) rfl hwsb hnx rfl (.inl (by rw [hwc, hc]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by intro h; cases h)
  have hM := fun (s' : MS) (sb nx c : BitVec 64) => mem_ch (R := R) (ra := ra) (t := t) (b := s.regs.rbp.toBitVec) h15s g' s' sb nx c
  clear hmem
  refine wpS_of_eq (hM g'.s g'.w.sb g'.w.nx g'.w.c) ?_
  xstep 2
  refine wpS_rbx (v := BitVec.ofNat 64 g'.s.t) ?_ ?_
  · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) = _
    rw [hS.rax]; exact zext (low32_ofNat ht32)
  have ht64 := ofNat64_toNat ht32
  xstep 3
  ·
    rename_i hz
    clear hlam
    have hc4 := hS.c
    have hc0 : c = 0 := by
      rw [hwc] at hz
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hz
      lia
    subst hc0
    refine rc_exit (exit_lab keeps falls h hms .handT rfl fun m hm => ⟨{ g' with s := { g'.s with c := 0 }, w := { g'.w with c := g'.w.c - 1#64 } }, ?_, ?_⟩)
    · refine Way.did (w.upd _ _ rfl rfl rfl rfl rfl w.note) (by intro h; cases h) (by intro h; cases h) (heq.trans rChain_zero)
        (by show (g'.σ.store.viewE? _).isSome; rw [hv]; rfl) ⟨rfl, hS.r13, hS.r12⟩ ?_
      exact hS.hw.next (.inl rfl) rfl hwsb hnx rfl (.inr ⟨trivial, rfl, by rw [hwc]; rfl⟩) (by intro h; cases h)
    · refine sat_of_eq (hM { g'.s with c := 0 } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
  rename_i hz
  have hc4 := hS.c
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := by
    rcases Nat.eq_zero_or_pos c with rfl | h0
    · rw [hwc] at hz; exact absurd hz (by decide)
    · exact ⟨c - 1, by lia⟩
  xstep 5
  ·
    rename_i hne
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl rfl rfl rfl (rChain_lone (.inl fun h1 => ?_)) fun m hm => ?_
    · rw [hwsb, hr13, (slots_one hab hsb).mpr h1] at hne; exact absurd hne (by decide)
    · refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
  rename_i hone
  have hone : g'.s.sb - g'.s.a = 1 := (slots_one hab hsb).mp (by rw [← hwsb, ← hr13]; exact hone)
  have hback : ∀ m, m ⊨ Mem y R ra t s.regs.rbp.toBitVec { g' with w := { g'.w with c := g'.w.c - 1#64 } } →
      m ⊨ Mem y R ra t s.regs.rbp.toBitVec { g' with s := { g'.s with c := c }, w := { g'.w with c := g'.w.c - 1#64 } } := fun _ hm => hm
  xstep 1
  ·
    rename_i hf
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl rfl rfl rfl (rChain_lone (.inr (.inl (slots_full hac.2 (by lia) (hr13 ▸ hf))))) fun m hm => ?_
    refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
    xsep hm
  rename_i hf
  have hfree : 1 < g'.s.a := slots_free hac.2 (by lia) (hr13 ▸ hf)
  have hnh := hwA.hi
  have hnl := hwA.lo
  simp only [Area.recHi] at hnh
  xstep 2
  ·
    rename_i hrm
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl rfl rfl rfl (rChain_lone (.inr (.inr ?_))) fun m hm => ?_
    · rw [hnx] at hrm
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hrm
      refine decide_eq_false ?_
      simp only [Area.recHi]; lia
    · refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
  rename_i hrm
  have hrm' : g'.s.A.nx ≤ 24848 := by
    rw [hnx] at hrm
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hrm
    lia
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlbd
  obtain ⟨htb, hspb, hb32⟩ := nodeTag hok hvb
  have hb64 := ofNat64_toNat hb32
  xstep 2
  refine wpS_rcx (v := BitVec.ofNat 64 bd) ?_ ?_
  · show BitVec.setWidth 64 (g'.x.img.us.getD ((BitVec.ofNat 64 g'.s.t).toNat + 2) 0#32) = _
    rw [ht64]; exact zext hbd
  xstep 3
  ·
    rename_i htag
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl rfl rfl rfl (rChain_none (chainNext_noApp hv hvb ?_)) fun m hm => ?_
    · rintro f x rfl
      have h5 : BitVec.setWidth 8 (g'.x.img.us.getD bd 0#32) = 5#8 := (tag8 (by decide)).mpr htb
      rw [hb64, h5] at htag
      exact absurd htag (by decide)
    · refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
  rename_i htag
  rw [hb64, tag8 (by decide), htb] at htag
  obtain ⟨H, x, rfl⟩ := isApp htag
  obtain ⟨hH1, hx1, hlH, hlx, -⟩ := nodeApp hok hvb
  obtain ⟨vH, hvH⟩ := Option.isSome_iff_exists.mp hlH
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  obtain ⟨htH, hspH, hH32⟩ := nodeTag hok hvH
  obtain ⟨htx, hspx, hx32⟩ := nodeTag hok hvx
  obtain ⟨hlbH, -⟩ := nodeLbr hok hvH
  obtain ⟨hlbx, -⟩ := nodeLbr hok hvx
  have hH64 := ofNat64_toNat hH32
  have hx64 := ofNat64_toNat hx32
  xstep 1
  refine wpS_rdi (v := BitVec.ofNat 64 H) ?_ ?_
  · show BitVec.setWidth 64 (g'.x.img.us.getD ((BitVec.ofNat 64 bd).toNat + 1) 0#32) = _
    rw [hb64]; exact zext hH1
  xstep 3
  ·
    rename_i hr
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl rfl rfl rfl (rChain_none (chainNext_open hv hvb fun h0 => ?_)) fun m hm => ?_
    · rw [← hlbH, ← range0] at h0
      rw [hH64, h0] at hr
      exact absurd hr (by decide)
    · refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
  rename_i hr
  have hH0 : g'.σ.store.lbr H = 0 := by rw [← hlbH, ← range0]; rw [hH64] at hr; exact hr
  xstep 2
  ·
    rename_i htag
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl rfl rfl rfl (rChain_none (chainNext_noHead hv hvb hH0 hvH ?_)) fun m hm => ?_
    · rintro f a rfl
      have h5 : BitVec.setWidth 8 (g'.x.img.us.getD H 0#32) = 5#8 := (tag8 (by decide)).mpr htH
      rw [hH64, h5] at htag
      exact absurd htag (by decide)
    · refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
      xsep hm
  rename_i htag
  rw [hH64, tag8 (by decide), htH] at htag
  obtain ⟨f, a, rfl⟩ := isApp htag
  xstep 1
  refine wpS_want (ra := ra) hG h (g' := { g' with w := { g'.w with c := g'.w.c - 1#64 } }) (w.upd g'.s { g'.w with c := g'.w.c - 1#64 } rfl rfl rfl rfl rfl w.note) (k := H) (by xtgt) ?hmem
    hH64 rfl hlH hpost (fun a s hp => Runs.done (Or.inl (Or.inl hp))) ?hret
  case hmem =>
    refine SepProp.entails_trans ?_ (ent_of_eq (hM g'.s g'.w.sb g'.w.nx (g'.w.c - 1#64)).symm)
    xent
  case hret =>
  intro s1 o hg hax hlt w1
  replace hg : wantGetH y.e y.fe H g'.σ = .ok (o, g'.σ) := hg
  refine wpS_of_eq (hM g'.s g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
  refine wpS_rax (v := BitVec.ofNat 64 (o.getD 0)) ?_ ?_
  · apply BitVec.eq_of_toNat_eq; rw [hax]; exact (ofNat64_toNat hlt).symm
  xstep 3
  ·
    rename_i hz
    have ho : o = none := by
      cases o with
      | none => rfl
      | some q =>
        obtain ⟨⟨ty', b', hvq⟩, -⟩ := hG.lam w.rep hvH (wantGet_some hg)
        obtain ⟨hq0, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok (show LiveE g'.σ.store q by show (g'.σ.store.viewE? q).isSome; rw [hvq]; rfl)
        have h3 := congrArg BitVec.toNat hz
        rw [low32_ofNat hlt] at h3
        exact absurd h3 hq0
    subst ho
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl w.df.symm rfl rfl (rChain_none (chainNext_none hv hvb hH0 hvH hg)) fun m hm => ?_
    refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
    xsep hm
  rename_i hz
  obtain ⟨q, rfl⟩ : ∃ q, o = some q := by
    cases o with
    | none => exact absurd hz (by decide)
    | some q => exact ⟨q, rfl⟩
  obtain ⟨⟨ty', b', hvq⟩, hq0⟩ := hG.lam w.rep hvH (wantGet_some hg)
  obtain ⟨-, hspq, hq32⟩ := nodeTag hok hvq
  obtain ⟨hb1, hlb'⟩ := nodeLam hok hvq
  obtain ⟨vb', hvb'⟩ := Option.isSome_iff_exists.mp hlb'
  obtain ⟨htb', hspb', hb'32⟩ := nodeTag hok hvb'
  have hq64 := ofNat64_toNat hq32
  have hb'64 := ofNat64_toNat hb'32
  clear hz hax hlt
  simp only [Option.getD_some]
  xstep 1
  refine wpS_rcx (v := BitVec.ofNat 64 b') ?_ ?_
  · show BitVec.setWidth 64 (g'.x.img.us.getD ((BitVec.ofNat 64 q).toNat + 2) 0#32) = _
    rw [hq64]; exact zext hb1
  xstep 2
  ·
    rename_i htag
    rw [hb'64, tag8 (by decide), htb'] at htag
    obtain ⟨t2, b2, rfl⟩ := isLam htag
    refine hlam _ _ c rfl rfl rfl rfl rfl rfl w.df.symm rfl rfl (rChain_none (chainNext_long hv hvb hH0 hvH hg hvq hvb')) fun m hm => ?_
    refine sat_of_eq (hM { g'.s with c := c } g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
    xsep hm
  rename_i htag
  have hnl2 : ∀ t2 b2, vb' ≠ .lam t2 b2 := by
    rintro t2 b2 rfl
    have h6 : BitVec.setWidth 8 (g'.x.img.us.getD b' 0#32) = 6#8 := (tag8 (by decide)).mpr htb'
    rw [hb'64, h6] at htag
    exact absurd htag (by decide)
  have hlt' : g'.s.a < g'.s.sb := by lia
  refine wpS_conseq (fun m hm => ?_) (xs_push hk h (w1.upd g'.s g'.w rfl rfl rfl rfl rfl w1.note) hwA hS.hw hlt' hsb hc4 hfree hrm' hv hvb ⟨ty', b', hvq⟩
    (fun hp => heq.trans (rChain_link hone hfree (decide_eq_true hrm') (chainNext_some hv hvb hH0 hvH hg hvq hvb' hnl2 hq0) hp)) rfl rfl hr13 (by lia))
  refine sat_of_eq (hM g'.s g'.w.sb g'.w.nx (g'.w.c - 1#64)) ?_
  xsep hm

theorem chain_runs {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hG : ChainGet W)
    {post : MachineState → Prop} (hpost : EndsAt t R post) {n₀ : Nat} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .recr g q₀)
    (hms : wmMeas g.σ.store g.φ .recr g.s ≤ n₀ + 1) {g' : G W} {c : Nat} {q : MachineData} (hS : ChS K C wm n y t b g g' c q)
    (heq : wmStepF2 L (runP K C n y) .recr g.s g.σ = rChain (runP K C n y) c g'.s g'.σ) (hm : q.dmem ⊨ Mem y R ra t b g') :
    Runs (Kraken.Labels.label! "wm_run__rec_xs") q ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) :=
  (chT L K C wm n y R ra t b g).runs_label (fun
    | .xs g' c => r_xs hk keeps falls hG hpost h hms g' c
    | .xv g' c x => r_xv hk h g' c x
    | .x0 g' c => r_x0 hk h g' c) (.xs g' c) rfl ⟨hS, heq⟩ hm

end

end ConLecheX86.F2.Prove.Head
