import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Prove.Head.KnotC
import ConLecheX86.F2.Prove.F7.Infer.AppMem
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

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq rng_lbr lbr_zero lbr_ne_zero)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

omit [XHost] in
theorem live_of_dec {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨X, hd⟩ := Option.isSome_iff_exists.1 hd
  rw [Store.decodeE.eq_def] at hd
  show (st.viewE? h).isSome
  cases hv : st.viewE? h with
  | none => rw [hv] at hd; simp at hd
  | some v => rfl

omit [XHost] in
/-- The stored range compared as a 16-bit word. -/
theorem lbr16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = BitVec.ofNat 16 (st.lbr h) ∧ st.lbr h < 65536 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have h1 := rng_lbr hok hv
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h1
  have h2 := (img.us.getD h 0#32 >>> 16).isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem lbr16_zero {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h)
    (hz : BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16) : st.lbr h = 0 := by
  obtain ⟨h1, h2⟩ := lbr16 hok hl
  rw [h1] at hz
  have := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_ofNat] at this; omega

omit [XHost] in
theorem lbr16_ne {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h)
    (hz : (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) == 0#16) = false) : st.lbr h ≠ 0 := by
  intro h0
  rw [(lbr16 hok hl).1, h0] at hz
  simp at hz

omit [XHost] in
theorem cntOK.imp {p q : Prop} {n : Nat} {w : BitVec 64} (h : cntOK p n w) (hp : p → q) : cntOK q n w := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨hp h1, h2⟩

omit [XHost] in
/-- The header at another label of the same state. -/
theorem HwOK.relab {P : WmP} {b : BitVec 64} {l l' : Lab} {s : MS} {w : HW} (h : HwOK P b l s w) (hl : l ≠ .round) (h1 : l.looseC → l'.looseC)
    (h2 : l ≠ .lim) (h3 : l' ≠ .ldisp) : HwOK P b l' s w where
  d := h.d
  want := h.want
  sn := h.sn
  i := h.i
  mode := h.mode
  rk := h.rk
  sb := fun _ => h.sb hl
  nx := fun _ => h.nx hl
  c := fun _ => (h.c hl).imp h1
  u := fun _ => (h.u hl).imp fun e => absurd e h2
  l := fun e => absurd e h3

/-- The memory at a cut with the arena's words apart, at the registers that hold the two bases. -/
theorem mem_open {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} (g : G W) {S B : BitVec 64}
    (hS : S = y.S) (hB : B = y.B) : Mem y R ra t b g =
      ((X86WP.Heap.pointsToWords32 B g.x.img.us ∗ ConLecheX86.F2.Prove.F7.Infer.Body.App.KRest (KView.withEnv W) S B g.x) ∗ KnotWords S y.lim g.φ y.e ∗
        memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC b g.w ∗ AreaC b g.s.A) ∗ (WFrame ra t ∗ R)) := by
  rw [Mem, KCells_eq, hS, hB]

/-- **What an exit through `xcut` wants**, from what the text has done. -/
theorem Did.out (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) {l l' : Lab} {g g' : G W} {q₀ q : MachineData}
    (h : Facts L hs K C wm n y t b M l g q₀) (hd : Did L K C wm n y t b l g l' g' q) :
    Facts L hs K C wm n y t b M l' g' q ∧ wmMeas g'.σ.store g'.φ l' g'.s + 1 < wmMeas g.σ.store g.φ l g.s :=
  ⟨hd.facts keeps h, falls h.safe h.rep.1.wf (tabOK_of_rep h.rep) hd.step hd.ext hd.rep.1.wf hd.live hd.fuel (fun e => by have := hd.paid e; omega)⟩

omit [XHost] in
theorem live_of_clo {st : Store} {h : Handle} (hc : Clo st h) : LiveE st h := by
  obtain ⟨X, hd, -⟩ := hc.dec
  exact live_of_dec (by rw [hd]; rfl)

omit [XHost] in
theorem view_ok {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := by
  unfold Red.view Red.readS
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hv]; rfl

omit [XHost] in
theorem ofNat_sub_u {a c : Nat} (h : c ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 (a - c) = BitVec.ofNat 64 a - BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-! ## The memory at a label whose area is dead -/

/-- An existential in the memory of a goal is one of its witnesses. -/
theorem wpS_exTop {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A : α → SepProp}
    (h : ∀ a, wpS p Q E s (SepProp.Satisfies (A a))) : wpS p Q E s (SepProp.Satisfies (∃∗ a, A a)) := fun m ⟨hh, ⟨a, ha⟩, hkm⟩ => h a m ⟨hh, ha, hkm⟩

/-- A fact in front of the memory of a goal. -/
theorem wpS_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {x : Prop} {A : SepProp}
    (h : x → wpS p Q E s (SepProp.Satisfies A)) : wpS p Q E s (SepProp.Satisfies (⌜x⌝ ∗ A)) := fun m ⟨hh, h1, hkm⟩ => by
  rw [pure_sepConj] at h1
  exact h h1.1 m ⟨hh, h1.2, hkm⟩

/-- **The area's bytes are the words of some area.** -/
theorem memA_area {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} (g : G W) : MemA y R ra t b g ⊢
    ∃∗ A : Area, ⌜A.hp.length = 2048 ∧ A.rc.length = 4140 ∧ A.nx = g.s.A.nx⌝ ∗ Mem y R ra t b { g with s := { g.s with A := A } } := by
  unfold MemA
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (bytes_area b g.s.A.nx)))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  intro h hh
  obtain ⟨A, hh⟩ := hh
  refine ⟨A, ?_⟩
  have e : ∀ (P1 P2 P3 P4 P5 P6 : SepProp) (x : Prop), P1 ∗ P2 ∗ P3 ∗ (P4 ∗ (⌜x⌝ ∗ P5)) ∗ P6 = ⌜x⌝ ∗ (P1 ∗ P2 ∗ P3 ∗ (P4 ∗ P5) ∗ P6) := by intros; ac_rfl
  dsimp only at hh ⊢
  rw [e] at hh
  exact hh

/-- **Before a round the area may be any**: the facts for the area that stands in memory. -/
theorem Facts.swap {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M .round g q) {A : Area}
    (hA : A.hp.length = 2048 ∧ A.rc.length = 4140 ∧ A.nx = g.s.A.nx) : Facts L hs K C wm n y t b M .round { g with s := { g.s with A := A } } q where
  run := h.run
  rbp := h.rbp
  rsp := h.rsp
  df := h.df
  kept := h.kept
  r14 := h.r14
  r15 := h.r15
  head := h.head
  hw := { d := h.hw.d, want := h.hw.want, sn := h.hw.sn, i := h.hw.i, mode := h.hw.mode, rk := h.hw.rk, sb := fun e => absurd rfl e, nx := fun e => absurd rfl e,
          c := fun e => absurd rfl e, u := fun e => absurd rfl e, l := fun e => by cases e }
  rep := h.rep
  geom := h.geom
  ext := h.ext
  fuel := h.fuel
  rank := h.rank
  mn := h.mn
  units := h.units
  pads := h.pads
  acc := h.acc
  safe := { wf := ⟨hA.1, hA.2.1, by rw [hA.2.2]; exact h.safe.wf.lo, by rw [hA.2.2]; exact h.safe.wf.hi, by rw [hA.2.2]; exact h.safe.wf.al⟩
            a := h.safe.a, sb := h.safe.sb, e := h.safe.e, c := h.safe.c, u := h.safe.u, want := h.safe.want
            fr := .none (by show g.s.mode ≤ 1; rw [h.safe.at'.2]; exact Nat.zero_le _), run0 := h.safe.run0, at' := h.safe.at' }
  note := trivial
  eq := by
    obtain ⟨A₂, ht, e⟩ := h.eq
    unfold Twin at ht
    rw [ite_eq_left rfl] at ht
    refine ⟨A₂, ?_, e⟩
    unfold Twin
    rw [ite_eq_left rfl]
    exact ⟨hA.1, hA.2.1, ht.2.2.1, ht.2.2.2⟩

set_option maxHeartbeats 4000000 in
theorem r_again {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .again g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .again g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t := h.head
  have hl : LiveE g.σ.store g.s.t := live_of_dec h.safe.at'.1
  obtain ⟨-, h3, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ h.acc.1.2.1
  obtain rfl := h.rbp
  have hWA : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  let g' : G W := { g with s := { g.s with e0 := 0 }, w := { g.w with rk := 0#64 } }
  have hh0 : HwOK (runP K C n y) s.regs.rbp.toBitVec .again g'.s g'.w :=
    ⟨h.hw.d, h.hw.want, h.hw.sn, h.hw.i, h.hw.mode, ⟨fun e => absurd (e.symm.trans h.safe.at'.2) (by decide), fun _ => rfl⟩, h.hw.sb, h.hw.nx, h.hw.c, h.hw.u, h.hw.l⟩
  have hgo : ∀ l', (l' = .old ∨ l' = .round) → wmStepF2 L (runP K C n y) .again g.s g.σ = .ok ((l', g'.s), g.σ) →
      ∀ q : MachineData, q.regs.rbx = s.regs.rbx ∧ q.regs.rbp = s.regs.rbp ∧ q.regs.rsp = s.regs.rsp ∧ q.regs.r14 = s.regs.r14 ∧ q.regs.r15 = s.regs.r15 → q.df = s.df → Did L K C wm n y t s.regs.rbp.toBitVec .again g l' g' q := by
    intro l' hl' hstep q ⟨q1, q2, q3, q4, q5⟩ hdf
    refine ⟨hstep, hl, (by rintro (h | h) <;> cases h), (by intro h; cases h), by rw [q2], by rw [q3]; exact h.rsp, by rw [hdf]; exact h.df,
      by rw [q4]; exact h.r14, by rw [q5]; exact h.r15, ?_, hh0.relab (by decide) ?_ (by decide) ?_, by rcases hl' with rfl | rfl <;> trivial, h.rep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩
    · rcases hl' with rfl | rfl <;> · show q.regs.rbx.toBitVec = _; rw [q1]; exact hbx
    · rcases hl' with rfl | rfl <;> exact fun _ => trivial
    · rcases hl' with rfl | rfl <;> decide
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ h.acc.1.1
  have htop : (hs.stk g.x).top = s.regs.rbp.toBitVec + 24880#64 := by rw [hs.stk_geom h.geom]; exact h.run.stk
  clear hmem
  refine wpS_exTop fun T => ?_
  rw [htop]
  simp only [KView.Stk.kRest, StoreCells2, HwC]
  rw [← h14', ← h15']
  xrun hk
  · rename_i hz
    rw [hbn] at hz
    have h0 := lbr16_ne h.rep.1 hl hz
    have hd := hgo .old (.inl rfl) (by
      show (lbrM g.s.t >>= fun n => if n = 0 then pure (Lab.round, g'.s) else pure (Lab.old, g'.s)) g.σ = _
      rw [runBind (show lbrM g.s.t g.σ = .ok (g.σ.store.lbr g.s.t, g.σ) from rfl), ite_eq_right h0]; rfl)
    xcut (.lab .old g')
    case pre => refine (Did.out keeps falls h (hd _ ?_ ?_)).1 <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    case mem =>
      refine SepProp.Satisfies.mono (Entails.sepExists_right T (entails_refl _)) ?_
      rw [show (hs.stk g'.x).top = _ from htop]
      simp only [KView.Stk.kRest, StoreCells2, HwC]
      rw [← h14', ← h15']
      xsep hm
    case meas => have := (Did.out keeps falls h (hd s ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)).2; omega
  · rename_i hz
    rw [hbn] at hz
    have h0 := lbr16_zero h.rep.1 hl hz
    have hd := hgo .round (.inr rfl) (by
      show (lbrM g.s.t >>= fun n => if n = 0 then pure (Lab.round, g'.s) else pure (Lab.old, g'.s)) g.σ = _
      rw [runBind (show lbrM g.s.t g.σ = .ok (g.σ.store.lbr g.s.t, g.σ) from rfl), ite_eq_left h0]; rfl)
    xcut (.lab .round g')
    case pre => refine (Did.out keeps falls h (hd _ ?_ ?_)).1 <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    case mem =>
      unfold MemA
      rw [hs.kcells_eq, XStk.cells, htop]
      simp only [KView.Stk.kRest, StoreCells2, HwC]
      rw [← h14', ← h15']
      xsep hm
    case meas => have := (Did.out keeps falls h (hd { s with regs := { s.regs with rax := ⟨s.regs.rbp.toBitVec + 24880#64⟩ } } ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)).2; omega

set_option maxHeartbeats 4000000 in
theorem r_round {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (g₀ : G W) : (cuts L hs K C wm n y R ra t b M).Region post (.lab .round g₀) := by
  xenter hk
  have h0 : Facts L hs K C wm n y t b M .round g₀ s := hpre
  clear hmem hpre
  refine wpS_conseq (fun _ hm => SepProp.Satisfies.mono (memA_area g₀) hm) (wpS_exTop fun A' => wpS_front fun hA => ?_)
  have h := h0.swap hA
  have hms : wmMeas g₀.σ.store g₀.φ .round g₀.s = wmMeas g₀.σ.store g₀.φ .round { g₀.s with A := A' } := rfl
  clear h0
  generalize hg : ({ g₀ with s := { g₀.s with A := A' } } : G W) = g at h ⊢
  replace hms : wmMeas g₀.σ.store g₀.φ .round g₀.s = wmMeas g.σ.store g.φ .round g.s := by rw [← hg]; exact hms
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbp := h.rbp
  subst hbp
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ h.acc.1.1
  have hW : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  rw [mem_open g h14' h15']
  simp only [HwC, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  have hφ64 : g.φ < 2 ^ 64 := by have := h.fuel; have := h.run.top; unfold fuelTop at *; omega
  xrun hk
  ·
    xend
    refine hend _ _ ⟨.exhausted, h.r14, h.r15, h.df, Kept.intro⟩ ?_
    exact ConLecheX86.F2.Prove.F7.Infer.Body.App.end_any hm (by xent)
  · rename_i hlt
    have hge : 262144 ≤ g.φ := by
      have h1 : ¬ (BitVec.ofNat 64 g.φ).toNat < 262144 := by
        intro h2
        have h3 : (BitVec.ofNat 64 g.φ).ult 262144#64 = true := by rw [BitVec.ult]; simpa using h2
        rw [h3] at hlt; cases hlt
      rw [BitVec.toNat_ofNat] at h1; omega
    have hn : ¬ g.s.n < 65537 := by have := h.units; omega
    have hr := h.rank
    rw [ite_eq_left rfl] at hr
    let g' : G W := { s := rRound g.s, σ := g.σ, x := g.x, φ := g.φ - 262144, w := { g.w with nt := 0#64, sb := s.regs.rbp.toBitVec + 4224#64, nx := 8320#64, c := 4096#64, u := 4096#64 } }
    have hd : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = s.df →
        q.regs.rbx = s.regs.rbx → q.regs.r13.toBitVec = s.regs.rbp.toBitVec + 4224#64 → q.regs.r12.toBitVec = s.regs.rbp.toBitVec + 4224#64 →
        Did L K C wm n y t s.regs.rbp.toBitVec .round g .disp g' q := by
      intro q e1 e2 e3 e4 e5 e6 e7 e8
      refine { step := ?_, live := live_of_clo h.safe.at'.1, paid := (fun _ => by show g.φ - 262144 + 2 ≤ g.φ; omega),
               round := fun _ => ⟨(by show g.φ - 262144 ≤ _; omega), (by show g.φ - 262144 + 262144 ≤ _; omega)⟩, rbp := (by rw [e1]), rsp := (by rw [e2]; exact h.rsp),
               df := (by rw [e5]; exact h.df), r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15),
               head := ⟨by rw [e6]; exact h.head, e7, e8, trivial⟩, hw := ?_, note := NoteOK.zero, rep := h.rep, geom := KGeom.refl _, ext := Store.Ext.refl _,
               fuel := Nat.sub_le _ _, pads := KPadsKept.refl _ _ }
      · show (if g.s.n < 65537 then throw Stop.exhausted else pure (Lab.disp, rRound g.s) : RM Next) g.σ = _
        rw [ite_eq_right hn]; rfl
      · exact { d := h.hw.d, want := h.hw.want, sn := h.hw.sn, i := h.hw.i, mode := h.hw.mode, rk := h.hw.rk, sb := fun _ => rfl, nx := fun _ => rfl,
                c := fun _ => .inl rfl, u := fun _ => .inl rfl, l := fun e => by cases e }
    xcut (.lab .disp g')
    case pre => refine (Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1 <;> rfl
    case mem =>
      rw [mem_open g' h14' h15']
      simp only [HwC, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      rw [show BitVec.ofNat 64 g'.φ = BitVec.ofNat 64 g.φ - 262144#64 from ofNat_sub_u hge hφ64]
      show m ⊨ (_ ∗ _) ∗ _ ∗ _ ∗ (_ ∗ AreaC s.regs.rbp.toBitVec g.s.A) ∗ _
      xsep hm
    case meas =>
      rw [hms]
      have h1 := (Did.out keeps falls h (hd { s with regs := { s.regs with r13 := ⟨s.regs.rbp.toBitVec + 4224#64⟩, r12 := ⟨s.regs.rbp.toBitVec + 4224#64⟩ } }
        rfl rfl rfl rfl rfl rfl rfl rfl)).2
      exact Nat.lt_of_succ_lt h1

/-- The facts at a label with the head's registers stay when no register that holds the state is written. -/
theorem Facts.regs {l : Lab} (hl : l = .disp ∨ l = .ldisp) {g : G W} {q q' : MachineData} (h : Facts L hs K C wm n y t b M l g q)
    (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.regs.r14 = q.regs.r14 ∧ q'.regs.r15 = q.regs.r15 ∧ q'.regs.rbx = q.regs.rbx ∧
      q'.regs.r13 = q.regs.r13 ∧ q'.regs.r12 = q.regs.r12) (hdf : q'.df = q.df) : Facts L hs K C wm n y t b M l g q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  refine { h with rbp := (by rw [h1]; exact h.rbp), rsp := (by rw [h2]; exact h.rsp), df := (by rw [hdf]; exact h.df), kept := Kept.intro,
                  r14 := (by rw [h3]; exact h.r14), r15 := (by rw [h4]; exact h.r15), head := ?_ }
  have hh := h.head
  rcases hl with rfl | rfl <;> exact ⟨by rw [h5]; exact hh.1, by rw [h6]; exact hh.2.1, by rw [h7]; exact hh.2.2.1, trivial⟩

/-- The dispatch goes to the arm of the head's node. -/
theorem disp_arm {g : G W} {s q : MachineData} (h : Facts L hs K C wm n y t b M .disp g s) {v : NodeE} (hv : g.σ.store.viewE? g.s.t = some v)
    (ha : armed false v = true) {lb : String} (hlb : armS false v = lb)
    (hr : q.regs.rbp = s.regs.rbp ∧ q.regs.rsp = s.regs.rsp ∧ q.regs.r14 = s.regs.r14 ∧ q.regs.r15 = s.regs.r15 ∧ q.regs.rbx = s.regs.rbx ∧
      q.regs.r13 = s.regs.r13 ∧ q.regs.r12 = s.regs.r12) (hdf : q.df = s.df) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post (wmMeas g.σ.store g.φ .disp g.s))) (Kraken.Labels.label! lb) q
      (SepProp.Satisfies (Mem y R ra t b g)) := by
  intro m hm
  refine Runs.done (Or.inr ⟨.arm false v g, by simp only [Cuts.addr, cuts_arm, hlb], ⟨⟨h.regs (.inl rfl) hr hdf, hv, ha⟩, hm⟩, ?_⟩)
  show wmMeas _ _ .disp _ - 1 < wmMeas _ _ .disp _
  have : 1 ≤ wmMeas g.σ.store g.φ .disp g.s := by unfold wmMeas; simp only [Lab.sub]; omega
  omega

set_option maxHeartbeats 4000000 in
/-- **The dispatch.** -/
theorem r_disp {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .disp g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .disp g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  have hl : LiveE g.σ.store g.s.t := by
    obtain ⟨T, _, _, _, hd, _⟩ := h.safe.at'
    exact live_of_dec (by rw [hd]; rfl)
  obtain ⟨-, h3, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ h.acc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have ht : BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = BitVec.ofNat 32 (tagOf (.e v)) := by
    rw [hbn]; exact ConLecheX86.F2.Prove.F7.Infer.Body.App.tag_val h.rep.1.arena hv
  rw [mem_open g h14' h15'] at hmem ⊢
  xrun hk
  case ht =>
    rename_i he
    rw [ht] at he
    rw [← mem_open g h14' h15']
    cases v <;> first | exact disp_arm h hv rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  case ht =>
    rename_i he
    rw [ht] at he
    rw [← mem_open g h14' h15']
    cases v <;> first | exact disp_arm h hv rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  case ht =>
    rename_i he
    rw [ht] at he
    rw [← mem_open g h14' h15']
    cases v <;> first | exact disp_arm h hv rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  case ht =>
    rename_i he
    rw [ht] at he
    rw [← mem_open g h14' h15']
    cases v <;> first | exact disp_arm h hv rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  case ht =>
    rename_i he
    rw [ht] at he
    rw [← mem_open g h14' h15']
    cases v <;> first | exact disp_arm h hv rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  case ht =>
    rename_i he
    rw [ht] at he
    rw [← mem_open g h14' h15']
    cases v <;> first | exact disp_arm h hv rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  rename_i a1 a2 a3 a4 a5 a6
  rw [ht] at a1 a2 a3 a4 a5 a6
  have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.stop, g.s), g.σ) := by
    show (Red.view g.s.t >>= _) g.σ = _
    rw [runBind (view_ok hv)]
    cases v <;> first | rfl | (exfalso; revert a1 a2 a3 a4 a5 a6; simp [tagOf]; done)
  have hd : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = s.df →
      q.regs.rbx = s.regs.rbx → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → Did L K C wm n y t b .disp g .stop g q := by
    intro q e1 e2 e3 e4 e5 e6 e7 e8
    exact { step := hst, live := hl, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]; exact h.rbp),
            rsp := (by rw [e2]; exact h.rsp), df := (by rw [e5]; exact h.df), r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15),
            head := ⟨by rw [e6]; exact hbx, by rw [e7]; exact h13, by rw [e8]; exact h12, trivial⟩,
            hw := h.hw.relab (by decide) (fun e => e.elim) (by decide) (by decide), note := NoteOK.mono h.note (Nat.zero_le _), rep := h.rep, geom := KGeom.refl _, ext := Store.Ext.refl _,
            fuel := Nat.le_refl _, pads := KPadsKept.refl _ _ }
  xcut (.lab .stop g)
  case pre => refine (Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1 <;> rfl
  case mem => rw [mem_open g h14' h15']; exact hm
  case meas => exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd s rfl rfl rfl rfl rfl rfl rfl rfl)).2

end

end ConLecheX86.F2.Prove.Head
