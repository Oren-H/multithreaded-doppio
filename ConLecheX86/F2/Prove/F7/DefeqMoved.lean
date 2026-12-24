import ConLecheX86.F2.Prove.F7.DefeqFrame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Hand.Kept (HmW.cells)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Moved (MA resM mqRun moveC)

namespace ConLecheX86.F2.Prove.F7

/-- **The view `V` holds the single words of the state block.** -/
structure SwView [XHost] (V : KView) where
  sw : KImg V → HmWords
  setSw : KImg V → HmWords → KImg V
  rest : BitVec 64 → BitVec 64 → KImg V → SepProp
  cells : ∀ S B x, KCells V S B x = (rest S B x ∗ ConLecheX86.Hand.Kept.HmW.cells S (sw x))
  cells_set : ∀ S B x p, KCells V S B (setSw x p) = (rest S B x ∗ ConLecheX86.Hand.Kept.HmW.cells S p)
  img_set : ∀ x p, (setSw x p).img = x.img
  rep : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → σ.hm.w = sw x
  rep_set : ∀ {fe : EnvV} {x : KImg V} {σ : RState} (p : HmWords), KRep V fe x σ → KRep V fe (setSw x p) { σ with hm := { σ.hm with w := p } }
  geom_set : ∀ {x x' : KImg V} (p : HmWords), KGeom V x x' → KGeom V x (setSw x' p)

/-- The view with the environment holds them where the view below holds the explicit stack and its companions. -/
def SwView.of_stk [XHost] {W : KView} (hs : W.Stk) : SwView (KView.withEnv W) where
  sw := hs.sws
  setSw := hs.setSws
  rest := hs.kRestSw
  cells := hs.kcells_sw
  cells_set := hs.kcells_setSws
  img_set := fun _ _ => rfl
  rep := hs.krep_sw
  rep_set := hs.krep_setSws
  geom_set := hs.kgeom_setSws

namespace Defeq
open_if_ns ConLecheX86.Prove

/-! ## The model's ways -/

section Model

variable {fe : EnvV} {e : Bool} {d : Nat} {a b : Handle} {rest : RM Bool} {σ σ1 : RState}

theorem mv_closed (h : σ.hm.w.mqPlace = -1) : movedHF2 fe e d a b rest σ = rest σ := by
  unfold movedHF2
  show (if σ.hm.w.mqPlace = -1 then rest else _) σ = _
  rw [ite_eq_left h]

theorem mv_none (h : σ.hm.w.mqPlace ≠ -1) (hm : mqRun ⟨d, a, b⟩ σ = .ok (none, σ1)) : movedHF2 fe e d a b rest σ = rest σ1 := by
  unfold movedHF2
  show (if σ.hm.w.mqPlace = -1 then rest else _) σ = _
  rw [ite_eq_right h]
  unfold mqRun at hm
  obtain ⟨o, σ', h1, h2⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok hm
  rw [RM.bind_ok h1]
  cases o with
  | none => obtain ⟨-, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.pure_ok h2; rfl
  | some m =>
    obtain ⟨n, σ'', h3, h4⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h2
    exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h4).1

theorem mv_some {n : Handle × Handle} (h : σ.hm.w.mqPlace ≠ -1) (hm : mqRun ⟨d, a, b⟩ σ = .ok (some n, σ1)) :
    movedHF2 fe e d a b rest σ = memoB fe e (fun _ _ _ => mqRestH rest) d n.1 n.2 σ1 := by
  unfold movedHF2
  show (if σ.hm.w.mqPlace = -1 then rest else _) σ = _
  rw [ite_eq_right h]
  unfold mqRun at hm
  obtain ⟨o, σ', h1, h2⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok hm
  rw [RM.bind_ok h1]
  cases o with
  | none => exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h2).1
  | some m =>
    obtain ⟨n', σ'', h3, h4⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h2
    obtain ⟨h5, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.pure_ok h4
    cases h5
    dsimp only
    rw [RM.bind_ok h3]

/-- A decision to move the question writes the credit alone. -/
theorem decided {m : MqAsk} (h : mqMoveH d a b σ = .ok (some m, σ1)) : σ1.hm.w.mqPlace = σ.hm.w.mqPlace := by
  unfold mqMoveH at h
  obtain ⟨s, s1, h1, h2⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h
  obtain ⟨rfl, rfl⟩ : s = σ ∧ s1 = σ := Prod.mk.inj (Except.ok.inj h1.symm)
  clear h h1
  split at h2
  · obtain ⟨u, s2, h3, h4⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h2
    exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h4).1
  split at h2
  · exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h2).1
  obtain ⟨u, s2, h3, h4⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h2
  obtain rfl : _ = s2 := congrArg Prod.snd (Except.ok.inj h3)
  split at h4
  · exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h4).1
  obtain ⟨u, s3, h5, h6⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h4
  obtain rfl : _ = s3 := congrArg Prod.snd (Except.ok.inj h5)
  split at h6
  · obtain ⟨u, s4, h7, h8⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h6
    exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h8).1
  split at h6
  · exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h6).1
  generalize RState.mqFirst _ _ = o at h6
  rcases o with _ | ⟨p, q, x'⟩
  · obtain ⟨u, s4, h7, h8⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h6
    exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h8).1
  · dsimp only at h6
    split at h6
    · obtain ⟨u, s4, h7, h8⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h6
      exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h8).1
    · obtain ⟨-, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.pure_ok h6
      rfl

theorem moved_place {n : Handle × Handle} (hm : mqRun ⟨d, a, b⟩ σ = .ok (some n, σ1)) : σ1.hm.w.mqPlace = σ.hm.w.mqPlace := by
  have put : ∀ {p : Nat} {y y' e r : Handle} {s s' : RState}, mqPutHF2 p y y' e s = .ok (r, s') → s'.hm = s.hm := by
    intro p y y' e r s s' h
    unfold mqPutHF2 at h
    obtain ⟨c, s1, h1, h2⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h
    obtain ⟨st1, -, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.runW_ok h1
    delta inst1HF2 Red.inst1F2 at h2
    obtain ⟨st2, -, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.runW_ok h2
    rfl
  unfold mqRun at hm
  obtain ⟨o, s2, h1, h2⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok hm
  cases o with
  | none => exact nomatch (ConLecheX86.Prove.F11.OpenRun.pure_ok h2).1
  | some m =>
    obtain ⟨n', s3, h3, h4⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h2
    obtain ⟨-, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.pure_ok h4
    obtain ⟨s4, h5, rfl⟩ := ConLecheX86.F2.Prove.F11.MovedRun.withSet_run h3
    have hs : s4.hm = s2.hm := by
      unfold mqSidesHF2 at h5
      obtain ⟨a', s5, h6, h7⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h5
      obtain ⟨b', s6, h8, h9⟩ := ConLecheX86.Prove.F11.OpenRun.bind_ok h7
      obtain ⟨-, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.pure_ok h9
      have e1 := put h6
      have e2 := put h8
      exact e2.trans e1
    show s4.hm.w.mqPlace = _
    rw [hs]
    exact decided h1

theorem shut_eq : (-1 : BitVec 64) = 18446744073709551615#64 := rfl

def gateOf (w : HmWords) (g : BitVec 64) : HmWords := { w with mqGate := g }

theorem rest_run {v : Bool} {σ2 : RState} (h : rest { σ with hm := { σ.hm with w := gateOf σ.hm.w (-1) } } = .ok (v, σ2)) :
    mqRestH rest σ = .ok (v, { σ2 with hm := { σ2.hm with w := gateOf σ2.hm.w 0 } }) := by
  unfold mqRestH
  rw [RM.bind_ok (show mqSetGate (-1) σ = .ok ((), { σ with hm := { σ.hm with w := gateOf σ.hm.w (-1) } }) from rfl), RM.bind_ok h,
    RM.bind_ok (show mqSetGate 0 σ2 = .ok ((), { σ2 with hm := { σ2.hm with w := gateOf σ2.hm.w 0 } }) from rfl)]
  rfl

end Model

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- The depth's slot is memory. -/
theorem midD_mid (t : MachineData) (dw : BitVec 64) : MidD t dw ⊢ FMid t := sepConj_mono_left (pointsTo64_memRegion _ _)

omit [XHost] in
theorem midL_mid (t : MachineData) (dw pw : BitVec 64) : MidL t dw pw ⊢ FMid t :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right (pointsTo64_memRegion _ _)))

/-- The middle slots given up. -/
theorem cmem_mid {x : KArgs V HHD} {x1 : KImg V} {φ1 : Nat} {t : MachineData} {P : PairKView V} {R : SepProp} {ra : Int64} {M : SepProp} (h : M ⊢ FMid t) :
    CMem V x x1 φ1 t (FTop V x P R ra t M) ⊢ CMem V x x1 φ1 t (FTop V x P R ra t (FMid t)) :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h)))))

/-- A four-byte slot is its memory. -/
theorem slot4_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

set_option maxHeartbeats 1000000 in
/-- **The question itself asked inside the frame**: `callq defeq_body` from the state `σ1`. -/
theorem bcall {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : PairKView V} {N : Nat} {n : Nat}
    (hbody : ∀ f, 1 ≤ f → KnotBelow V K (f + 1) → (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (hbelow : KnotBelow V K n) {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s : MachineData} {σ1 : RState} {x1 : KImg V} {φ1 : Nat} {M : SepProp}
    (htgt : ∀ mm, SepProp.Satisfies (CMem V x x1 φ1 t (FTop V x P R ra t M)) mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "defeq_body" : Int64).toBitVec)
    (ha : Args3 V x s) (hf : Fr V n x t σ1 x1 φ1 s)
    (hret : ∀ (s2 : MachineData) (v : Bool) (σ2 : RState) (x2 : KImg V) (φ2 : Nat), bdM V K bodyF n x σ1 = .ok (v, σ2) → s2.regs.rax.toBitVec.toNat = v.toNat →
      Fr V n x t σ2 x2 φ2 s2 → σ1.store.Ext σ2.store →
      wpS rest Q (fun a s' => Runs a s' ((cuts V K bodyF P n x R ra t).Tgt ((defeqC V K n).Outcome 0 x R ra t) N)) s2
        (SepProp.Satisfies (CMem V x x2 φ2 t (FTop V x P R ra t M)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' ((cuts V K bodyF P n x R ra t).Tgt ((defeqC V K n).Outcome 0 x R ra t) N)) s
      (SepProp.Satisfies (CMem V x x1 φ1 t (FTop V x P R ra t M))) := by
  obtain ⟨hs, hst, hprobe, hrep1, hG1, hX1, hpk1, hφ1'⟩ := hf
  obtain ⟨-, -, -, hla, hlb, -, hφn, hφt, -, -, -, hφ1, -, hab⟩ := id hst
  obtain ⟨hdi, hsi, hdx⟩ := ha
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  refine fcall V K (bodyF := bodyF) (P := P) (φ1 := φ1) (F := FTop V x P R ra t M) (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄
      ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ M ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) hst htgt (hbody f (by omega) hbelow) (nc := 0)
    (⟨x.a.a, x.a.b, x.a.d⟩ : HHD) (by unfold cStackSlack; omega) hs hrep1 hG1 (by omega) (by omega)
    ⟨⟨hdi, hsi, hdx, hla.ext hX1, hlb.ext hX1⟩, hab⟩ (by simp only [FTop]; xent) ?_
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hs2 hrep2 hG2 hX2 hφ2 hpk2
  exact hret s2 v2 σ2 x2 φ2 hm2 hres2 ⟨hs2, hst, hprobe, hrep2, hG2, hX1.trans hX2, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hpk1 hpk2, by omega⟩ hX2

set_option maxHeartbeats 8000000 in
theorem r_mq {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack) (hmv : (moveC V nm).Meets 0 (Kraken.Labels.label! "mq_move"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow V K (f + 1) → (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (n : Nat) (hbelow : KnotBelow V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x1 : KImg V) (φ1 : Nat) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.mq x1 φ1) := by
  xenter hk
  obtain ⟨⟨hdi, hsi, hdx⟩, hfr, hcl⟩ := hpre
  obtain ⟨hs, hst, hprobe, hrep1, hG1, -, hpk1, hφ1'⟩ := id hfr
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, -, hacc, -, hφ1, -, hab⟩ := id hst
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hka := key_lo (b := x.a.b) ha32
  have hkb := key_hi ha32 hb32
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := fr_lits s.regs.rsp.toBitVec
  simp only [CMem, FTop, FMid]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6]
  xrun hk
  refine wpS_ent ?_ (fcall V K (bodyF := bodyF) (P := P) (φ1 := φ1) (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ MidD t s.regs.rdx.toBitVec ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec))
    (F := FTop V x P R ra t (MidD t s.regs.rdx.toBitVec)) hst (by xtgt) hmv (⟨x.a.d, x.a.a, x.a.b⟩ : MA) hnm (by exact hs) hrep1 hG1 (by omega) (by omega)
    ⟨hdi, hsi, hdx, hla, hlb⟩ (by simp only [FTop]; xent) ?_)
  · simp only [CMem, FTop, MidD]
    rw [fr_top hs, l1, l2, l3, l4, l5, l6]
    xent
  intro s2 v σ2 x2 φ2 hm2 hres2 hs2 hrep2 hG2 hX2 hφ2 hpk2
  have hrun : mqRun ⟨x.a.d, x.a.a, x.a.b⟩ x.σ = .ok (v, σ2) := hm2
  have hfr2 : ∀ s3, InF t s3 → Fr V n x t σ2 x2 φ2 s3 := fun s3 h3 =>
    ⟨h3, hst, hprobe, hrep2, hG2, hX2, ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.refl _) hX2 hpk1 hpk2, by omega⟩
  obtain ⟨hrd2, -⟩ := fr_acc V hst hs2
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s2.regs.rsp.toBitVec
  simp only [CMem, FTop, MidD]
  rw [fr_top hs2, m1, m2, m3, m4, m5, m6]
  xrun hk
  ·
    rename_i hz
    cases v with
    | none =>
      have h0 : s2.regs.rax.toBitVec = 0#64 := hres2
      rw [h0] at hz; exact absurd hz (by decide)
    | some p =>
      obtain ⟨hax, hlp, hlq⟩ : s2.regs.rax.toBitVec = pack p.1 p.2 ∧ LiveE σ2.store p.1 ∧ LiveE σ2.store p.2 := hres2
      xcut (.look σ2 x2 φ2 p.1 p.2 s.regs.rdx.toBitVec)
      case pre => exact ⟨hax, hdx, hfr2 _ hs2, hlp, hlq, by rw [moved_place hrun]; exact hcl, hcl, fun v σ3 h => (mv_some hcl hrun).trans h⟩
      case mem =>
        simp only [CMem, FTop, MidD]
        rw [fr_top hs2, m1, m2, m3, m4, m5, m6]
        xsep hm
  ·
    rename_i hz
    cases v with
    | some p =>
      obtain ⟨hax, hlp, hlq⟩ : s2.regs.rax.toBitVec = pack p.1 p.2 ∧ LiveE σ2.store p.1 ∧ LiveE σ2.store p.2 := hres2
      exfalso
      have hp0 : p.1 ≠ 0 := (ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep2.1 hlp).1
      have hz' : pack p.1 p.2 = 0#64 := by rw [← hax]; exact hz
      have h1 := congrArg BitVec.toNat hz'
      rw [pack_toNat (hlp.lt32 hrep2.1.wf) (hlq.lt32 hrep2.1.wf)] at h1
      exact hp0 (Nat.add_eq_zero_iff.1 (show p.1 + p.2 * 2 ^ 32 = 0 from h1)).1
    | none =>
      refine wpS_ent ?_ (bcall V K (P := P) (M := MidD t s.regs.rdx.toBitVec) hbody hbelow (by xtgt) ⟨hka, hkb, hdx⟩ (hfr2 _ (by exact hs2)) ?_)
      · simp only [CMem, FTop, MidD]
        rw [fr_top hs2, m1, m2, m3, m4, m5, m6]
        xent
      intro s3 v3 σ3 x3 φ3 hb3 hr3 hf3 hX3
      xrun hk
      xcut (.mqafter v3 σ3 x3 φ3)
      case pre => exact ⟨hr3, hf3, (mv_none hcl hrun).trans hb3, hcl⟩
      case mem => exact Satisfies.mono (cmem_mid V (midD_mid t s.regs.rdx.toBitVec)) hm

/-- Where a place is known, the bits are asked behind the question. -/
theorem door_open {σ : RState} {a b : Handle} (h : σ.hm.w.mqPlace ≠ -1) :
    (σ.store.resBit a && σ.store.resBit b && σ.hm.w.mqPlace == -1) = false := by
  rw [beq_eq_false_iff_ne.mpr h, Bool.and_false]

theorem defeq_mv {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool}
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (n : Nat) (x : KArgs V HHD) (hn : 1 ≤ n) : (K x.fe n x.e).defeq x.a.d x.a.a x.a.b =
      memoB x.fe x.e (fun d a b => movedHF2 x.fe x.e d a b (bodyF x.e (K x.fe (n - 1) x.e) x.fe d a b)) x.a.d x.a.a x.a.b := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  exact hKd _ _ _ _ _ _

set_option maxHeartbeats 8000000 in
/-- **`defeq__mqafter`**: a bit set: to `pm_put`; both clear: to the write in place. -/
theorem r_mqafter {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (v2 : Bool) (σ2 : RState) (x2 : KImg V) (φ2 : Nat) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.mqafter v2 σ2 x2 φ2) := by
  xenter hk
  obtain ⟨hr2, hfr, hrun, hpx⟩ := hpre
  obtain ⟨hs2, hst, hprobe, hrep2, hG2, hX2, hpk2, hφ2⟩ := id hfr
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, -, hacc, -, hφ1, -, hab⟩ := id hst
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hla2 : LiveE σ2.store x.a.a := hla.ext hX2
  have hlb2 : LiveE σ2.store x.a.b := hlb.ext hX2
  have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
  obtain ⟨-, -, -, halt2, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep2.1 hla2
  obtain ⟨-, -, -, hblt2, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep2.1 hlb2
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hs2.2.1.2.2.2.2.2]; exact h15
  have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15s]; exact hacc2.1.2.1
  have hka := key_lo (b := x.a.b) ha32
  have hkb := key_hi ha32 hb32
  obtain ⟨hrd2, -⟩ := fr_acc V hst hs2
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s.regs.rsp.toBitVec
  have hpr : probeB x.fe x.e x.a.a x.a.b x.σ = .ok (none, x.σ) := by rw [probe_run, hprobe]
  have hput : ∀ σ3, putBM x.fe x.e x.a.a x.a.b v2 σ2 = .ok ((), σ3) → (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v2, σ3) := by
    intro σ3 hu
    rw [defeq_mv V K hKd n x (by omega)]
    exact memo_miss hab hpr (door_open hpx) hrun hu
  simp only [CMem, FTop, FMid, KCells, StoreCells2]
  rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
  xrun hk
  · xcut (.put v2 σ2 x2 φ2)
    case pre => exact ⟨hr2, hfr, hput⟩
    case mem =>
      simp only [CMem, FTop, FMid, KCells, StoreCells2]
      rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
      xsep hm
  · xcut (.put v2 σ2 x2 φ2)
    case pre => exact ⟨hr2, hfr, hput⟩
    case mem =>
      simp only [CMem, FTop, FMid, KCells, StoreCells2]
      rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
      xsep hm
  · have hga : x2.img.us.getD x.a.a 0#32 &&& 1024#32 = 0#32 := by
      have h : x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32
          (ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b))).toNat 0#32 &&& 1024#32 = 0#32 := by
        assumption
      rwa [hka] at h
    have hgb : x2.img.us.getD x.a.b 0#32 &&& 1024#32 = 0#32 := by
      have h : x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32
          (ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b >>> 32))).toNat 0#32 &&& 1024#32 = 0#32 := by
        assumption
      rwa [hkb] at h
    have hna := ConLecheX86.F2.Prove.Kept.guard_eq x2.img.us x.a.a
    have hnb := ConLecheX86.F2.Prove.Kept.guard_eq x2.img.us x.a.b
    rw [hga, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep2.1 hla2] at hna
    rw [hgb, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep2.1 hlb2] at hnb
    xcut (.after v2 σ2 x2 φ2)
    case pre =>
      refine ⟨hr2, hfr, ?_⟩
      rw [defeq_mv V K hKd n x (by omega)]
      exact memo_after hab hpr (door_open hpx) hrun (by simpa using hna) (by simpa using hnb)
    case mem =>
      simp only [CMem, FTop, FMid, KCells, StoreCells2]
      rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
      xsep hm

/-! ## The look -/

theorem and_l {b c : Bool} (h : b = false) : (b && c) = false := by rw [h]; rfl

theorem and_r {b c : Bool} (h : c = false) : (b && c) = false := by rw [h, Bool.and_false]

/-- The pair's own words out of its slot. -/
theorem slot_lo {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 (pack p q))).toNat = p := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, pack_toNat hp hq]; omega

theorem slot_hi {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 (pack p q >>> 32))).toNat = q := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pack_toNat hp hq]; omega

set_option maxHeartbeats 8000000 in
/-- **`defeq__mqlook`**: two equal sides: yes; else `pm_get`; a miss: on to the phase's entries where a key's bit is set, else to the question itself. -/
theorem r_look {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (pmGetK V ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (p q : Handle) (dw : BitVec 64) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.look σ1 x1 φ1 p q dw) := by
  xenter hk
  obtain ⟨hax, hdw, ⟨hs, hst, hprobe, hrep1, hG1, hX1, hpk1, hφ1'⟩, hlp, hlq, hpl, hpx, hto⟩ := hpre
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, -, hacc, -, hφ1, -, hab⟩ := id hst
  have hp32 : p < 2 ^ 32 := hlp.lt32 hrep1.1.wf
  have hq32 : q < 2 ^ 32 := hlq.lt32 hrep1.1.wf
  have hlo := slot_lo hp32 hq32
  have hhi := slot_hi hp32 hq32
  obtain ⟨pw, hpw⟩ : ∃ w, w = pack p q := ⟨_, rfl⟩
  rw [← hpw] at hax hlo hhi
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := fr_lits s.regs.rsp.toBitVec
  simp only [CMem, FTop, MidD]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6]
  xrun hk
  ·
    rename_i he
    rw [hax] at he
    have hpq : p ≠ q := by
      intro e
      have h : BitVec.setWidth 32 pw = BitVec.setWidth 32 (pw >>> 32) := by
        apply BitVec.eq_of_toNat_eq
        have h1 := hlo
        have h2 := hhi
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at h1 h2
        rw [h1, h2, e]
      rw [h, beq_self_eq_true] at he
      exact Bool.false_ne_true he.symm
    refine wpS_ent ?_ (fcall V K (bodyF := bodyF) (P := P) (φ1 := φ1) (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ MidL t dw pw ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec))
      (F := FTop V x P R ra t (MidL t dw pw)) hst (by xtgt) hpg (⟨p, q⟩ : HH) hng (by exact hs) hrep1 hG1 (by omega) (by omega)
      ⟨by show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = p; rw [hax]; exact hlo,
        by show (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rax.toBitVec >>> 32))).toNat = q; rw [hax]; exact hhi, hlp, hlq⟩ (by simp only [FTop]; xent) ?_)
    · simp only [CMem, FTop, MidL]
      rw [fr_top hs, l1, l2, l3, l4, l5, l6, hax]
      xent
    · intro s2 v σ2 x2 φ2 hm2 hres2 hs2 hrep2 hG2 hX2 hφ2 hpk2
      obtain ⟨hv, rfl⟩ : last σ1 x.e p q = v ∧ σ1 = σ2 := by
        have h : probeLast x.e p q σ1 = .ok (v, σ2) := hm2
        unfold probeLast at h
        injection h with h; injection h with h1 h2; exact ⟨h1, h2⟩
      have hax2 : s2.regs.rax.toBitVec.toNat = pgCode v := hres2
      have hfr2 : ∀ s3, InF t s3 → Fr V n x t σ1 x2 φ2 s3 := fun s3 h3 =>
        ⟨h3, hst, hprobe, hrep2, hG2, hX1, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hpk1 hpk2, by omega⟩
      have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
      have h15s : s2.regs.r15.toBitVec = x.B := by rw [hs2.2.1.2.2.2.2.2]; exact h15
      have hB2 : RdOK s2.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15s]; exact hacc2.1.2.1
      obtain ⟨-, -, -, hpt2, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep2.1 hlp
      obtain ⟨-, -, -, hqt2, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep2.1 hlq
      obtain ⟨hrd2, -⟩ := fr_acc V hst hs2
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s2.regs.rsp.toBitVec
      simp only [CMem, FTop, MidL, KCells, StoreCells2]
      rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
      xrun hk
      ·
        rename_i hz
        obtain ⟨r, hr, hr1⟩ := pg_some hax2 hz
        xcut (.hit r σ1 x2 φ2)
        case pre => exact ⟨hr1, hfr2 _ hs2, hto r σ1 (memo_hit hpq (by rw [probe_run, probeV_last (hv.trans hr)])), hpx⟩
        case mem =>
          refine Satisfies.mono (cmem_mid V (midL_mid t dw pw)) ?_
          simp only [CMem, FTop, MidL, KCells, StoreCells2]
          rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
          xsep hm
      all_goals
        have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
        have hn := hv.trans (pg_none hax2 hz)
      ·
        have hga : (x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 pw)).toNat 0#32 &&& 1024#32 == 0#32) = false := by assumption
        rw [hlo, ConLecheX86.F2.Prove.Kept.guard_eq, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep2.1 hlp] at hga
        xcut (.mask σ1 x2 φ2 p q dw)
        case pre => exact ⟨hlo, hhi, hdw, hfr2 _ hs2, ⟨hlp, hlq, hpl, hpx, hto⟩, hpq, hn, and_l (by simpa using hga)⟩
        case mem =>
          rw [← hpw]
          simp only [CMem, FTop, MidL, KCells, StoreCells2]
          rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
          xsep hm
      ·
        have hga : x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 pw)).toNat 0#32 &&& 1024#32 = 0#32 := by assumption
        have hgb : x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 (pw >>> 32))).toNat 0#32 &&& 1024#32 = 0#32 := by assumption
        rw [hlo] at hga
        rw [hhi] at hgb
        have hna := ConLecheX86.F2.Prove.Kept.guard_eq x2.img.us p
        have hnb := ConLecheX86.F2.Prove.Kept.guard_eq x2.img.us q
        rw [hga, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep2.1 hlp] at hna
        rw [hgb, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep2.1 hlq] at hnb
        xcut (.old σ1 x2 φ2 p q dw)
        case pre => exact ⟨hdw, hfr2 _ hs2, ⟨hlp, hlq, hpl, hpx, hto⟩, hpq, probeV_res hn (by simpa using hna) (by simpa using hnb)⟩
        case mem =>
          rw [← hpw]
          simp only [CMem, FTop, MidL, KCells, StoreCells2]
          rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
          xsep hm
      ·
        have hgb : (x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 (pw >>> 32))).toNat 0#32 &&& 1024#32 == 0#32) = false := by assumption
        rw [hhi, ConLecheX86.F2.Prove.Kept.guard_eq, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep2.1 hlq] at hgb
        xcut (.mask σ1 x2 φ2 p q dw)
        case pre => exact ⟨hlo, hhi, hdw, hfr2 _ hs2, ⟨hlp, hlq, hpl, hpx, hto⟩, hpq, hn, and_r (by simpa using hgb)⟩
        case mem =>
          rw [← hpw]
          simp only [CMem, FTop, MidL, KCells, StoreCells2]
          rw [fr_top hs2, m1, m2, m3, m4, m5, m6, ← h15s]
          xsep hm
  ·
    rename_i he
    rw [hax] at he
    have hpq : p = q := by
      have h := congrArg (fun w => (BitVec.setWidth 64 w).toNat) he
      first
        | exact (hlo.symm.trans h).trans hhi
        | (rw [← hlo, ← hhi]; simpa using h)
    xcut (.hit true σ1 x1 φ1)
    case pre => exact ⟨rfl, ⟨hs, hst, hprobe, hrep1, hG1, hX1, hpk1, hφ1'⟩, hto true σ1 (memo_refl hpq), hpx⟩
    case mem =>
      refine Satisfies.mono (cmem_mid V (midL_mid t dw pw)) ?_
      simp only [CMem, FTop, MidL]
      rw [fr_top hs, l1, l2, l3, l4, l5, l6]
      rw [hax] at hm
      xsep hm

set_option maxHeartbeats 8000000 in
/-- **`defeq__mqask`**: the entries of the phase. -/
theorem r_mask {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (pmGetLK V ng).Meets 0 (Kraken.Labels.label! "pm_get_l"))
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (p q : Handle) (dw : BitVec 64) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.mask σ1 x1 φ1 p q dw) := by
  xenter hk
  obtain ⟨hdi, hsi, hdw, ⟨hs, hst, hprobe, hrep1, hG1, hX1, hpk1, hφ1'⟩, ⟨hlp, hlq, hpl, hpx, hto⟩, hpq, hnone, hbits⟩ := hpre
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, -, hacc, -, hφ1, -, hab⟩ := id hst
  xrun hk
  refine wpS_ent (SepProp.entails_refl _) (fcall V K (bodyF := bodyF) (P := P) (φ1 := φ1) (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ MidL t dw (pack p q) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec))
      (F := FTop V x P R ra t (MidL t dw (pack p q))) hst (by xtgt) hpg (⟨p, q⟩ : HH) hng (by exact hs) hrep1 hG1 (by omega) (by omega)
      ⟨hdi, hsi, hlp, hlq⟩ (by simp only [FTop]; xent) ?_)
  intro s2 v σ2 x2 φ2 hm2 hres2 hs2 hrep2 hG2 hX2 hφ2 hpk2
  obtain ⟨hv, rfl⟩ : (if x.fe.ovl.isEmpty then none else σ1.getP x.e (p, q)) = v ∧ σ1 = σ2 := by
    have h : probePhase x.fe x.e p q σ1 = .ok (v, σ2) := hm2
    unfold probePhase at h
    injection h with h; injection h with h1 h2; exact ⟨h1, h2⟩
  have hpv := (probeV_phase hnone hbits).trans hv
  have hax2 : s2.regs.rax.toBitVec.toNat = pgCode v := hres2
  have hfr2 : ∀ s3, InF t s3 → Fr V n x t σ1 x2 φ2 s3 := fun s3 h3 =>
    ⟨h3, hst, hprobe, hrep2, hG2, hX1, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hpk1 hpk2, by omega⟩
  xrun hk
  · rename_i hz
    obtain ⟨r, hr, hr1⟩ := pg_some hax2 hz
    xcut (.hit r σ1 x2 φ2)
    case pre => exact ⟨hr1, hfr2 _ hs2, hto r σ1 (memo_hit hpq (by rw [probe_run, hpv.trans hr])), hpx⟩
    case mem => exact Satisfies.mono (cmem_mid V (midL_mid t dw (pack p q))) hm
  · rename_i hz
    xcut (.old σ1 x2 φ2 p q dw)
    case pre => exact ⟨hdw, hfr2 _ hs2, ⟨hlp, hlq, hpl, hpx, hto⟩, hpq, hpv.trans (pg_none hax2 hz)⟩
    case mem => exact hm

set_option maxHeartbeats 4000000 in
theorem r_hit {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V)
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (r : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.hit r σ1 x1 φ1) := by
  xenter hk
  obtain ⟨hax, ⟨hs, hfr⟩, hrun, hpx⟩ := hpre
  xrun hk
  xcut (.mqafter r σ1 x1 φ1)
  case pre => exact ⟨hit_sub hax, ⟨hs, hfr⟩, hrun, hpx⟩
  case mem => exact hm

/-- The middle slots with the answer in its own. -/
def MidO (t : MachineData) (dw : BitVec 64) (w : BitVec 32) (pw : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ dw) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₃₂ w) ∗
    memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ pw)

theorem midO_mid (t : MachineData) (dw : BitVec 64) (w : BitVec 32) (pw : BitVec 64) : MidO t dw w pw ⊢ FMid t :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (slot4_region _ _) (sepConj_mono_right (pointsTo64_memRegion _ _)))

set_option maxHeartbeats 16000000 in
theorem r_old {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V) (sv : SwView V)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack) (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow V K (f + 1) →
      (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (n : Nat) (hbelow : KnotBelow V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (p q : Handle) (dw : BitVec 64) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.old σ1 x1 φ1 p q dw) := by
  xenter hk
  obtain ⟨hdw, ⟨hs, hst, hprobe, hrep1, hG1, hX1, hpk1, hφ1'⟩, ⟨hlp, hlq, hpl, hpx, hto⟩, hpq, hnone⟩ := hpre
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, -, hacc, -, hφ1, -, hab⟩ := id hst
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hp32 : p < 2 ^ 32 := hlp.lt32 hrep1.1.wf
  have hq32 : q < 2 ^ 32 := hlq.lt32 hrep1.1.wf
  have hlo := slot_lo hp32 hq32
  have hhi := slot_hi hp32 hq32
  have hka := key_lo (b := x.a.b) ha32
  have hkb := key_hi ha32 hb32
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hs.2.1.2.2.2.2.1]; exact h14
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact hacc.1.1
  have hw := sv.rep hrep1
  obtain ⟨hrd, hwr⟩ := fr_acc V hst hs
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := fr_lits s.regs.rsp.toBitVec
  simp only [CMem, FTop, MidL]
  rw [fr_top hs, l1, l2, l3, l4, l5, l6, sv.cells, ← h14s]
  simp only [ConLecheX86.Hand.Kept.HmW.cells]
  xrun hk
  have hrepg := sv.rep_set (gateOf σ1.hm.w (-1)) hrep1
  have hGg := sv.geom_set (gateOf σ1.hm.w (-1)) hG1
  refine wpS_ent ?_ (bcall V K (P := P) (φ1 := φ1) (σ1 := { σ1 with hm := { σ1.hm with w := gateOf σ1.hm.w (-1) } })
      (x1 := sv.setSw x1 (gateOf σ1.hm.w (-1))) (M := MidL t dw (pack p q)) hbody hbelow (by xtgt) ⟨hka, hkb, hdw⟩
      ⟨by exact hs, hst, hprobe, hrepg, hGg, hX1, by rw [sv.img_set]; exact hpk1, hφ1'⟩ ?_)
  · simp only [CMem, FTop, MidL]
    rw [fr_top hs, l1, l2, l3, l4, l5, l6, sv.cells_set, ← h14s]
    simp only [ConLecheX86.Hand.Kept.HmW.cells, gateOf, hw, shut_eq]
    xent
  intro s2 v2 σ2 x2 φ2 hm2 hr2 hf2 hX2'
  obtain ⟨hs2, -, -, hrep2, hG2, hXσ, hpkσ, hφ2⟩ := id hf2
  have hX2' : σ1.store.Ext σ2.store := hX2'
  have hrun2 : mqRestH (bdM V K bodyF (f + 1) x) σ1 = .ok (v2, { σ2 with hm := { σ2.hm with w := gateOf σ2.hm.w 0 } }) := rest_run hm2
  have h14s2 : s2.regs.r14.toBitVec = x.S := by rw [hs2.2.1.2.2.2.2.1]; exact h14
  have hSw2 : WrOK s2.regs.r14.toBitVec 4096 := by rw [h14s2]; exact hacc.1.1
  have hw2 := sv.rep hrep2
  obtain ⟨hrd2, hwr2⟩ := fr_acc V hst hs2
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s2.regs.rsp.toBitVec
  simp only [CMem, FTop, MidL]
  rw [fr_top hs2, m1, m2, m3, m4, m5, m6, sv.cells, ← h14s2]
  simp only [ConLecheX86.Hand.Kept.HmW.cells]
  xrun hk
  have hrep3 := sv.rep_set (gateOf σ2.hm.w 0) hrep2
  have hG3 := sv.geom_set (gateOf σ2.hm.w 0) hG2
  refine wpS_ent ?_ (fcall V K (bodyF := bodyF) (P := P) (φ1 := φ2) (σ1 := { σ2 with hm := { σ2.hm with w := gateOf σ2.hm.w 0 } })
      (x1 := sv.setSw x2 (gateOf σ2.hm.w 0)) (F := FTop V x P R ra t (MidO t dw (BitVec.setWidth 32 s2.regs.rax.toBitVec) (pack p q)))
      (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ MidO t dw (BitVec.setWidth 32 s2.regs.rax.toBitVec) (pack p q) ∗
          (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec))
      hst (by xtgt) hpp (⟨p, q, v2⟩ : HHB) hnp (by exact hs2) hrep3 hG3 (by omega) (by omega)
      ⟨hlo, hhi, zxB hr2, hlp.ext hX2', hlq.ext hX2'⟩ (by simp only [FTop]; xent) ?_)
  · simp only [CMem, FTop, MidO]
    rw [fr_top hs2, m1, m2, m3, m4, m5, m6, sv.cells_set, ← h14s2]
    simp only [ConLecheX86.Hand.Kept.HmW.cells, gateOf, hw2]
    xent
  intro s3 u σ3 x3 φ3 hm3 _ hs3 hrep3' hG3' hX3 hφ3 hpk3
  have hu3 : putBM x.fe x.e p q v2 { σ2 with hm := { σ2.hm with w := gateOf σ2.hm.w 0 } } = .ok ((), σ3) := by cases u; exact hm3
  have hX3' : σ2.store.Ext σ3.store := hX3
  have hpk3' : KPadsKept σ2.store σ3.store x2.img x3.img := by have h := hpk3; rw [sv.img_set] at h; exact h
  obtain ⟨hrd3, -⟩ := fr_acc V hst hs3
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := fr_lits s3.regs.rsp.toBitVec
  simp only [CMem, FTop, MidO]
  rw [fr_top hs3, n1, n2, n3, n4, n5, n6]
  xrun hk
  xcut (.mqafter v2 σ3 x3 φ3)
  case pre =>
    exact ⟨zxB hr2, ⟨hs3, hst, hprobe, hrep3', hG3', hXσ.trans hX3',
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hXσ hX3' hpkσ hpk3', by omega⟩,
      hto v2 σ3 (memo_miss hpq (by rw [probe_run, hnone]) (door_open hpl) hrun2 hu3), hpx⟩
  case mem =>
    refine Satisfies.mono (cmem_mid V (midO_mid t dw (BitVec.setWidth 32 s2.regs.rax.toBitVec) (pack p q))) ?_
    simp only [CMem, FTop, MidO]
    rw [fr_top hs3, n1, n2, n3, n4, n5, n6]
    xsep hm

end Defeq

end ConLecheX86.F2.Prove.F7
