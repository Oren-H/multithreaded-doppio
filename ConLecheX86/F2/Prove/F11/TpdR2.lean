import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.PartKLend
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TpdR2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
open_if_ns ConLecheX86.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)

variable (T : TierI)

/-! ## The model's steps at the two cuts (lemmas about runs of the model only) -/

namespace R2

open_if_ns ConLecheX86.Prove.F11.PartTpd.R2
/-- The `__c4 → __c6` step of the debt: the four abstraction calls ran, the debt moves to `restCmp`. -/
theorem owe_c6 {a : Args} {fe : EnvV} {i : Nat} {σ0 σ σ1 σ2 σ3 σ4 : RState} {ac a' bc b' : Handle}
    (h1 : @targetCanonParamsF2 RState T.I a.M.pfvs (pairA a i) σ = .ok (ac, σ1))
    (h2 : @targetAbsF2 RState T.I a.p.memberNames a.lv (IbList.hs a.hv) ac σ1 = .ok (a', σ2))
    (h3 : @targetCanonParamsF2 RState T.I a.M.pfvs (pairB a i) σ2 = .ok (bc, σ3))
    (h4 : @targetAbsF2 RState T.I a.p.memberNames a.lv (IbList.hs a.hv) bc σ3 = .ok (b', σ4))
    (h : Owe T a fe σ0 (tpdRestAt T a fe i) σ) : Owe T a fe σ0 (restCmp T a fe i a' b') σ4 := by
  intro v σ' hr
  apply h
  rw [tpdRestAt_eq, AM.bind_ok h1, AM.bind_ok h2, AM.bind_ok h3, AM.bind_ok h4]
  exact hr

/-- The syntactic hit: the pair passed with no inference. -/
theorem done_syn {a : Args} {fe : EnvV} {i : Nat} {σ0 σ : RState} {a' b' : Handle} (hab : a' = b')
    (h : Owe T a fe σ0 (restCmp T a fe i a' b') σ) : Done T a fe σ0 (i + 1) σ := by
  subst hab
  intro v σ' hr
  apply h
  simp only [restCmp, beq_self_eq_true, ite_true]
  exact hr

/-- The defeq accepted after the two inferences: the pair passed. -/
theorem done_defeq {a : Args} {fe : EnvV} {i : Nat} {σ0 σ σ1 σ2 σ3 : RState} {a' b' t1 t2 : Handle}
    (hab : a' ≠ b')
    (h5 : @inferTypeCore RState T.I a.mode fe checkFuel (dArg a) a' σ = .ok (t1, σ1))
    (h6 : @inferTypeCore RState T.I a.mode fe checkFuel (dArg a) b' σ1 = .ok (t2, σ2))
    (h7 : @isDefEqCore RState T.I a.mode fe checkFuel (dArg a) a' b' σ2 = .ok (true, σ3))
    (h : Owe T a fe σ0 (restCmp T a fe i a' b') σ) : Done T a fe σ0 (i + 1) σ3 := by
  intro v σ' hr
  apply h
  have hb : (a' == b') = false := by simpa using hab
  simp only [restCmp, hb, Bool.false_eq_true, ite_false]
  rw [AM.bind_ok h5, AM.bind_ok h6, AM.bind_ok h7]
  exact hr

/-- The defeq refused: the model's answer is `false`. -/
theorem ans_defeq {a : Args} {fe : EnvV} {i : Nat} {σ0 σ σ1 σ2 σ3 : RState} {a' b' t1 t2 : Handle}
    (hab : a' ≠ b')
    (h5 : @inferTypeCore RState T.I a.mode fe checkFuel (dArg a) a' σ = .ok (t1, σ1))
    (h6 : @inferTypeCore RState T.I a.mode fe checkFuel (dArg a) b' σ1 = .ok (t2, σ2))
    (h7 : @isDefEqCore RState T.I a.mode fe checkFuel (dArg a) a' b' σ2 = .ok (false, σ3))
    (h : Owe T a fe σ0 (restCmp T a fe i a' b') σ) : ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe σ0 = .ok (false, σ3) := by
  apply h
  have hb : (a' == b') = false := by simpa using hab
  simp only [restCmp, hb, Bool.false_eq_true, ite_false]
  rw [AM.bind_ok h5, AM.bind_ok h6, AM.bind_ok h7]
  rfl

theorem igeom_trans {x y z : KImg T.V} (h1 : IGeom T x y) (h2 : IGeom T y z) : IGeom T x z :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-! ## The memory at a cut with the three u32 lists opened -/

variable [XHost]

/-- The memory of a cut inside the pair, with the frame's own words `fc` and the argument records `A`. -/
def MemF (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64)
    (fc A : SepProp) : SepProp :=
  ((sp + 120#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗ fc ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ A ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R

/-- The argument records with the TMAJ's pure part out and the three u32 lists opened. -/
def argO (a : IArgs T Args) (tm : List (BitVec 64)) (L : ConLecheX86.Prove.F11.PartTpd.R2.L3) : SepProp :=
  (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ IbList a.a.hA a.a.hv ∗
    (a.a.mA ↦₆₄ᵣ* tm) ∗ (tmDs tm ↦₃₂ᵣ* L.1) ∗ (tmPfvs tm ↦₃₂ᵣ* L.2.1) ∗ CsRO (tmCtors tm) a.a.M.ctors ∗
    NfsTblRO (tmNfs tm) a.a.M.nfs ∗ (a.a.edsA ↦₃₂ᵣ* L.2.2)

/-- The pure facts of the opened records. -/
def LOK (a : IArgs T Args) (tm : List (BitVec 64)) (L : ConLecheX86.Prove.F11.PartTpd.R2.L3) : Prop :=
  (TmOK a.a.M tm ∧ RdOK a.a.mA 64) ∧
    (L.1.map BitVec.toNat = a.a.M.ds ∧ RdOK (tmDs tm) (4 * L.1.length)) ∧
    (L.2.1.map BitVec.toNat = a.a.M.pfvs ∧ RdOK (tmPfvs tm) (4 * L.2.1.length)) ∧
    (L.2.2.map BitVec.toNat = a.a.eds ∧ RdOK a.a.edsA (4 * L.2.2.length))

theorem argCells_open (a : IArgs T Args) (tm : List (BitVec 64)) :
    argCells T a tm ⊢ ∃∗ L : ConLecheX86.Prove.F11.PartTpd.R2.L3, ⌜LOK T a tm L⌝ ∗ argO T a tm L := by
  unfold argCells TmajROw HsRO
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun ev => Entails.sepExists_elim fun pv => Entails.sepExists_elim fun dv => ?_
  refine Entails.sepExists_right (dv, pv, ev) ?_
  rw [ConLecheX86.Prove.F11.PartTpd.R2.shape9]
  refine pure_elim fun h1 => pure_elim fun h2 => pure_elim fun h3 => pure_elim fun h4 => ?_
  exact pure_intro (φ := LOK T a tm (dv, pv, ev)) ⟨h1, h2, h3, h4⟩

theorem argCells_close (a : IArgs T Args) (tm : List (BitVec 64)) (L : ConLecheX86.Prove.F11.PartTpd.R2.L3) (h : LOK T a tm L) :
    argO T a tm L ⊢ argCells T a tm := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold argCells TmajROw HsRO
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_right L.2.2 (Entails.sepExists_right L.2.1 (Entails.sepExists_right L.1 ?_))
  rw [ConLecheX86.Prove.F11.PartTpd.R2.shape9]
  exact entails_trans (entails_trans (entails_trans (pure_intro h4) (pure_intro h3)) (pure_intro h2))
    (pure_intro h1)

theorem memF_open (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64)
    (fc : SepProp) (tm : List (BitVec 64)) :
    MemF T a R ra t g sp fc (argCells T a tm) ⊢ ∃∗ L : ConLecheX86.Prove.F11.PartTpd.R2.L3, ⌜LOK T a tm L⌝ ∗ MemF T a R ra t g sp fc (argO T a tm L) := by
  unfold MemF
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (argCells_open T a tm))))))))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun L => Entails.sepExists_right L ?_
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  exact entails_refl _

theorem memF_close (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64)
    (fc : SepProp) (tm : List (BitVec 64)) (L : ConLecheX86.Prove.F11.PartTpd.R2.L3) (h : LOK T a tm L) :
    MemF T a R ra t g sp fc (argO T a tm L) ⊢ MemF T a R ra t g sp fc (argCells T a tm) := by
  unfold MemF
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (argCells_close T a tm L h))))))))))

end R2

variable [XHost]

end
end ConLecheX86.F2.Prove.F11.PartTpd
