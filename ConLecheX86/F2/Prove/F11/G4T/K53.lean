import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.Prove.F11.G4T.MajorOfMem
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf (tagOf_const viewConst_const spine_model getAppFn_hit
  getAppArgs_hit tagOf_other)
open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (numArgsS_len)

/-! ## The model: the rest of `targetK53` at the cuts -/

noncomputable section Model

variable (T : TierI)

def kNest (a : Args) (fe : EnvV) (us' : Handle) (lp : List Handle) (app : Handle) : RM Bool := do
  if ← @nestOcc RState T.I a.p.memberNames 0 0 app then
    @targetClassMatchF2 RState T.I a.mode fe a.p a.fts a.Mc.pfvs a.Mc.lvls a.Mc.ds us' lp
  else pure false

def kApp (a : Args) (fe : EnvV) (us' : Handle) (lp : List Handle) (hc : Handle) (rest : List Handle) :
    RM Bool := do
  let app ← @mkAppNF2 RState T.I hc rest
  kNest T a fe us' lp app

def kD (a : Args) (fe : EnvV) (I' us' : Handle) (la ma : List Handle) : RM Bool := do
  let le ← (la.drop a.Mc.nPc).mapM fun b => @eraseFVarTysF2 RState T.I b
  let me ← (ma.drop a.Mc.nPc).mapM fun b => @eraseFVarTysF2 RState T.I b
  if le != me then pure false
  else do
    let hd ← @internConstEF2 RState T.I I' us'
    kApp T a fe us' (la.take a.Mc.nPc) hd (la.take a.Mc.nPc)

theorem model_none {a : Args} {fe : EnvV} {σ0 : RState}
    (hs : @stripPis RState T.I a.tele.length a.f σ0 = .ok (none, σ0)) :
    model T a fe σ0 = .ok (false, σ0) := by
  unfold model targetK53F2
  rw [RM.bind_ok hs]; rfl

theorem model_erase_ne {a : Args} {fe : EnvV} {σ0 σ1 σ2 : RState} {tw ew et : List Handle} {lw : Handle}
    (hs : @stripPis RState T.I a.tele.length a.f σ0 = .ok (some (tw, lw), σ0))
    (h1 : tw.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ0 = .ok (ew, σ1))
    (h2 : a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (et, σ2)) (hne : ew ≠ et) :
    model T a fe σ0 = .ok (false, σ2) := by
  unfold model targetK53F2
  rw [RM.bind_ok hs]; dsimp only
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  rfl

/-- The model up to the tag test, the strip and the erasures run and equal. -/
theorem model_pre {a : Args} {fe : EnvV} {σ0 σ1 σ2 : RState} {tw ew : List Handle} {lw : Handle}
    (hs : @stripPis RState T.I a.tele.length a.f σ0 = .ok (some (tw, lw), σ0))
    (h1 : tw.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ0 = .ok (ew, σ1))
    (h2 : a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (ew, σ2))
    {lh mh : Handle} (hfl : @getAppFn RState T.I coreWalkFuel lw σ2 = .ok (lh, σ2))
    (hfm : @getAppFn RState T.I coreWalkFuel a.majDom σ2 = .ok (mh, σ2)) :
    model T a fe σ0 = (do
      if (← @tagOf RState T.I lh) == ETag.const && (← @tagOf RState T.I mh) == ETag.const then
        match ← @viewConst RState T.I lh with
        | none => failDanglingE
        | some (I', us') =>
          match ← @viewConst RState T.I mh with
          | none => failDanglingE
          | some (I, _) => do
            let la ← @getAppArgs RState T.I coreWalkFuel lw
            let ma ← @getAppArgs RState T.I coreWalkFuel a.majDom
            if !(I' == I && la.length == ma.length) then pure false
            else kD T a fe I' us' la ma
      else pure false : RM Bool) σ2 := by
  unfold model targetK53F2
  rw [RM.bind_ok hs]; dsimp only
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok hfl, RM.bind_ok hfm]
  rfl

/-- The tag of an expression node, read by the model: `.const` exactly when the header's tag byte is 4. -/
theorem tagOf_view {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    ∃ tg, @tagOf RState T.I h σ = .ok (tg, σ) ∧ (tg = ETag.const ↔ ConLecheX86.Prove.Store.tagOf (.e v) = 4) := by
  cases v <;> exact ⟨_, by simp only [ConLecheX86.Model.Ind.tagOf, getStore, T.store_eq, hv, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]; rfl, by
        simp [ConLecheX86.Prove.Store.tagOf]⟩

/-- A spine whose argument count is defined has its argument list defined. -/
theorem appArgs_of_numArgs {st : Store} : ∀ (N : Nat) {h : Handle} {n k : Nat} (acc : List Handle), h < N →
    Red.numArgsS st h n = some k → ∃ r, Red.appArgsAccS st h acc = some r
  | 0, _, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, acc, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf] at hk
          rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf]
          exact appArgs_of_numArgs N (a :: acc) (Nat.lt_of_lt_of_le hf (Nat.le_of_lt_succ hh)) hk
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna]
        exact ⟨_, rfl⟩

/-- The tag test fails: the model answers `false`. -/
theorem model_tag_ne {a : Args} {fe : EnvV} {σ0 σ1 σ2 : RState} {tw ew : List Handle} {lw : Handle}
    (hs : @stripPis RState T.I a.tele.length a.f σ0 = .ok (some (tw, lw), σ0))
    (h1 : tw.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ0 = .ok (ew, σ1))
    (h2 : a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (ew, σ2))
    {lh mh : Handle} (hfl : @getAppFn RState T.I coreWalkFuel lw σ2 = .ok (lh, σ2))
    (hfm : @getAppFn RState T.I coreWalkFuel a.majDom σ2 = .ok (mh, σ2))
    {vl vm : NodeE} (hvl : σ2.store.viewE? lh = some vl) (hvm : σ2.store.viewE? mh = some vm)
    (hne : ¬ (ConLecheX86.Prove.Store.tagOf (.e vl) = 4 ∧ ConLecheX86.Prove.Store.tagOf (.e vm) = 4)) :
    model T a fe σ0 = .ok (false, σ2) := by
  rw [model_pre T hs h1 h2 hfl hfm]
  obtain ⟨tl, htl, el⟩ := tagOf_view T hvl
  obtain ⟨tm, htm, em⟩ := tagOf_view T hvm
  rw [RM.bind_ok htl, RM.bind_ok htm]
  have : (tl == ETag.const && tm == ETag.const) = false := by
    cases h : tl == ETag.const <;> cases h' : tm == ETag.const <;> simp_all
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Both heads are constants; their names or the argument counts differ: `false`. -/
theorem model_head_ne {a : Args} {fe : EnvV} {σ0 σ1 σ2 : RState} {tw ew : List Handle} {lw : Handle}
    (hs : @stripPis RState T.I a.tele.length a.f σ0 = .ok (some (tw, lw), σ0))
    (h1 : tw.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ0 = .ok (ew, σ1))
    (h2 : a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (ew, σ2))
    {lh mh : Handle} (hfl : @getAppFn RState T.I coreWalkFuel lw σ2 = .ok (lh, σ2))
    (hfm : @getAppFn RState T.I coreWalkFuel a.majDom σ2 = .ok (mh, σ2))
    {I' us' I us : Handle} (hvl : σ2.store.viewE? lh = some (.const I' us'))
    (hvm : σ2.store.viewE? mh = some (.const I us)) {la ma : List Handle}
    (hal : @getAppArgs RState T.I coreWalkFuel lw σ2 = .ok (la, σ2))
    (ham : @getAppArgs RState T.I coreWalkFuel a.majDom σ2 = .ok (ma, σ2))
    (hne : ¬ (I' = I ∧ la.length = ma.length)) :
    model T a fe σ0 = .ok (false, σ2) := by
  rw [model_pre T hs h1 h2 hfl hfm]
  rw [RM.bind_ok (tagOf_const T hvl), RM.bind_ok (tagOf_const T hvm)]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [RM.bind_ok (viewConst_const T hvl)]; dsimp only
  rw [RM.bind_ok (viewConst_const T hvm)]; dsimp only
  rw [RM.bind_ok hal, RM.bind_ok ham]
  have : (!(I' == I && la.length == ma.length)) = true := by
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_cases h : I' = I
    · exact Or.inr fun h' => hne ⟨h, h'⟩
    · exact Or.inl h
  simp only [this, ↓reduceIte]
  rfl

/-- Both heads the same constant, the counts equal: the model goes on with `kD`. -/
theorem model_kD {a : Args} {fe : EnvV} {σ0 σ1 σ2 : RState} {tw ew : List Handle} {lw : Handle}
    (hs : @stripPis RState T.I a.tele.length a.f σ0 = .ok (some (tw, lw), σ0))
    (h1 : tw.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ0 = .ok (ew, σ1))
    (h2 : a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (ew, σ2))
    {lh mh : Handle} (hfl : @getAppFn RState T.I coreWalkFuel lw σ2 = .ok (lh, σ2))
    (hfm : @getAppFn RState T.I coreWalkFuel a.majDom σ2 = .ok (mh, σ2))
    {I' us' us : Handle} (hvl : σ2.store.viewE? lh = some (.const I' us'))
    (hvm : σ2.store.viewE? mh = some (.const I' us)) {la ma : List Handle}
    (hal : @getAppArgs RState T.I coreWalkFuel lw σ2 = .ok (la, σ2))
    (ham : @getAppArgs RState T.I coreWalkFuel a.majDom σ2 = .ok (ma, σ2))
    (hl : la.length = ma.length) :
    model T a fe σ0 = kD T a fe I' us' la ma σ2 := by
  rw [model_pre T hs h1 h2 hfl hfm]
  rw [RM.bind_ok (tagOf_const T hvl), RM.bind_ok (tagOf_const T hvm)]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [RM.bind_ok (viewConst_const T hvl)]; dsimp only
  rw [RM.bind_ok (viewConst_const T hvm)]; dsimp only
  rw [RM.bind_ok hal, RM.bind_ok ham]
  simp only [beq_self_eq_true, hl, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem kD_ne {a : Args} {fe : EnvV} {I' us' : Handle} {la ma le me : List Handle} {σ2 σ3 σ4 : RState}
    (h3 : (la.drop a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ2 = .ok (le, σ3))
    (h4 : (ma.drop a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ3 = .ok (me, σ4)) (hne : le ≠ me) :
    kD T a fe I' us' la ma σ2 = .ok (false, σ4) := by
  unfold kD
  rw [RM.bind_ok h3, RM.bind_ok h4]
  simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  rfl

theorem kD_eq {a : Args} {fe : EnvV} {I' us' : Handle} {la ma le : List Handle} {σ2 σ3 σ4 σ5 : RState}
    {hd : Handle}
    (h3 : (la.drop a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ2 = .ok (le, σ3))
    (h4 : (ma.drop a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ3 = .ok (le, σ4))
    (h5 : @internConstEF2 RState T.I I' us' σ4 = .ok (hd, σ5)) :
    kD T a fe I' us' la ma σ2 = kApp T a fe us' (la.take a.Mc.nPc) hd (la.take a.Mc.nPc) σ5 := by
  unfold kD
  rw [RM.bind_ok h3, RM.bind_ok h4]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact RM.bind_ok h5

theorem kApp_cons {a : Args} {fe : EnvV} {us' : Handle} {lp : List Handle} {hc hc' b : Handle}
    {rest : List Handle} {σ σ' : RState} (h : ConLecheX86.Model.M3c.mkAppHF2 hc b σ = .ok (hc', σ')) :
    kApp T a fe us' lp hc (b :: rest) σ = kApp T a fe us' lp hc' rest σ' := by
  have h' : @internEF2 RState T.I (.app hc b) σ = .ok (hc', σ') := by
    rw [tier_internE T]; exact h
  unfold kApp
  simp only [ConLecheX86.Model.Ind.mkAppNF2]
  rw [bind_assoc, RM.bind_ok h']

theorem kApp_nil {a : Args} {fe : EnvV} {us' : Handle} {lp : List Handle} {hc : Handle} {σ : RState} :
    kApp T a fe us' lp hc [] σ = kNest T a fe us' lp hc σ := by
  unfold kApp; simp only [ConLecheX86.Model.Ind.mkAppNF2]; rfl

theorem kNest_false {a : Args} {fe : EnvV} {us' : Handle} {lp : List Handle} {app : Handle} {σ σ' : RState}
    (h : @nestOcc RState T.I a.p.memberNames 0 0 app σ = .ok (false, σ')) :
    kNest T a fe us' lp app σ = .ok (false, σ') := by
  unfold kNest; rw [RM.bind_ok h]; rfl

theorem kNest_true {a : Args} {fe : EnvV} {us' : Handle} {lp : List Handle} {app : Handle} {σ σ' : RState}
    (h : @nestOcc RState T.I a.p.memberNames 0 0 app σ = .ok (true, σ')) :
    kNest T a fe us' lp app σ =
      @targetClassMatchF2 RState T.I a.mode fe a.p a.fts a.Mc.pfvs a.Mc.lvls a.Mc.ds us' lp σ' := by
  unfold kNest; rw [RM.bind_ok h]; rfl

end Model

/-! ## The code: the file's first function -/

open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53

/-! ## The argument records opened -/

noncomputable section Machine

variable [XHost]

/-- The argument records with their views opened (read-only words and lists). -/
def CellsU (a : Args) : SepProp :=
  (a.pA ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* a.mw) ∗ HsRO a.ftA a.fts ∗ (a.mA ↦₆₄ᵣ* a.tm) ∗
    HsRO (tmDs a.tm) a.Mc.ds ∗ HsRO (tmPfvs a.tm) a.Mc.pfvs ∗ CsRO (tmCtors a.tm) a.Mc.ctors ∗
    NfsTblRO (tmNfs a.tm) a.Mc.nfs ∗ HsRO a.teleA a.tele

/-- The views' pure facts. -/
def CellsOK (a : Args) : Prop :=
  (RdOK a.pA (8 * a.hdr.length) ∧ RdOK (shMembers a.hdr) (8 * a.mw.length)) ∧ (TmOK a.Mc a.tm ∧ RdOK a.mA 64)

theorem cells_open (a : Args) : cells a = ⌜CellsOK a⌝ ∗ CellsU a := by
  unfold ConLecheX86.Prove.F11.G4T.K53.cells ShapeRO TmajROw CellsU CellsOK
  simp only [sepConj_assoc]
  rw [sepConj_pure_left_comm (HsRO a.ftA a.fts), sepConj_pure_left_comm (shMembers a.hdr ↦₆₄ᵣ* a.mw),
    sepConj_pure_left_comm (a.pA ↦₆₄ᵣ* a.hdr), pure_sepConj_pure_assoc]

/-! ## The frame: 120 bytes of slots and the four saved words below the return cell -/

/-- The slots the cuts do not fix (byte offsets from the frame's `rsp`). -/
structure FrW where
  f40 : BitVec 64
  f48 : BitVec 64
  f56 : BitVec 64
  f64 : BitVec 64
  f72 : BitVec 64
  f80 : BitVec 64
  f88 : BitVec 64
  f96 : BitVec 64
  f104 : BitVec 64
  f112 : BitVec 64

variable (T : TierI)

/-- The frame at `r` (the frame's `rsp`, the entry's `rsp - 152`): the five slots written first, the others,
the four saved words, the return cell, the stack area below. -/
def Fr (x : IArgs T Args) (t : MachineData) (ra : Int64) (r : BitVec 64) (w : FrW) : SepProp :=
  (r ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r8.toBitVec) ∗
  ((r + 24#64) ↦₆₄ t.regs.r9.toBitVec) ∗ ((r + 32#64) ↦₆₄ x.rt) ∗ ((r + 40#64) ↦₆₄ w.f40) ∗
  ((r + 48#64) ↦₆₄ w.f48) ∗ ((r + 56#64) ↦₆₄ w.f56) ∗ ((r + 64#64) ↦₆₄ w.f64) ∗ ((r + 72#64) ↦₆₄ w.f72) ∗
  ((r + 80#64) ↦₆₄ w.f80) ∗ ((r + 88#64) ↦₆₄ w.f88) ∗ ((r + 96#64) ↦₆₄ w.f96) ∗
  ((r + 104#64) ↦₆₄ w.f104) ∗ ((r + 112#64) ↦₆₄ w.f112) ∗
  ((r + 120#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 128#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 136#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 144#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 152#64) ↦₆₄ ra.toBitVec) ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- A W_IB list with its alignment bytes. -/
def Lst (a : BitVec 64) (vs : List (BitVec 32)) : SepProp :=
  IbList a vs ∗ memRegion (a + BitVec.ofNat 64 (4 * vs.length)) (round8 (4 * vs.length) - 4 * vs.length)

/-- The room's top after a list of `n` handles at `a`. -/
abbrev nx (a : BitVec 64) (n : Nat) : BitVec 64 := a + BitVec.ofNat 64 (round8 (4 * n))

/-- The memory at a cut: the reduction state, the room at the top `tp` with its used part `J`, the opened
records, the frame at `r`, the caller's frame `R`. -/
def MemC (x : IArgs T Args) (t : MachineData) (ra : Int64) (R : SepProp) (r : BitVec 64) (xc : KImg T.V)
    (φc : Nat) (tp : BitVec 64) (J : SepProp) (w : FrW) : SepProp :=
  (KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc false ∗ IbRoom x.S x.rb tp x.rl ∗ J ∗ CellsU x.a ∗
    Fr T x t ra r w) ∗ R

/-- What every cut after the entry keeps of the entry. -/
structure Fix (nd : Nat) (x : IArgs T Args) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  regs : regs x.σ x.a t
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK x.rb x.rt x.rl
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  cok : CellsOK x.a
  saved : Kraken.X64.SysV.SavedRegs t t

/-- The registers at every cut after the entry: the frame's `rsp`, `rbx` = SHAPE, `rbp` = TMAJ. -/
def CRegs (x : IArgs T Args) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152#64 ∧ s.regs.rbx.toBitVec = x.a.pA ∧
    s.regs.rbp.toBitVec = x.a.mA ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The image facts at a cut. -/
structure ImgOK (x : IArgs T Args) (σc : RState) (xc : KImg T.V) (φc : Nat) : Prop where
  rep : KRep T.V x.fe xc σc
  geo : IGeom T x.x xc
  acc : KAcc T.V x.S x.B xc
  ext : x.σ.store.Ext σc.store
  φle : φc ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img

/-- The room facts at a top `tp`. -/
def TopOK (x : IArgs T Args) (tp : BitVec 64) : Prop := IbRoomOK x.rb tp x.rl ∧ x.rt.toNat ≤ tp.toNat

/-! ## The cuts -/

inductive Cut where
  | entry
  | d (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (lh I' us' : Handle) (la ma : List Handle) (tA : BitVec 64)
      (w : FrW)
  | app (lh us' : Handle) (la : List Handle) (tA tj : BitVec 64) (i : Nat) (hc : Handle) (σi : RState)
      (xi : KImg T.V) (φi : Nat) (w : FrW)
  | names (lh us' : Handle) (la : List Handle) (tA tj : BitVec 64) (app : Handle) (σi : RState)
      (xi : KImg T.V) (φi : Nat) (i : Nat) (ns : List (BitVec 32)) (w : FrW)
  | fls (σ' : RState) (x' : KImg T.V) (φ' : Nat) (tp : BitVec 64) (w : FrW)
  | ret (v : Bool) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (tp : BitVec 64) (w : FrW)

structure DOK (x : IArgs T Args) (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (lh I' us' : Handle)
    (la ma : List Handle) (tA : BitVec 64) (w : FrW) : Prop where
  hmodel : model T x.a x.fe x.σ = kD T x.a x.fe I' us' la ma σ2
  himg : ImgOK T x σ2 x2 φ2
  hhead : σ2.store.viewE? lh = some (.const I' us')
  hlh : w.f56.toNat = lh
  hlen : la.length = ma.length
  hc : w.f64.toNat = la.length
  hc32 : la.length < 2 ^ 32
  hliveA : AllLiveH σ2.store la
  hliveM : AllLiveH σ2.store ma
  htA : w.f80 = tA
  htM : w.f112 = nx tA la.length
  htop : TopOK T x (nx (nx tA la.length) la.length)
  hfit : tA.toNat + 2 * round8 (4 * la.length) ≤ x.rl.toNat
  hrtA : x.rt.toNat ≤ tA.toNat
  htAal : tA.toNat % 8 = 0

def DMem (x : IArgs T Args) (t : MachineData) (ra : Int64) (R : SepProp) (r : BitVec 64) (x2 : KImg T.V)
    (φ2 : Nat) (la ma : List Handle) (tA : BitVec 64) (w : FrW) : SepProp :=
  MemC T x t ra R r x2 φ2 (nx (nx tA la.length) la.length)
    (memRegion x.rt (tA.toNat - x.rt.toNat) ∗ Lst tA (G0.cells32 la) ∗ Lst (nx tA la.length) (G0.cells32 ma)) w

/-- The facts in the application loop (`i` applications made, `hc` the last). -/
structure AppOK (x : IArgs T Args) (lh us' : Handle) (la : List Handle) (tA tj : BitVec 64) (i : Nat)
    (hc : Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (w : FrW) : Prop where
  hmodel : model T x.a x.fe x.σ =
    kApp T x.a x.fe us' (la.take x.a.Mc.nPc) hc ((la.take x.a.Mc.nPc).drop i) σi
  himg : ImgOK T x σi xi φi
  hhead : ∃ I', σi.store.viewE? lh = some (.const I' us')
  hlh : w.f56.toNat = lh
  hc32 : la.length < 2 ^ 32
  hliveA : AllLiveH σi.store la
  hlive : LiveE σi.store hc
  hle : i ≤ (la.take x.a.Mc.nPc).length
  hd : w.f88.toNat = (la.take x.a.Mc.nPc).length
  htA : w.f80 = tA
  htop : TopOK T x tj
  htMj : tA.toNat + round8 (4 * la.length) ≤ tj.toNat
  hrtA : x.rt.toNat ≤ tA.toNat
  htAal : tA.toNat % 8 = 0

/-- The used room in the loops: the junk below `LA`, `LA`, the junk above it up to `tj`. -/
def JApp (x : IArgs T Args) (la : List Handle) (tA tj : BitVec 64) : SepProp :=
  memRegion x.rt (tA.toNat - x.rt.toNat) ∗ Lst tA (G0.cells32 la) ∗
    memRegion (nx tA la.length) (tj.toNat - (nx tA la.length).toNat)

/-- The facts in the names loop. -/
structure NamesOK (x : IArgs T Args) (lh us' : Handle) (la : List Handle) (tA tj : BitVec 64) (app : Handle)
    (σi : RState) (xi : KImg T.V) (φi : Nat) (i : Nat) (ns : List (BitVec 32)) (w : FrW) : Prop where
  hmodel : model T x.a x.fe x.σ = kNest T x.a x.fe us' (la.take x.a.Mc.nPc) app σi
  himg : ImgOK T x σi xi φi
  hhead : ∃ I', σi.store.viewE? lh = some (.const I' us')
  hlh : w.f56.toNat = lh
  hc32 : la.length < 2 ^ 32
  hliveA : AllLiveH σi.store la
  hlive : LiveE σi.store app
  happ : w.f96.toNat = app
  hd : w.f88.toNat = (la.take x.a.Mc.nPc).length
  htA : w.f80 = tA
  hnA : w.f104 = tj
  hlen : ns.length = x.a.p.k
  hle : i ≤ x.a.p.k
  hnames : ∀ j, j < i → (ns.getD j 0#32).toNat = x.a.p.memberNames.getD j 0
  htop : TopOK T x (nx tj x.a.p.k)
  htjk : tj.toNat + round8 (4 * x.a.p.k) ≤ x.rl.toNat
  htMj : tA.toNat + round8 (4 * la.length) ≤ tj.toNat
  hrtA : x.rt.toNat ≤ tA.toNat
  htAal : tA.toNat % 8 = 0
  htjal : tj.toNat % 8 = 0

structure EndOK (x : IArgs T Args) (v : Bool) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (tp : BitVec 64) :
    Prop where
  model : model T x.a x.fe x.σ = .ok (v, σ')
  img : ImgOK T x σ' x' φ'
  top : TopOK T x tp

def EMem (x : IArgs T Args) (t : MachineData) (ra : Int64) (R : SepProp) (r : BitVec 64) (x' : KImg T.V)
    (φ' : Nat) (tp : BitVec 64) (w : FrW) : SepProp :=
  MemC T x t ra R r x' φ' tp (memRegion x.rt (tp.toNat - x.rt.toNat)) w

def cuts (nd : Nat) (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_target_k53"
    | .d .. => "ib_target_k53__d"
    | .app .. => "ib_target_k53__app"
    | .names .. => "ib_target_k53__names"
    | .fls .. => "ib_target_k53__false"
    | .ret .. => "ib_target_k53__ret"
  pre
    | .entry => fun s => s = t ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (k53C T nd).args x s ∧ (k53C T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .d σ2 x2 φ2 lh I' us' la ma tA w => fun s => CRegs T x t s ∧ Fix T nd x t ∧
        DOK T x σ2 x2 φ2 lh I' us' la ma tA w ∧ s.regs.rax.toBitVec.toNat = min x.a.Mc.nPc la.length
    | .app lh us' la tA tj i hc σi xi φi w => fun s => CRegs T x t s ∧ Fix T nd x t ∧
        AppOK T x lh us' la tA tj i hc σi xi φi w ∧ s.regs.r12.toBitVec.toNat = i ∧
        s.regs.rax.toBitVec.toNat = hc
    | .names lh us' la tA tj app σi xi φi i ns w => fun s => CRegs T x t s ∧ Fix T nd x t ∧
        NamesOK T x lh us' la tA tj app σi xi φi i ns w ∧ s.regs.rcx.toBitVec.toNat = i ∧
        s.regs.rdi.toBitVec.toNat = x.a.p.k ∧ s.regs.rax.toBitVec = tj ∧
        s.regs.rsi.toBitVec = shMembers x.a.hdr + BitVec.ofNat 64 (40 * i)
    | .fls σ' x' φ' tp _ => fun s => CRegs T x t s ∧ Fix T nd x t ∧ EndOK T x false σ' x' φ' tp
    | .ret v σ' x' φ' tp _ => fun s => CRegs T x t s ∧ Fix T nd x t ∧ EndOK T x v σ' x' φ' tp ∧
        s.regs.rax.toBitVec.toNat = v.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((k53C T nd).pre x t.noMem ∗ R))
    | .d _ x2 φ2 _ _ _ la ma tA w => fun s =>
        SepProp.Satisfies (DMem T x t ra R s.regs.rsp.toBitVec x2 φ2 la ma tA w)
    | .app _ _ la tA tj _ _ _ xi φi w => fun s =>
        SepProp.Satisfies (MemC T x t ra R s.regs.rsp.toBitVec xi φi tj (JApp T x la tA tj) w)
    | .names _ _ la tA tj _ _ xi φi _ ns w => fun s =>
        SepProp.Satisfies (MemC T x t ra R s.regs.rsp.toBitVec xi φi (nx tj x.a.p.k)
          (JApp T x la tA tj ∗ Lst tj ns) w)
    | .fls _ x' φ' tp w => fun s => SepProp.Satisfies (EMem T x t ra R s.regs.rsp.toBitVec x' φ' tp w)
    | .ret _ _ x' φ' tp w => fun s => SepProp.Satisfies (EMem T x t ra R s.regs.rsp.toBitVec x' φ' tp w)
  meas
    | .entry => fun _ => 2 ^ 64
    | .d .. => fun _ => 2 ^ 63
    | .app _ _ la _ _ i .. => fun _ => 2 ^ 62 + ((la.take x.a.Mc.nPc).length - i)
    | .names _ _ _ _ _ _ _ _ _ i .. => fun _ => 2 ^ 61 + (x.a.p.k - i)
    | .fls .. => fun _ => 1
    | .ret .. => fun _ => 0

end Machine

/-! ## The arena's 4-byte units: the fields a 16-byte node's word at unit `h + 2` holds -/

/-- Unit `h + 2` is the low half of `u64At us (h + 2) = pack a b` (`movl 8(%r15,%reg,4)`). -/
theorem unit_lo {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = a := by
  have h1 := ConLecheX86.Prove.Store.toNat_u64AtU us (h + 2)
  rw [hf] at h1
  simp only [pack, BitVec.toNat_ofNat] at h1
  have : a + b * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this] at h1
  have := (us.getD (h + 2) 0).isLt
  have := (us.getD (h + 2 + 1) 0).isLt
  rw [show (0#32 : BitVec 32) = 0 from rfl, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unit `h + 3` is the high half of `u64At us (h + 2) = pack a b` (`movl 12(%r15,%reg,4)`). -/
theorem unit_hi {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 3) 0#32)).toNat = b := by
  have h1 := ConLecheX86.Prove.Store.toNat_u64AtU us (h + 2)
  rw [hf, show h + 2 + 1 = h + 3 by omega] at h1
  simp only [pack, BitVec.toNat_ofNat] at h1
  have : a + b * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this] at h1
  have := (us.getD (h + 2) 0).isLt
  have := (us.getD (h + 3) 0).isLt
  rw [show (0#32 : BitVec 32) = 0 from rfl, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unit `h + 3` as a 32-bit value: the high half of `u64At us (h + 2) = pack a b`. -/
theorem unit_hi32 {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD (h + 3) 0#32 = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  have := unit_hi hf ha hb
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))] at this
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- Unit `h + 2` as a 32-bit value: the low half of `u64At us (h + 2) = pack a b`. -/
theorem unit_lo32 {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD (h + 2) 0#32 = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  have := unit_lo hf ha hb
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))] at this
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-- A constant node's footprint: at least 4 units (two 8-byte words). -/
theorem const_units4 (n us : Handle) : 4 ≤ (Node.e (.const n us)).units := by
  have := ConLecheX86.Prove.Store.two_le_words (.e (.const n us))
  show 4 ≤ 2 * (Node.e (.const n us)).words
  omega

/-! ## Frame and room lemmas -/

section Lemmas

variable [XHost]

/-- Nineteen words at `r` are its 152 bytes. -/
theorem cells19_region (r : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : BitVec 64) :
    (r ↦₆₄ a0) ∗ ((r + 8#64) ↦₆₄ a1) ∗ ((r + 16#64) ↦₆₄ a2) ∗ ((r + 24#64) ↦₆₄ a3) ∗ ((r + 32#64) ↦₆₄ a4) ∗
      ((r + 40#64) ↦₆₄ a5) ∗ ((r + 48#64) ↦₆₄ a6) ∗ ((r + 56#64) ↦₆₄ a7) ∗ ((r + 64#64) ↦₆₄ a8) ∗
      ((r + 72#64) ↦₆₄ a9) ∗ ((r + 80#64) ↦₆₄ a10) ∗ ((r + 88#64) ↦₆₄ a11) ∗ ((r + 96#64) ↦₆₄ a12) ∗
      ((r + 104#64) ↦₆₄ a13) ∗ ((r + 112#64) ↦₆₄ a14) ∗ ((r + 120#64) ↦₆₄ a15) ∗ ((r + 128#64) ↦₆₄ a16) ∗
      ((r + 136#64) ↦₆₄ a17) ∗ ((r + 144#64) ↦₆₄ a18) ⊢ memRegion r 152 := by
  have h := ConLecheX86.F2.Prove.F11.G4T.K53Erase.words64_region r [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18] (by simp)
  simp only [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, sepConj_emp, List.length_cons,
    List.length_nil] at h
  have e : ∀ k j : Nat, r + BitVec.ofNat 64 k + 8#64 = r + BitVec.ofNat 64 j → True := fun _ _ _ => trivial
  clear e
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
  exact h

/-- The frame closed: the slots and saved words are bytes again, joined with the area below and the return
cell. -/
theorem fr_close (T : TierI) (x : IArgs T Args) (t : MachineData) (ra : Int64) (r : BitVec 64) (w : FrW)
    (hlo : x.lo.toNat ≤ r.toNat) (hr : r.toNat + 160 ≤ 2 ^ 64) :
    Fr T x t ra r w ⊢ memRegion (r + 152#64) 8 ∗ memRegion x.lo ((r + 152#64).toNat - x.lo.toNat) := by
  unfold Fr
  have e : (r + 152#64).toNat = r.toNat + 152 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hs := memRegion_split x.lo (r.toNat - x.lo.toNat) 152 (by omega)
  have ea : x.lo + BitVec.ofNat 64 (r.toNat - x.lo.toNat) = r := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.lo.isLt; have := r.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [ea, show r.toNat - x.lo.toNat + 152 = (r + 152#64).toNat - x.lo.toNat by omega] at hs
  rw [hs]
  refine SepProp.entails_trans ?_ (sepConj_mono_left (pointsTo64_memRegion (r + 152#64) ra.toBitVec))
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (cells19_region r
    t.regs.rsi.toBitVec t.regs.rcx.toBitVec t.regs.r8.toBitVec t.regs.r9.toBitVec x.rt w.f40 w.f48 w.f56 w.f64
    w.f72 w.f80 w.f88 w.f96 w.f104 w.f112 t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
    t.regs.rbx.toBitVec)))
  xent

/-- `nx` as a number, when the list fits. -/
theorem nx_toNat {a : BitVec 64} {n : Nat} (h : a.toNat + round8 (4 * n) < 2 ^ 64) :
    (nx a n).toNat = a.toNat + round8 (4 * n) := by
  simp only [nx, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show round8 (4 * n) < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt h

/-- A W_IB list with its alignment bytes is its `round8` bytes. -/
theorem lst_region (a : BitVec 64) (vs : List (BitVec 32)) (h : a.toNat + round8 (4 * vs.length) ≤ 2 ^ 64) :
    Lst a vs ⊢ memRegion a (round8 (4 * vs.length)) := by
  unfold Lst
  have hl := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * vs.length)
  have hs := memRegion_split a (4 * vs.length) (round8 (4 * vs.length) - 4 * vs.length) (by omega)
  rw [Nat.add_sub_cancel' hl] at hs
  rw [hs]
  exact sepConj_mono_left (IbTargetMajorOf.ibl_region a vs (by omega))

/-- Two adjacent byte runs `[a, b)` and `[b, c)` are `[a, c)`. -/
theorem region_join (a b c : BitVec 64) (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  rw [IbTargetMajorOf.region_cut a b (b.toNat - a.toNat) (c.toNat - b.toNat) (c.toNat - a.toNat) ?_ (by omega)
    (by omega)]
  · exact SepProp.entails_refl _
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- A byte run `[a, b)` and a W_IB list at `b` are the bytes `[a, nx b |vs|)`. -/
theorem lst_join (a b : BitVec 64) (vs : List (BitVec 32)) (hab : a.toNat ≤ b.toNat)
    (h : b.toNat + round8 (4 * vs.length) < 2 ^ 64) :
    memRegion a (b.toNat - a.toNat) ∗ Lst b vs ⊢ memRegion a ((nx b vs.length).toNat - a.toNat) := by
  have e := nx_toNat (a := b) (n := vs.length) h
  refine SepProp.entails_trans (sepConj_mono_right (lst_region b vs (by omega))) ?_
  have := region_join a b (nx b vs.length) hab (by omega)
  rw [e, show b.toNat + round8 (4 * vs.length) - b.toNat = round8 (4 * vs.length) by omega] at this
  rw [e]; exact this

end Lemmas

section NoccTmp

end NoccTmp

section Regions

variable (T : TierI) [XHost]

end Regions

end ConLecheX86.F2.Prove.F11.G4T.K53
