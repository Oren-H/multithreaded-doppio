-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.WalkArena
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

open ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model's runs -/

section ModelRuns

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem am_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [IndCtx σ] in
theorem am_bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [h]; rfl

def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_apply (h : Handle) (s : σ) :
    (Ind.tagOf h : AM σ ETag) s = match (IndCtx.store s).viewE? h with
      | some v => .ok (tagV v, s)
      | none => (failDanglingE : AM σ ETag) s := by
  unfold Ind.tagOf
  show (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => pure .bvar
    | some (.fvar _ _) => pure .fvar
    | some (.sort _) => pure .sort
    | some (.const _ _) => pure .const
    | some (.app _ _) => pure .app
    | some (.lam _ _) => pure .lam
    | some (.forallE _ _) => pure .forallE
    | some (.letE _ _ _) => pure .letE
    | some (.natLit _) | some (.strLit _) => pure .lit
    | some (.proj _ _ _) => pure .proj
    | none => failDanglingE : AM σ ETag) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem tagOf_ok {h : Handle} {s s' : σ} {t : ETag} (hr : (Ind.tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagV v := by
  rw [tagOf_apply] at hr
  revert hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hr; exact nomatch hr
  | some v => intro hr; cases hr; exact ⟨rfl, v, rfl, rfl⟩

theorem viewBind_apply (h : Handle) (s : σ) :
    (viewBind h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with
        | some (.lam t b) | some (.forallE t b) => some (t, b) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => pure (some (t, b)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem viewSort_apply (h : Handle) (s : σ) :
    (viewSort h : AM σ (Option Handle)) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.sort u) => some u | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with | some (.sort u) => pure (some u) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

/-- **`piResult` only reads**, and its answer is an expression node of the store. -/
theorem piResult_run : ∀ (fuel : Nat) {s s' : σ} {h v : Handle},
    (piResult fuel h : AM σ Handle) s = .ok (v, s') → s' = s ∧ ((IndCtx.store s).viewE? v).isSome
  | 0, s, s', h, v, hr => by
    simp only [piResult] at hr
    exact nomatch hr
  | fuel + 1, s, s', h, v, hr => by
    simp only [piResult] at hr
    obtain ⟨t, s1, h1, h2⟩ := am_bind_ok hr
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_ok h1
    by_cases ht : tagV w = .forallE
    · obtain ⟨ty, b, rfl⟩ : ∃ ty b, w = .forallE ty b := by
        cases w <;> simp [tagV] at ht; exact ⟨_, _, rfl⟩
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := am_bind_ok h2
      rw [viewBind_apply, hw] at h3; cases h3
      exact piResult_run fuel h4
    · rw [ite_eq_right (by simpa using ht)] at h2
      obtain ⟨rfl, rfl⟩ := am_pure_ok h2
      exact ⟨rfl, by rw [hw]; rfl⟩

end ModelRuns

section TierModel

variable (T : TierI)

theorem tagOf_T {σ1 : RState} {h : Handle} {v : NodeE} (hv : σ1.store.viewE? h = some v) :
    (@Ind.tagOf RState T.I h) σ1 = .ok (tagV v, σ1) := by
  rw [@tagOf_apply RState T.I, T.store_eq, hv]

theorem viewSort_T {σ1 : RState} {h : Handle} {u : Handle} (hv : σ1.store.viewE? h = some (.sort u)) :
    (@viewSort RState T.I h) σ1 = .ok (some u, σ1) := by
  rw [@viewSort_apply RState T.I, T.store_eq, hv]

/-- `formerDefHeaded` on a former whose type's Π-residual `pr` is a sort node: `false`. -/
theorem fdh_sort {cv : CValH} {σ0 σ1 : RState} {pr u : Handle}
    (hp : @piResult RState T.I coreWalkFuel cv.type σ0 = .ok (pr, σ1))
    (hv : σ1.store.viewE? pr = some (.sort u)) :
    @formerDefHeaded RState T.I cv σ0 = .ok (false, σ1) := by
  unfold formerDefHeaded formerResSortSh
  simp only [bind_assoc]
  rw [am_bind_run hp, am_bind_run (tagOf_T T hv)]
  rw [ite_eq_left (by rfl)]
  simp only [bind_assoc]
  rw [am_bind_run (viewSort_T T hv)]
  rfl

/-- `formerDefHeaded` on a former whose type's Π-residual `pr` is a node of another kind: `true`. -/
theorem fdh_other {cv : CValH} {σ0 σ1 : RState} {pr : Handle} {w : NodeE}
    (hp : @piResult RState T.I coreWalkFuel cv.type σ0 = .ok (pr, σ1))
    (hv : σ1.store.viewE? pr = some w) (hw : tagV w ≠ .sort) :
    @formerDefHeaded RState T.I cv σ0 = .ok (true, σ1) := by
  unfold formerDefHeaded formerResSortSh
  simp only [bind_assoc]
  rw [am_bind_run hp, am_bind_run (tagOf_T T hv)]
  rw [ite_eq_right (by simpa using hw)]
  rfl

/-- The seven pins at a state whose store the H area means (`PinsLaw`). -/
theorem decl_run (hpins : PinsLaw T) {fe : EnvV} {σ1 : RState} {hs : List (BitVec 32)}
    (hok : T.V.hOK fe σ1.store hs) (hwf : σ1.store.WF2) :
    @declinedAtDefinitionF2 RState T.I σ1 =
      .ok ([(hs.getD 100 0#32).toNat, (hs.getD 19 0#32).toNat, (hs.getD 20 0#32).toNat,
        (hs.getD 42 0#32).toNat, (hs.getD 95 0#32).toNat, (hs.getD 97 0#32).toNat, (hs.getD 99 0#32).toNat], σ1) := by
  have hp := hpins fe σ1.store hs hok
  have e1 := (hp (ConLeche.stringOfByteArrayName, 100) (by simp [declPins])).2 σ1 (Store.Ext.refl _) hwf
  have e2 := (hp (ConLeche.listNilName, 19) (by simp [declPins])).2 σ1 (Store.Ext.refl _) hwf
  have e3 := (hp (ConLeche.listConsName, 20) (by simp [declPins])).2 σ1 (Store.Ext.refl _) hwf
  have e4 := (hp (ConLeche.boolName, 42) (by simp [declPins])).2 σ1 (Store.Ext.refl _) hwf
  have e5 := (hp (ConLeche.byteArrayMkName, 95) (by simp [declPins])).2 σ1 (Store.Ext.refl _) hwf
  have e6 := (hp (ConLeche.arrayMkName, 97) (by simp [declPins])).2 σ1 (Store.Ext.refl _) hwf
  have e7 := (hp (ConLeche.uint8OfNatName, 99) (by simp [declPins])).2 σ1 (Store.Ext.refl _) hwf
  unfold declinedAtDefinitionF2 pinStringOfByteArrayF2 pinListNilF2 pinListConsF2 pinBoolF2 pinByteArrayMkF2
    pinArrayMkF2 pinUInt8OfNatF2
  rw [am_bind_run e1, am_bind_run e2, am_bind_run e3, am_bind_run e4, am_bind_run e5, am_bind_run e6, am_bind_run e7]
  rfl

/-- **A member whose former shows its telescope** (the Π-residual a sort): kept as it is. -/
theorem rm_sort {mode : ConLeche.CheckMode} {fe : EnvV} {ms : MemberShape} {nP : Nat} {σ0 σ1 : RState}
    {pr u : Handle}
    (hp : @piResult RState T.I coreWalkFuel ms.cvT.type σ0 = .ok (pr, σ1))
    (hv : σ1.store.viewE? pr = some (.sort u)) :
    @reduceMemberF2 RState T.I mode fe ms nP σ0 = .ok (ms, σ1) := by
  unfold reduceMemberF2
  rw [am_bind_run (fdh_sort T hp hv)]
  rfl

/-- **A member stored at a definition**: the constant check, the telescope reduced, its sort, the closed former,
compared with the declared one. -/
theorem rm_headed {mode : ConLeche.CheckMode} {fe : EnvV} {ms : MemberShape} {nP : Nat}
    {σ0 σ1 σ2 σ3 σ4 σ5 σ6 : RState} {pr : Handle} {w : NodeE} {ds : List Handle} {bs : List Handle}
    {s srt ty : Handle}
    (hp : @piResult RState T.I coreWalkFuel ms.cvT.type σ0 = .ok (pr, σ1))
    (hv : σ1.store.viewE? pr = some w) (hw : tagV w ≠ .sort)
    (hd : @declinedAtDefinitionF2 RState T.I σ1 = .ok (ds, σ1)) (hnc : ds.contains ms.cvT.name = false)
    (hc : T.I.checkConstantVal fe ms.cvT false false false σ1 = .ok ((), σ2))
    (ht : @whnfTelescopeF2 RState T.I mode fe 0 (nP + ms.nIdx) ms.cvT.type [] σ2 = .ok ((bs, s), σ3))
    (hs : @internSortEF2 RState T.I s σ3 = .ok (srt, σ4))
    (hct : @closeTelescopeF2 RState T.I bs 0 srt σ4 = .ok (ty, σ5))
    (hq : (T.K fe fuelTop false).defeq 0 ms.cvT.type ty σ5 = .ok (true, σ6)) :
    @reduceMemberF2 RState T.I mode fe ms nP σ0 = .ok ({ ms with cvT := { ms.cvT with type := ty } }, σ6) := by
  have hc' : (@Ind.checkConstantVal RState T.I mode fe ms.cvT false false false) σ1 = .ok ((), σ2) := hc
  have hq' : @isDefEqCore RState T.I mode fe checkFuel 0 ms.cvT.type ty σ5 = .ok (true, σ6) := by
    unfold isDefEqCore; rw [T.defeq_eq]; exact hq
  unfold reduceMemberF2
  rw [am_bind_run (fdh_other T hp hv hw)]
  rw [ite_eq_left (by rfl)]
  rw [am_bind_run hd]
  rw [hnc]
  rw [ite_eq_right (by decide)]
  rw [am_bind_run hc']
  unfold reducedFormerF2
  simp only [bind_assoc]
  rw [am_bind_run ht]
  try dsimp only
  rw [am_bind_run hs, am_bind_run hct]
  try dsimp only
  rw [am_bind_run (x := Pure.pure _) rfl]
  try dsimp only
  rw [am_bind_run hq']
  rfl

theorem rms_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : MemberShape)
    (rest : List MemberShape) :
    @reduceMembersF2 RState I mode fe nP (ms :: rest) = (do
      let ms' ← @reduceMemberF2 RState I mode fe ms nP
      let rest' ← @reduceMembersF2 RState I mode fe nP rest
      pure (ms' :: rest')) := rfl

/-- What the loop has done after `i` members (answers `vs`): every continuation of the model from `σi` on the rest
is a run of the whole model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : List MemberShape)
    (σ0 : RState) (i : Nat) (σi : RState) (vs : List MemberShape) : Prop :=
  vs.length = i ∧ ∀ v σ', @reduceMembersF2 RState I mode fe nP (ms.drop i) σi = .ok (v, σ') →
    @reduceMembersF2 RState I mode fe nP ms σ0 = .ok (vs ++ v, σ')

theorem ConLecheX86.F2.Prove.F11.InstPis.Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : List MemberShape)
    (σ0 : RState) : Done I mode fe nP ms σ0 0 σ0 [] :=
  ⟨rfl, fun v σ' h => by simpa using h⟩

theorem ConLecheX86.F2.Prove.F11.InstPis.Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat}
    {ms : List MemberShape} {σ0 σi σj : RState} {i : Nat} {vs : List MemberShape} {m' : MemberShape}
    (hi : i < ms.length) (hd : Done I mode fe nP ms σ0 i σi vs)
    (hc : @reduceMemberF2 RState I mode fe ms[i] nP σi = .ok (m', σj)) :
    Done I mode fe nP ms σ0 (i + 1) σj (vs ++ [m']) := by
  refine ⟨by rw [List.length_append, hd.1]; rfl, ?_⟩
  intro v σ' h
  have e : ms.drop i = ms[i] :: ms.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h2 : @reduceMembersF2 RState I mode fe nP (ms.drop i) σi = .ok (m' :: v, σ') := by
    rw [e, rms_cons, am_bind_run hc, am_bind_run h]
    rfl
  rw [hd.2 _ _ h2, List.append_assoc]
  rfl

theorem ConLecheX86.F2.Prove.F11.InstPis.Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat}
    {ms : List MemberShape} {σ0 σn : RState} {vs : List MemberShape}
    (hd : Done I mode fe nP ms σ0 ms.length σn vs) :
    @reduceMembersF2 RState I mode fe nP ms σ0 = .ok (vs, σn) := by
  have := hd.2 [] σn (by rw [List.drop_length]; rfl)
  simpa using this

end TierModel

/-! ## Memory helpers -/

section MemHelpers

theorem unpack64_inj {v w : BitVec 64} (h : unpack64 v = unpack64 w) : v = w := by
  simp only [unpack64, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  apply BitVec.eq_of_toNat_eq
  have e0 := congrArg BitVec.toNat h0
  have e1 := congrArg BitVec.toNat h1
  have e2 := congrArg BitVec.toNat h2
  have e3 := congrArg BitVec.toNat h3
  have e4 := congrArg BitVec.toNat h4
  have e5 := congrArg BitVec.toNat h5
  have e6 := congrArg BitVec.toNat h6
  have e7 := congrArg BitVec.toNat h7
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at e0 e1 e2 e3 e4 e5 e6 e7
  have := v.isLt; have := w.isLt
  lia

theorem unpackL_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length → unpackL xs = unpackL ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    simp only [unpackL, List.flatMap_cons] at h
    have h8 := List.append_inj h (by simp)
    have h2 : unpackL xs = unpackL ys := h8.2
    rw [unpack64_inj h8.1, unpackL_inj (by simpa using hl) h2]

theorem sat_words_agree {a : BitVec 64} {xs ys : List (BitVec 64)} {F : SepProp} {m : Mem 64}
    (hl : xs.length = ys.length) (hsz : 8 * xs.length ≤ 2 ^ 64)
    (h : m ⊨ (a ↦₆₄ᵣ* xs) ∗ ((a ↦₆₄ᵣ* ys) ∗ F)) : xs = ys := by
  rw [pointsToWords64RO_eq_pointsToBytesRO, pointsToWords64RO_eq_pointsToBytesRO] at h
  have L1 := loadBytes_of_sat_ro (by rw [unpackL_length]; exact hsz) h
  rw [sepConj_left_comm] at h
  have L2 := loadBytes_of_sat_ro (by rw [unpackL_length]; lia) h
  rw [unpackL_length] at L1 L2
  rw [hl, L2] at L1
  have e := Option.some.inj L1
  have e2 : unpackL ys = unpackL xs := by
    have := congrArg (List.map UInt8.toBitVec) e
    have hid : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := by funext b; rfl
    simpa [List.map_map, hid] using this
  exact unpackL_inj hl e2.symm

theorem ro_agree {R : RO} {a : BitVec 64} {ws e : List (BitVec 64)} {o : Nat} {m : Mem 64} {F : SepProp}
    (hm : m ⊨ ROCells R ∗ F) (hw : InRO R a ws) (he : InRO R (a + BitVec.ofNat 64 (8 * o)) e)
    (hl : o + e.length ≤ ws.length) (hsz : 8 * e.length ≤ 2 ^ 64) : e = (ws.drop o).take e.length := by
  have h1 := Satisfies.mono (sepConj_mono_left (SepProp.entails_trans (ro_take hw)
    (sepConj_mono_left (ro_take he)))) hm
  rw [chunk_run a ws o e.length hl] at h1
  have h2 : m ⊨ ((a + BitVec.ofNat 64 (8 * o)) ↦₆₄ᵣ* e) ∗
      (((a + BitVec.ofNat 64 (8 * o)) ↦₆₄ᵣ* (ws.drop o).take e.length) ∗
        ((((a ↦₆₄ᵣ* ws.take o) ∗ ((a + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * e.length)) ↦₆₄ᵣ*
          (ws.drop o).drop e.length)) ∗ ROCells R) ∗ F)) := by
    refine Satisfies.mono ?_ h1
    xent
  exact sat_words_agree (by simp; lia) hsz h2

/-- The stack area at the frame of seven words below `r` (four pushes, three locals). -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗
      memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h]
  have e56 : r - BitVec.ofNat 64 56 = r - 56#64 := rfl
  have hs : ∀ (b : BitVec 64) (n : Nat), n + 8 ≤ 2 ^ 64 →
      memRegion b (8 + n) = memRegion b 8 ∗ memRegion (b + 8#64) n := fun b n hn => by
    rw [memRegion_split b 8 n (by lia)]
  rw [e56, show (56 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + 8))))) from rfl, hs _ _ (by lia), hs _ _ (by lia),
    hs _ _ (by lia), hs _ _ (by lia), hs _ _ (by lia), hs _ _ (by lia)]
  have e1 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 32#64 + 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

end MemHelpers

/-! ## Small tools -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`: every part before `R` dropped into `anyHeap`. -/

theorem wpS_ent' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem getD_take_drop (l : List (BitVec 64)) (n j L : Nat) (h : j < L) :
    ((l.drop n).take L).getD j 0#64 = l.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true, List.getElem?_drop]

/-- A pure fact at the head of the memory assertion. -/
theorem wpS_pure_l [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hh1, hh2⟩ := hm
  rw [pure_sepConj] at hh1
  exact h hh1.1 m ⟨hh, hh1.2, hh2⟩

/-- The access fact of a record of the chunks. -/
theorem roAcc_rd [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by lia)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

theorem addr8_succ (b : BitVec 64) (j : Nat) :
    b + BitVec.ofNat 64 (8 * j) + 8#64 = b + BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 8 = _
  rw [BitVec.ofNat_add_ofNat]; congr 1

/-- The next word of a read-only list's rest. -/
theorem ro_next (b : BitVec 64) (l : List (BitVec 64)) (j : Nat) (hj : j < l.length) :
    ((b + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ* l.drop j) =
      ((b + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ l.getD j 0#64) ∗
        ((b + BitVec.ofNat 64 (8 * (j + 1))) ↦₆₄ᵣ* l.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, pointsToWords64RO_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, addr8_succ]

/-- A read-only list's prefix grown by its next word. -/
theorem ro_take_succ (b : BitVec 64) (l : List (BitVec 64)) (j : Nat) (hj : j < l.length) :
    (b ↦₆₄ᵣ* l.take j) ∗ ((b + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ l.getD j 0#64) = (b ↦₆₄ᵣ* l.take (j + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, WordList.wordsRO_append,
    List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), pointsToWords64RO_cons, pointsToWords64RO_nil,
    sepConj_emp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- A list's prefix grown by its next word. -/
theorem w_take_succ (b : BitVec 64) (l : List (BitVec 64)) (j : Nat) (hj : j < l.length) :
    (b ↦₆₄* l.take j) ∗ ((b + BitVec.ofNat 64 (8 * j)) ↦₆₄ l.getD j 0#64) = (b ↦₆₄* l.take (j + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, WordList.words_append,
    List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), pointsToWords64_cons, pointsToWords64_nil,
    sepConj_emp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- The next 8 bytes of an owned region. -/
theorem region_next (b : BitVec 64) (j n : Nat) (h : 8 * j + 8 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (8 * j)) (n - 8 * j) =
      memRegion (b + BitVec.ofNat 64 (8 * j)) 8 ∗ memRegion (b + BitVec.ofNat 64 (8 * (j + 1))) (n - 8 * (j + 1)) := by
  rw [show n - 8 * j = 8 + (n - 8 * (j + 1)) by lia, memRegion_split _ 8 _ (by lia)]
  rw [show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl, addr8_succ]

/-- A read-only list as its prefix, its next word and the rest. -/
theorem ro_whole (b : BitVec 64) (l : List (BitVec 64)) (j : Nat) (hj : j < l.length) :
    ((b ↦₆₄ᵣ* l.take j) ∗ ((b + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ l.getD j 0#64) ∗
      ((b + BitVec.ofNat 64 (8 * (j + 1))) ↦₆₄ᵣ* l.drop (j + 1))) = (b ↦₆₄ᵣ* l) := by
  rw [← sepConj_assoc, ro_take_succ _ _ _ hj, wordsRO_split b l (j + 1), List.length_take,
    Nat.min_eq_left (by lia)]

/-- Two parts of the memory assertion of a `wpS` goal made one (`hXY`); `hP` (by `xent`) finds them. -/
theorem wpS_merge [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P X Y Z F : SepProp} (hP : P ⊢ (X ∗ Y) ∗ F) (hXY : X ∗ Y = Z)
    (h : wpS p Q E s (SepProp.Satisfies (Z ∗ F))) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_ent' (by rw [← hXY]; exact hP) h

/-- Two parts of a memory fact weakened to one. -/
theorem sat_ent {m : Mem 64} {P X Y Z F : SepProp} (hm : m ⊨ P) (hP : P ⊢ (X ∗ Y) ∗ F) (hXY : X ∗ Y ⊢ Z) :
    m ⊨ Z ∗ F :=
  Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_left hXY)) hm

@[xside] theorem MemWr.of_region64_eq [XHost] {P F : SepProp} {a ea : BitVec 64} {v : BitVec 64}
    (h : P ⊢ memRegion a 8 ∗ F) (ha : ea.toNat = a.toNat) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies ((a ↦₆₄ v) ∗ F)) := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemWr.of_region64 h

/-! ## The machine side -/

section Machine

variable [XHost] (T : TierI)

/-- The new SHAPE's words: the old header with `SH_MEMBERS` (word 6) the new MS array. -/
def hdrN (hdr : List (BitVec 64)) (rt : BitVec 64) : List (BitVec 64) := hdr.set 6 (rt + 72#64)

/-- The members' fields in the MS array's words (what the loop reads of the copy). -/
def MsW (p : BlockShape) (b : Blk) (mw : List (BitVec 64)) : Prop :=
  ∀ i (hi : i < p.members.length),
    (lo32 mw (5 * i)).toNat = p.members[i].cvT.name ∧ (hi32 mw (5 * i)).toNat = p.members[i].cvT.type ∧
    (hi32 mw (5 * i + 1)).toNat = p.members[i].nIdx ∧ b.LpsL (mw.getD (5 * i + 3) 0#64) p.members[i].cvT.lps

structure GC where
  j : Nat
  x : KImg T.V
  φ : Nat

structure GM where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  vs : List MemberShape
  dn : List (BitVec 64)

inductive Cut (T : TierI) | entry | sh (g : GC T) | cp (g : GC T) | mem (g : GM T)

/-- What holds at both loops' heads. -/
def Base (nd : Nat) (a : IArgs T RMA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (rmIC T nd).args a s0 ∧ (rmIC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ MsW a.a.p a.a.b a.a.mw

/-- The header copy loop's head after `g.j` words. -/
def ShRegs (nd : Nat) (a : IArgs T RMA) (t s : MachineData) (g : GC T) : Prop :=
  Base T nd a t s ∧ s.regs.rax.toBitVec = a.rt ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * g.j) ∧ g.j < 9 ∧
    KRep T.V a.fe g.x a.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img g.x.img ∧
    a.rt.toNat + 72 ≤ a.rl.toNat ∧ IbRoomOK a.rb (a.rt + 72#64) a.rl

/-- The MS copy loop's head after `g.j` words. -/
def CpRegs (nd : Nat) (a : IArgs T RMA) (t s : MachineData) (g : GC T) : Prop :=
  Base T nd a t s ∧ s.regs.rbp.toBitVec = a.rt + 72#64 ∧ s.regs.rsi.toBitVec = a.a.hdr.getD 6 0#64 ∧
    s.regs.rdi.toBitVec.toNat = 40 * a.a.p.k ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * g.j) ∧
    g.j ≤ 5 * a.a.p.k ∧
    KRep T.V a.fe g.x a.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img g.x.img ∧
    a.rt.toNat + 72 + 40 * a.a.p.k ≤ a.rl.toNat ∧
    IbRoomOK a.rb (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)) a.rl

/-- The member loop's head after `g.i` members. -/
def MemRegs (nd : Nat) (a : IArgs T RMA) (t s : MachineData) (g : GM T) : Prop :=
  Base T nd a t s ∧ s.regs.rbp.toBitVec = a.rt + 72#64 + BitVec.ofNat 64 (40 * g.i) ∧
    s.regs.r13.toBitVec.toNat = a.a.p.k - g.i ∧ s.regs.r12.toBitVec.toNat = a.a.p.nP ∧ g.i ≤ a.a.p.k ∧
    Done T.I a.a.mode a.fe a.a.p.nP a.a.p.members a.σ g.i g.σ g.vs ∧ (∀ ms ∈ g.vs, LiveE g.σ.store ms.cvT.type) ∧
    g.dn.length = 5 * g.i ∧ (∀ j, j < 5 * g.i → j % 5 ≠ 0 → g.dn.getD j 0#64 = a.a.mw.getD j 0#64) ∧
    (∀ m, m < g.i → lo32 g.dn (5 * m) = lo32 a.a.mw (5 * m) ∧
      (hi32 g.dn (5 * m)).toNat = (g.vs.getD m default).cvT.type) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat + 72 + 40 * a.a.p.k ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The frame of seven words, at the loops' `rsp` `r`. -/
def Frame (ra : Int64) (t : MachineData) (r : BitVec 64) (rt : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 16#64) 8 ∗
    memRegion (r + 8#64) 8 ∗ (r ↦₆₄ rt)

def cuts (nd : Nat) (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_reduce_members" | .sh _ => "ib_reduce_members__cpsh" | .cp _ => "ib_reduce_members__cpms"
    | .mem _ => "ib_reduce_members__mem"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rmIC T nd).args a s ∧ (rmIC T nd).acc a s
    | .sh g => fun s => ShRegs T nd a t s g
    | .cp g => fun s => CpRegs T nd a t s g
    | .mem g => fun s => MemRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          (ROCells a.a.R ∗ a.a.b.cells) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
    | .sh g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec a.rt ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (a.rt + 72#64) a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗
        ((a.a.pa ↦₆₄ᵣ* a.a.hdr.take g.j) ∗ ((a.a.pa + BitVec.ofNat 64 (8 * g.j)) ↦₆₄ᵣ* a.a.hdr.drop g.j)) ∗
        (a.a.hdr.getD 6 0#64 ↦₆₄ᵣ* a.a.mw) ∗
        (a.rt ↦₆₄* a.a.hdr.take g.j) ∗ memRegion (a.rt + BitVec.ofNat 64 (8 * g.j)) (72 - 8 * g.j) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .cp g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec a.rt ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
        IbRoom a.S a.rb (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)) a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ (a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗
        ((a.a.hdr.getD 6 0#64 ↦₆₄ᵣ* a.a.mw.take g.j) ∗
          ((a.a.hdr.getD 6 0#64 + BitVec.ofNat 64 (8 * g.j)) ↦₆₄ᵣ* a.a.mw.drop g.j)) ∗
        (a.rt ↦₆₄* hdrN a.a.hdr a.rt) ∗ ((a.rt + 72#64) ↦₆₄* a.a.mw.take g.j) ∗
        memRegion (a.rt + 72#64 + BitVec.ofNat 64 (8 * g.j)) (40 * a.a.p.k - 8 * g.j) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .mem g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec a.rt ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗
        (a.rt ↦₆₄* hdrN a.a.hdr a.rt) ∗ ((a.rt + 72#64) ↦₆₄* g.dn) ∗
        (s.regs.rbp.toBitVec ↦₆₄* a.a.mw.drop (5 * g.i)) ∗
        memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
          (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .sh g => fun _ => 2 ^ 41 + (9 - g.j)
    | .cp g => fun _ => 2 ^ 40 + (5 * a.a.p.k - g.j)
    | .mem g => fun _ => a.a.p.k - g.i

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
