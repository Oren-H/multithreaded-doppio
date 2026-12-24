-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.IsModel
public import ConLeche.Kernel.CheckDecl
public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Prepare
import ConLeche.Model.IndTier
import ConLeche.Model.IsModelBridge
public import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Driver.Copies
import ConLeche.Verify.Frontend.Prepare

/-!
# From con-leche's plain checking function to a model of the file

con-leche's own main theorem (`ConLeche/MainTheorem.lean`) speaks of its fast checking function (`checkDecls`). The
checker's theorem speaks of the plain one (`checkDeclsPure`, the specification). This module carries the conclusion of
con-leche's main theorem over to the plain function:

* `recordsStored_of_checkDeclsPure`: what the plain function accepts, it stores: every constant of every record is in
  the environment it returns, as the record says (con-leche's `RecordsStored`);
* `model_of_checkDeclsPure`: the records it accepts have a model in every set theory;
* `no_false_of_checkDeclsPure`: no constant of these records has the type `False` or `Empty`;
* `file_of_checkDeclsPure`: the two together for the file `b` that the parser reads, at every prelude and every pin
  list: the form in which the theorem about the binary ends;
* `no_allProps_of_isModel`: no constant of a set that has a model has the type `∀ p : Prop, p`.

Every definition named in the statements is con-leche's, but `allProps`. Three facts about them that a reader may ask
for:

* `constantsOf` (`ConLeche/IsModel.lean`) leaves out one record: an axiom of the name `sorryAx`. con-leche's checking
  function lets such a record pass whatever well-formed type it has, stores nothing for it, and refuses every later
  record that uses the name (`checkDeclKind`, `ConLeche/Kernel/CheckDecl.lean`). So the statements say nothing about
  the type of that one record.
* A record of the quotient package (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `Quot.sound`) is read as con-leche's
  own constant of that name (`quotAt`); the checking function compares the record's type with it.
* The absence of a constant of the type `False` stands under the set theory `V`, as the model does: it is proved from a
  model, and a model needs a set theory to live in.
-/

public section

namespace Doppio.Model

open ConLeche ConLeche.SetTheory

universe w

/-- **The plain checking function stores the records it accepts.** -/
theorem recordsStored_of_checkDeclsPure {pins : List NatOpPinSet} {ds : List Declaration} {env : Env}
    (h : checkDeclsPure .verified (pureOps .verified) pins ds = .ok env) :
    RecordsStored (· ∈ constantsOf ds) env := by
  have run : PureRun pins ds Env.empty env := PureRun.of_foldlM ds h
  have hnd : NodupNames env := (run.chain (Cached.PushChain.refl Env.empty)).2.2.1 List.nodup_nil
  intro c hc
  obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
  obtain ⟨ci, hci, hst⟩ := records_stored (run.blockRead d hd) c hc
  have hmem : ci ∈ env.consts := by
    rw [run.env]
    exact (Driver.mem_streamEnv_consts ds _).2 (.inl ⟨d, hd, hci⟩)
  have hn : c.name = ci.name := (congrArg ConstantVal.name hst.1).symm
  exact ⟨ci, hn ▸ Driver.find?_of_nodup hnd hmem, hst, fun _ _ _ _ _ _ => run.reads d hd ci hci⟩

/-- **The records the plain checking function accepts have a model in every set theory.** -/
theorem model_of_checkDeclsPure (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : List Declaration}
    {env : Env} (h : checkDeclsPure .verified (pureOps .verified) pins ds = .ok env) :
    ∃ model, IsModel V model (· ∈ constantsOf ds) := by
  obtain ⟨⟨m, -⟩, -, -⟩ := Model.checkDeclsPure_inv (V := V) Model.indTier h
  exact isModel_of_envModelS' m (recordsStored_of_checkDeclsPure h)

/-- **No constant of the records the plain checking function accepts has the type `False` or `Empty`.** -/
theorem no_false_of_checkDeclsPure (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : List Declaration}
    {env : Env} (h : checkDeclsPure .verified (pureOps .verified) pins ds = .ok env) {c : ConstantInfo}
    (hc : c ∈ constantsOf ds) : c.type ≠ .const falseName [] ∧ c.type ≠ .const emptyName [] := by
  obtain ⟨ci, hf, ⟨hst, -⟩, -⟩ := recordsStored_of_checkDeclsPure h c hc
  have hm := Env.find?_mem hf
  have ht : ci.toConstantVal.type = c.type := congrArg ConstantVal.type hst
  exact ⟨fun hF => Model.no_proof_of_False_pure V h ci hm (ht.trans hF),
    fun hE => Model.no_proof_of_Empty_pure V h ci hm (ht.trans hE)⟩

/-- **From the acceptance to the file**: if con-leche's parser reads the bytes `b` as `r`, and its plain checking
function accepts `r`'s declarations prepared with some prelude, at some pin list, then in every set theory `r`'s own
declarations have a model, and none of them declares a constant of the type `False` or `Empty`. -/
theorem file_of_checkDeclsPure {pins : List NatOpPinSet} {pre : Frontend.PreludeIx} {b : ByteArray}
    {r : Frontend.ParseResultD} {env : Env} (hr : Frontend.parseChunks [b] = .ok r)
    (h : checkDeclsPure .verified (pureOps .verified) pins (Frontend.preparePrelude pre r.decls).toList = .ok env) :
    ∃ r : Frontend.ParseResultD, Frontend.parseChunks [b] = .ok r ∧
      ∀ (V : Type w) [SetTheory V],
        (∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)) ∧
        ∀ c ∈ constantsOf r.decls.toList, c.type ≠ .const falseName [] ∧ c.type ≠ .const emptyName [] := by
  have hsub : ∀ c, c ∈ constantsOf r.decls.toList → c ∈ constantsOf (Frontend.preparePrelude pre r.decls).toList := by
    intro c hc
    obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
    exact mem_constantsOf.2 ⟨d, Array.mem_toList_iff.2
      (Frontend.mem_preparePrelude (Array.mem_toList_iff.1 hd)), hc⟩
  refine ⟨r, hr, fun V _ => ⟨?_, fun c hc => no_false_of_checkDeclsPure V h (hsub c hc)⟩⟩
  obtain ⟨model, hm⟩ := model_of_checkDeclsPure V h
  exact ⟨model, hm.anti hsub⟩

/-- `∀ p : Prop, p`. -/
@[expose] def allProps : Expr := .forallE (.sort .zero) (.bvar 0)

/-- **No constant of a set that has a model has the type `∀ p : Prop, p`**: the empty set is a proposition, and
such a constant applied to it would be one of its members. -/
theorem no_allProps_of_isModel {V : Type w} [SetTheory V] {model : Name → List Nat → V} {C : ConstantInfo → Prop}
    (hm : IsModel V model C) {c : ConstantInfo} (hc : C c) : c.type ≠ allProps := by
  intro ht
  have h := (hm c hc (c.toConstantVal.levelParams.map fun _ => 0) (by simp)).1
  rw [show c.toConstantVal.type = allProps from ht] at h
  exact not_mem_empty _ (SetModel.app_mem_piV h (empty_mem_univ 0))

end Doppio.Model
