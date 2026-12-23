import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Tbl

/-- The members from position `i` on that may have projections: the model's rest at member `i`. -/
def restMs (p : BlockShape) (i : Nat) : List MemberShape := projMembersFrom p i (p.members.drop i)

theorem restMs_zero (p : BlockShape) : restMs p 0 = p.projMembers := by
  simp only [restMs, List.drop_zero, BlockShape.projMembers]

theorem restMs_end (p : BlockShape) (i : Nat) (h : p.members.length ≤ i) : restMs p i = [] := by
  unfold restMs
  rw [List.drop_eq_nil_of_le h]
  rfl

theorem restMs_step (p : BlockShape) (i : Nat) (h : i < p.members.length) :
    restMs p i = if p.projAllowed i then p.members[i] :: restMs p (i + 1) else restMs p (i + 1) := by
  unfold restMs
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem restMs_skip (p : BlockShape) (i : Nat) (h : i < p.members.length) (hp : p.projAllowed i = false) :
    restMs p i = restMs p (i + 1) := by
  rw [restMs_step p i h, hp]; rfl

theorem restMs_take (p : BlockShape) (i : Nat) (h : i < p.members.length) (hp : p.projAllowed i = true) :
    restMs p i = p.members[i] :: restMs p (i + 1) := by
  rw [restMs_step p i h, hp]; rfl

section Model

variable {σ : Type} [IndCtx σ]

theorem bt_cons_none (p : BlockShape) (ms : MemberShape) (rest : List MemberShape) (h : ms.structCtor? = none) :
    blockTablesF2 p (ms :: rest) = (blockTablesF2 p rest : AM σ _) := by
  simp only [blockTablesF2.eq_2, h]

theorem bt_cons_some (p : BlockShape) (ms : MemberShape) (rest : List MemberShape) (c : CValH × Nat)
    (h : ms.structCtor? = some c) :
    blockTablesF2 p (ms :: rest) = (do
      match ← structProjBodiesF2 ms.declared.name p.nP c.2 c.1.type with
      | some bodies =>
        let t : ProjTableH := ⟨ms.declared.name, p.lps, p.nP, c.1.name, c.2, bodies⟩
        pure ((← blockTablesF2 p rest).map (t :: ·))
      | none => pure none : AM σ _) := by
  simp only [blockTablesF2.eq_2, h]; rfl

end Model

/-- The table of member `ms` (constructor `c`, bodies `bs`), as the model makes it. -/
def tabOf (p : BlockShape) (ms : MemberShape) (c : CValH × Nat) (bs : Array Handle) : ProjTableH :=
  ⟨ms.declared.name, p.lps, p.nP, c.1.name, c.2, bs⟩

/-- **What the walk has done before member `i`**: every run of the rest from `σi` is a run of the whole model
from `σ0`, its answer behind the tables `pre`. -/
def Done (I : IndCtx RState) (p : BlockShape) (σ0 : RState) (pre : List ProjTableH) (i : Nat) (σi : RState) :
    Prop :=
  ∀ v σ', @blockTablesF2 RState I p (restMs p i) σi = .ok (v, σ') →
    @blockTablesF2 RState I p p.projMembers σ0 = .ok (v.map (pre ++ ·), σ')

theorem ConLecheX86.F2.Prove.F11.InstPis.Done.zero (I : IndCtx RState) (p : BlockShape) (σ0 : RState) : Done I p σ0 [] 0 σ0 := by
  intro v σ' h
  rw [restMs_zero] at h
  rw [h]
  cases v <;> rfl

/-- A member that gets no table (it may not have projections, or it is not structure-like). -/
theorem Done.skip {I : IndCtx RState} {p : BlockShape} {σ0 σi : RState} {pre : List ProjTableH} {i : Nat}
    (hd : Done I p σ0 pre i σi)
    (e : @blockTablesF2 RState I p (restMs p i) = @blockTablesF2 RState I p (restMs p (i + 1))) :
    Done I p σ0 pre (i + 1) σi := by
  intro v σ' h
  exact hd v σ' (by rw [e]; exact h)

theorem skip_noproj (I : IndCtx RState) (p : BlockShape) (i : Nat) (h : i < p.members.length)
    (hp : p.projAllowed i = false) :
    @blockTablesF2 RState I p (restMs p i) = @blockTablesF2 RState I p (restMs p (i + 1)) := by
  rw [restMs_skip p i h hp]

theorem skip_nostruct (I : IndCtx RState) (p : BlockShape) (i : Nat) (h : i < p.members.length)
    (hp : p.projAllowed i = true) (hc : (p.members[i]).structCtor? = none) :
    @blockTablesF2 RState I p (restMs p i) = @blockTablesF2 RState I p (restMs p (i + 1)) := by
  rw [restMs_take p i h hp, bt_cons_none p _ _ hc]

/-- A structure-like member whose bodies the model reads: its table joins `pre`. -/
theorem Done.table {I : IndCtx RState} {p : BlockShape} {σ0 σi σj : RState} {pre : List ProjTableH} {i : Nat}
    (hd : Done I p σ0 pre i σi) (h : i < p.members.length) (hp : p.projAllowed i = true) {c : CValH × Nat}
    (hc : (p.members[i]).structCtor? = some c) {bs : Array Handle}
    (hs : @structProjBodiesF2 RState I (p.members[i]).declared.name p.nP c.2 c.1.type σi = .ok (some bs, σj)) :
    Done I p σ0 (pre ++ [tabOf p p.members[i] c bs]) (i + 1) σj := by
  intro v σ' h2
  have h3 : @blockTablesF2 RState I p (restMs p i) σi = .ok (v.map (tabOf p p.members[i] c bs :: ·), σ') := by
    rw [restMs_take p i h hp, bt_cons_some p _ _ c hc]
    show (do let r ← @structProjBodiesF2 RState I (p.members[i]).declared.name p.nP c.2 c.1.type σi; _) = _
    rw [hs]
    show (do let r ← @blockTablesF2 RState I p (restMs p (i + 1)) σj; _) = _
    rw [h2]
    rfl
  rw [hd _ _ h3]
  cases v <;> simp [tabOf]

/-- A structure-like member whose bodies the model cannot read: the whole model answers `none`. -/
theorem Done.stop {I : IndCtx RState} {p : BlockShape} {σ0 σi σj : RState} {pre : List ProjTableH} {i : Nat}
    (hd : Done I p σ0 pre i σi) (h : i < p.members.length) (hp : p.projAllowed i = true) {c : CValH × Nat}
    (hc : (p.members[i]).structCtor? = some c)
    (hs : @structProjBodiesF2 RState I (p.members[i]).declared.name p.nP c.2 c.1.type σi = .ok (none, σj)) :
    @blockTablesF2 RState I p p.projMembers σ0 = .ok (none, σj) := by
  have h3 : @blockTablesF2 RState I p (restMs p i) σi = .ok (none, σj) := by
    rw [restMs_take p i h hp, bt_cons_some p _ _ c hc]
    show (do let r ← @structProjBodiesF2 RState I (p.members[i]).declared.name p.nP c.2 c.1.type σi; _) = _
    rw [hs]
    rfl
  exact hd _ _ h3

/-- All members walked: the whole model answers the tables made. -/
theorem ConLecheX86.F2.Prove.F11.InstPis.Done.last {I : IndCtx RState} {p : BlockShape} {σ0 σn : RState} {pre : List ProjTableH} {i : Nat}
    (hd : Done I p σ0 pre i σn) (h : p.members.length ≤ i) :
    @blockTablesF2 RState I p p.projMembers σ0 = .ok (some pre, σn) := by
  have := hd (some []) σn (by rw [restMs_end p i h]; rfl)
  simpa using this

/-! ## The structure-like test as the text makes it -/

/-- `structCtor?` from the two fields the text tests: exactly one constructor, no index. -/
theorem structCtor_some (ms : MemberShape) (h1 : ms.ctors.length = 1) (h2 : ms.nIdx = 0) :
    ms.structCtor? = some (ms.ctors.getD 0 default) := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
  unfold MemberShape.structCtor?
  rw [hc]
  simp [h2]

theorem structCtor_none_len (ms : MemberShape) (h1 : ms.ctors.length ≠ 1) : ms.structCtor? = none := by
  unfold MemberShape.structCtor?
  split
  · rename_i c hc; rw [hc] at h1; simp at h1
  · rfl

theorem structCtor_none_idx (ms : MemberShape) (h2 : ms.nIdx ≠ 0) : ms.structCtor? = none := by
  unfold MemberShape.structCtor?
  split
  · simp [h2]
  · rfl

/-- The model's answer of a pure step. -/
theorem pure_ok {α : Type} {a v : α} {σ σ' : RState} (h : (pure a : RM α) σ = .ok (v, σ')) : v = a ∧ σ' = σ := by
  have h' : (Except.ok (a, σ) : Except Stop (α × RState)) = .ok (v, σ') := h
  injection h' with h''
  injection h'' with h1 h2
  exact ⟨h1.symm, h2.symm⟩

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables
