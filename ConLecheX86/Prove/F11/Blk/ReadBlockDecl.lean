import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.DgenDeclKeepB

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun (StLaws)
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.Prove.F11.Blk.ReadBlockDecl

/-- **The closure tactic for `StateSame`**: `pure`, `fail`, `bind`, the case splits and `let`s, then the leaf
lemmas given in the list (tried by `exact`). -/
local syntax "ssk" ("[" term,* "]")? : tactic
local macro_rules
  | `(tactic| ssk) => `(tactic| ssk [])
  | `(tactic| ssk [$ts,*]) => do
    let mut alt ← `(Lean.Parser.Tactic.tacticSeq| fail "ssk: no rule")
    for t in ts.getElems.reverse do
      alt ← `(Lean.Parser.Tactic.tacticSeq| first | exact $t | $alt)
    `(tactic| repeat' (first
      | with_reducible exact stateSame_pure _
      | with_reducible exact stateSame_fail _
      | with_reducible refine stateSame_bind ?_ (fun _ => ?_)
      | dsimp only
      | split
      | $alt))

/-- **The closure tactic for `DeclKeep`**: the same shape. -/
local syntax "dkk" ("[" term,* "]")? : tactic
local macro_rules
  | `(tactic| dkk) => `(tactic| dkk [])
  | `(tactic| dkk [$ts,*]) => do
    let mut alt ← `(Lean.Parser.Tactic.tacticSeq| fail "dkk: no rule")
    for t in ts.getElems.reverse do
      alt ← `(Lean.Parser.Tactic.tacticSeq| first | exact $t | $alt)
    `(tactic| repeat' (first
      | with_reducible exact declKeep_pure _
      | with_reducible exact declKeep_fail _
      | with_reducible refine declKeep_bind ?_ (fun _ => ?_)
      | dsimp only
      | split
      | $alt))

section Gen

variable {σ : Type} [IndCtx σ]

/-! ## The list combinators, for readers -/

omit [IndCtx σ] in
theorem ss_mapM {α β : Type} {f : α → AM σ β} (hf : ∀ x, StateSame (f x)) :
    ∀ l : List α, StateSame (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact stateSame_pure _
  | x :: l => by
    rw [List.mapM_cons]
    exact stateSame_bind (hf x) (fun _ => stateSame_bind (ss_mapM hf l) (fun _ => stateSame_pure _))

omit [IndCtx σ] in
theorem ss_filterAuxM {α : Type} {p : α → AM σ Bool} (hp : ∀ x, StateSame (p x)) :
    ∀ (l acc : List α), StateSame (List.filterAuxM p l acc)
  | [], acc => by simp only [List.filterAuxM]; exact stateSame_pure _
  | x :: l, acc => by
    simp only [List.filterAuxM]
    exact stateSame_bind (hp x) (fun _ => ss_filterAuxM hp l _)

theorem ss_filterM {α : Type} {p : α → AM σ Bool} (hp : ∀ x, StateSame (p x)) (l : List α) :
    StateSame (l.filterM p) := by
  unfold List.filterM
  exact stateSame_bind (ss_filterAuxM hp l []) (fun _ => stateSame_pure _)

omit [IndCtx σ] in
theorem ss_findM {α : Type} {p : α → AM σ Bool} (hp : ∀ x, StateSame (p x)) :
    ∀ l : List α, StateSame (l.findM? p)
  | [] => by simp only [List.findM?]; exact stateSame_pure _
  | x :: l => by
    simp only [List.findM?]
    refine stateSame_bind (hp x) (fun b => ?_)
    cases b
    · exact ss_findM hp l
    · exact stateSame_pure _

/-! ## The readers of `readBlockShape` -/

theorem ss_failDanglingE {α : Type} : StateSame (Ind.failDanglingE : AM σ α) := by
  unfold Ind.failDanglingE
  exact stateSame_fail _

theorem ss_addWord (a b : Nat) : StateSame (Ind.addWord (σ := σ) a b) := by
  unfold Ind.addWord
  split
  · exact stateSame_fail _
  · exact stateSame_pure _

theorem ss_stripPis : ∀ (k : Nat) (h : Handle), StateSame (Ind.stripPis (σ := σ) k h)
  | 0, h => by simp only [Ind.stripPis]; exact stateSame_pure _
  | k + 1, h => by
    simp only [Ind.stripPis]
    ssk [stateSame_tagOf _, stateSame_viewBind _, ss_failDanglingE, ss_stripPis k _]

theorem ss_memberIdxAt (names : List Handle) (lvls e : Handle) :
    StateSame (Ind.memberIdxAt? (σ := σ) names lvls e) := by
  unfold Ind.memberIdxAt?
  ssk [stateSame_tagOf _, stateSame_viewConst _, ss_failDanglingE]

theorem ss_recTargetOf (names : List Handle) (mI : Nat) (ty : Handle) :
    StateSame (Ind.recTargetOf (σ := σ) names mI ty) := by
  unfold Ind.recTargetOf
  ssk [ss_stripPis _ _, stateSame_tagOf _, stateSame_viewBind _, stateSame_getAppFn _ _,
    stateSame_viewConst _, ss_failDanglingE]

theorem ss_ctorMember (names : List Handle) (lvls : Handle) (nP : Nat) (c : CValH × Nat) :
    StateSame (Ind.ctorMember? (σ := σ) names lvls nP c) := by
  unfold Ind.ctorMember?
  ssk [ss_stripPis _ _, stateSame_getAppFn _ _, ss_memberIdxAt _ _ _]

theorem ss_blockGroups (names : List Handle) (lvls : Handle) (nP k : Nat) (cs : List (CValH × Nat)) :
    StateSame (Ind.blockGroups (σ := σ) names lvls nP k cs) := by
  unfold Ind.blockGroups
  split
  · exact stateSame_pure _
  · refine ss_mapM (fun m => ?_) _
    refine ss_filterM (fun c => ?_) _
    refine stateSame_bind (ss_ctorMember _ _ _ _) (fun o => ?_)
    cases o <;> exact stateSame_pure _

theorem ss_blockCounts (nPd k nC nR : Nat) (cvT : CValH) (r : Option (Nat × Nat)) :
    StateSame (Ind.blockCounts (σ := σ) nPd k nC nR cvT r) := by
  unfold Ind.blockCounts
  ssk [stateSame_piBinders _ _, stateSame_view _, ss_addWord _ _]

theorem ss_blockMemberCounts (nPd k nC : Nat) (names : List Handle)
    (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) :
    ∀ (m : Nat) (ts : List CValH), StateSame (Ind.blockMemberCounts (σ := σ) nPd k nC names rs m ts)
  | _, [] => by simp only [Ind.blockMemberCounts]; exact stateSame_pure _
  | m, cvT :: ts => by
    simp only [Ind.blockMemberCounts]
    ssk [ss_findM (fun _ => stateSame_bind (ss_recTargetOf _ _ _) (fun _ => stateSame_pure _)) _,
      ss_blockCounts _ _ _ _ _ _, ss_blockMemberCounts nPd k nC names rs (m + 1) ts]

/-! ## The writers: interns, and the level comparison -/

theorem dk_paramLevels_go (L : StLaws σ) : ∀ lps : List Handle, DeclKeep (Ind.paramLevels.go (σ := σ) lps)
  | [] => by simp only [Ind.paramLevels.go]; exact declKeep_pure _
  | n :: ns => by
    simp only [Ind.paramLevels.go]
    exact declKeep_bind (declKeep_intern L _)
      (fun _ => declKeep_bind (dk_paramLevels_go L ns) (fun _ => declKeep_pure _))

theorem dk_paramLevels (L : StLaws σ) (lps : List Handle) : DeclKeep (Ind.paramLevels (σ := σ) lps) := by
  unfold Ind.paramLevels
  exact declKeep_bind (dk_paramLevels_go L lps) (fun _ => declKeep_intern L _)

/-! ## `readBlockShape` and `readBlock` -/

end Gen

/-! ## At the tier -/

theorem stLaws_T (T : TierI) : @StLaws RState T.I :=
  letI : IndCtx RState := T.I
  { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
    get_set := fun s => by rw [T.setStore_eq, T.store_eq]
    set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
    store_bump := T.store_bumpGen
    bump_setStore := T.bumpGen_setStore }

end ConLecheX86.Prove.F11.Blk.ReadBlockDecl
