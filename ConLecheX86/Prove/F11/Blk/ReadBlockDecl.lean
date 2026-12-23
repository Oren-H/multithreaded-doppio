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

/-- **`readBlockShape` keeps the three numbers**, at any context whose store laws hold and whose level comparison
keeps them. -/
theorem dk_readBlockShape (L : StLaws σ) (hE : ∀ u v, DeclKeep (IndCtx.isEquivL (σ := σ) u v))
    (nPd : Nat) (block : List CInfoH) : DeclKeep (Ind.readBlockShape (σ := σ) nPd block) := by
  unfold Ind.readBlockShape
  dkk [declKeep_of_stateSame (ss_blockMemberCounts _ _ _ _ _ _ _),
    declKeep_of_stateSame (ss_stripPis _ _), declKeep_of_stateSame (stateSame_view _),
    declKeep_intern L _, hE _ _, dk_paramLevels L _,
    declKeep_of_stateSame (ss_blockGroups _ _ _ _ _),
    declKeep_of_stateSame (ss_mapM (fun _ => stateSame_bind (ss_recTargetOf _ _ _) (fun _ => stateSame_pure _)) _)]

/-- **`readBlock` keeps the three numbers**, under the same two facts. -/
theorem dk_readBlock (L : StLaws σ) (hE : ∀ u v, DeclKeep (IndCtx.isEquivL (σ := σ) u v))
    (nPd : Nat) (block : List CInfoH) : DeclKeep (Ind.readBlock (σ := σ) nPd block) := by
  unfold Ind.readBlock
  dkk [dk_readBlockShape L hE _ _]

end Gen

/-! ## At the tier -/

theorem stLaws_T (T : TierI) : @StLaws RState T.I :=
  letI : IndCtx RState := T.I
  { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
    get_set := fun s => by rw [T.setStore_eq, T.store_eq]
    set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
    store_bump := T.store_bumpGen
    bump_setStore := T.bumpGen_setStore }

/-- The tier's level comparison is M3k's `isEquivLH`, which keeps the three numbers. -/
theorem isEquivL_T (T : TierI) (u v : Handle) :
    @DeclKeep RState T.I _ (@IndCtx.isEquivL RState T.I u v) := by
  intro s s' a hr
  rw [T.isEquivL_eq] at hr
  have h := DgenDeclKeepB.isEquivLH_dk u v s a s' hr
  rw [T.store_eq, T.store_eq]
  exact h

/-- **A run of `ib_read_block`'s model that answers keeps the three numbers** (`decl`, `natRes`, `strRes`), at
every tier, with no hypothesis. -/
theorem readBlock_declFlags (T : TierI) {nPd : Nat} {block : List CInfoH} {σ σ' : RState}
    {v : Except Ind.CheckError Ind.BlockShape}
    (h : @Ind.readBlock RState T.I nPd block σ = .ok (v, σ')) : DeclFlags σ.store σ'.store := by
  have hk := @dk_readBlock RState T.I (stLaws_T T) (isEquivL_T T) nPd block σ σ' v h
  rw [T.store_eq, T.store_eq] at hk
  exact hk

/-- **`ib_read_block` declares nothing**: a run of its model that answers leaves the store's `decl` table as it
found it. So `DeclKept cs` holds for every `cs`. -/
theorem readBlock_decl (T : TierI) {nPd : Nat} {block : List CInfoH} {σ σ' : RState}
    {v : Except Ind.CheckError Ind.BlockShape}
    (h : @Ind.readBlock RState T.I nPd block σ = .ok (v, σ')) : σ'.store.decl = σ.store.decl :=
  (DeclFlags.parts (readBlock_declFlags T h)).1

/-- The same in the form of `readBlockIC`'s model: what a caller holding
`(readBlockIC T nd).Meets` reads off the post's model equation. -/
theorem ib_read_block_decl (T : TierI) {x : RbA} {fe : EnvV} {σ σ' : RState}
    {v : Except Ind.CheckError Ind.BlockShape}
    (h : (fun (x : RbA) (_ : EnvV) => @Ind.readBlock RState T.I x.nPd x.block) x fe σ = .ok (v, σ')) :
    σ'.store.decl = σ.store.decl :=
  readBlock_decl T h

theorem ib_read_block_declKept (T : TierI) {x : RbA} {fe : EnvV} {σ σ' : RState}
    {v : Except Ind.CheckError Ind.BlockShape}
    (h : (fun (x : RbA) (_ : EnvV) => @Ind.readBlock RState T.I x.nPd x.block) x fe σ = .ok (v, σ'))
    (cs : List CInfoH) : ∀ c ∈ cs, σ'.store.declOf c.cv.name = σ.store.declOf c.cv.name := by
  intro c _
  have hd : σ'.store.decl = σ.store.decl := readBlock_decl T h
  first
    | (unfold Store.declOf; rw [hd])
    | (simp only [Store.declOf, hd])

end ConLecheX86.Prove.F11.Blk.ReadBlockDecl
