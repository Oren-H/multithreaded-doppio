import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.F2.Models.AliasInd
import ConLecheX86.F2.Models.AliasBlk

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun (StLaws)
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.Blk.ReadBlockDecl

namespace ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk

/-- **The closure tactic for `DeclKeep`**. -/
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

theorem internMk_flags {st st' : Store} {v : Node} {h : Handle} (hi : st.internMk v = some (h, st')) :
    DeclFlags st st' :=
  intern_flags hi

section Gen

variable {σ : Type} [IndCtx σ]

open ConLeche ConLecheX86.Model.Store ConLecheX86.Link.Rerun in
/-- `EnvKeepRead.declKeep_intern` at `Ind.internMk`. -/
theorem declKeep_internMk (L : StLaws σ) (v : Node) : DeclKeep (ConLecheX86.Model.Ind.internMk (σ := σ) v) := by
  intro s s' a h
  unfold ConLecheX86.Model.Ind.internMk at h
  obtain ⟨st, s₁, h1, h2⟩ := bind_ok' h
  obtain ⟨hst, hs1⟩ := getStore_ok h1
  subst hs1
  cases hi : st.internMk v with
  | none => simp only [hi] at h2; exact nomatch fail_ok' h2
  | some p =>
    obtain ⟨hh, st'⟩ := p
    simp only [hi] at h2
    obtain ⟨u, s₂, h3, h4⟩ := bind_ok' h2
    rw [(pure_ok' h4).2, setStore_ok h3, L.set_get, ← hst]
    exact internMk_flags hi

/-- `Blk.ReadBlockDecl.dk_paramLevels` at `Ind.paramLevelsMk`. -/
theorem dk_paramLevelsMk (L : StLaws σ) (lps : List Handle) : DeclKeep (Ind.paramLevelsMk (σ := σ) lps) := by
  unfold Ind.paramLevelsMk
  exact declKeep_bind (dk_paramLevels_go L lps) (fun _ => declKeep_internMk L _)

/-- `Blk.ReadBlockDecl.dk_readBlockShape` at `Ind.readBlockShapeMk`: **`readBlockShape`
keeps the three numbers**, at any context whose store laws hold and whose level comparison keeps them. -/
theorem dk_readBlockShapeMk (L : StLaws σ) (hE : ∀ u v, DeclKeep (IndCtx.isEquivL (σ := σ) u v))
    (nPd : Nat) (block : List CInfoH) : DeclKeep (Ind.readBlockShapeMk (σ := σ) nPd block) := by
  unfold Ind.readBlockShapeMk
  dkk [declKeep_of_stateSame (ss_blockMemberCounts _ _ _ _ _ _ _),
    declKeep_of_stateSame (ss_stripPis _ _), declKeep_of_stateSame (stateSame_view _),
    declKeep_intern L _, hE _ _, dk_paramLevelsMk L _,
    declKeep_of_stateSame (ss_blockGroups _ _ _ _ _),
    declKeep_of_stateSame (ss_mapM (fun _ => stateSame_bind (ss_recTargetOf _ _ _) (fun _ => stateSame_pure _)) _)]

end Gen

end ConLecheX86.Prove.F11.Blk.ReadBlockDeclMk
