import ConLecheX86.F2.Prove.F11.DabsModel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Compose.Bridge.MakerKFacts
import X86WP.Mech.Conseq
import X86WP.Heap.Extra
import X86WP.Tactic
import ConLecheX86.F2.Prove.F11.DabsRStep
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg FreshFrom)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.TargetAbs.Knot152
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs

/-! ## The one Lean-level fact this file adds: `taw` keeps the declaration numbers and the literal flags -/

/-- One `internE` keeps the declaration numbers and the two literal flags (`Kept.intern_fields` at `.e v`). -/
theorem internE_fields {st st' : Store} {v : NodeE} {h : Handle} (hi : st.internE2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  unfold Store.internE2 Store.intern2 at hi
  split at hi
  · cases hi; exact ⟨rfl, rfl, rfl⟩
  · split at hi
    · cases hi; exact ⟨rfl, rfl, rfl⟩
    · cases hi

/-- **`taw` keeps the declaration numbers and the two literal flags.** Every store step of the memo-free walk is
one `internE` of an expression node, so StoreStep's third clause holds across a whole walk (what
`AbsKnot`/`LeafAbsA` read off `Kept.Grows.decl` of `abs1W_spec` / `absRangeW_spec`; `taw` has no such spec, and
`taw_grows` gives only `WF`, `Ext` and the decoded answer). -/
theorem taw_fields (names : List Handle) (lvls : Handle) (holes : List Handle) :
    ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store),
      taw names lvls holes h st = some (r, st1) →
      st1.decl = st.decl ∧ st1.natRes = st.natRes ∧ st1.strRes = st.strRes := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hrun
  cases hv : st.viewE? h with
  | none => rw [taw, hv] at hrun; cases hrun
  | some v =>
    rw [taw, hv] at hrun
    cases v with
    | bvar _ => cases hrun; exact ⟨rfl, rfl, rfl⟩
    | fvar _ _ => cases hrun; exact ⟨rfl, rfl, rfl⟩
    | sort _ => cases hrun; exact ⟨rfl, rfl, rfl⟩
    | natLit _ => cases hrun; exact ⟨rfl, rfl, rfl⟩
    | strLit _ => cases hrun; exact ⟨rfl, rfl, rfl⟩
    | const n us => cases hrun; exact ⟨rfl, rfl, rfl⟩
    | app f a =>
      simp only at hrun
      split at hrun
      · rename_i hc
        cases h1 : taw names lvls holes f st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨a1, b1, c1⟩ := ih f hc.1 st f' st₁ h1
          cases h2 : taw names lvls holes a st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨a2, b2, c2⟩ := ih a hc.2 st₁ a' st₂ h2
            obtain ⟨a3, b3, c3⟩ := internE_fields hrun
            exact ⟨a3.trans (a2.trans a1), b3.trans (b2.trans b1), c3.trans (c2.trans c1)⟩
      · cases hrun
    | lam ty b =>
      simp only at hrun
      split at hrun
      · rename_i hc
        cases h1 : taw names lvls holes ty st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨ty', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨a1, b1, c1⟩ := ih ty hc.1 st ty' st₁ h1
          cases h2 : taw names lvls holes b st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨a2, b2, c2⟩ := ih b hc.2 st₁ b' st₂ h2
            obtain ⟨a3, b3, c3⟩ := internE_fields hrun
            exact ⟨a3.trans (a2.trans a1), b3.trans (b2.trans b1), c3.trans (c2.trans c1)⟩
      · cases hrun
    | forallE ty b =>
      simp only at hrun
      split at hrun
      · rename_i hc
        cases h1 : taw names lvls holes ty st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨ty', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨a1, b1, c1⟩ := ih ty hc.1 st ty' st₁ h1
          cases h2 : taw names lvls holes b st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨a2, b2, c2⟩ := ih b hc.2 st₁ b' st₂ h2
            obtain ⟨a3, b3, c3⟩ := internE_fields hrun
            exact ⟨a3.trans (a2.trans a1), b3.trans (b2.trans b1), c3.trans (c2.trans c1)⟩
      · cases hrun
    | letE ty u b =>
      simp only at hrun
      split at hrun
      · rename_i hc
        cases h1 : taw names lvls holes ty st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨ty', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨a1, b1, c1⟩ := ih ty hc.1 st ty' st₁ h1
          cases h2 : taw names lvls holes u st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨u', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨a2, b2, c2⟩ := ih u hc.2.1 st₁ u' st₂ h2
            cases h3 : taw names lvls holes b st₂ with
            | none => rw [h3] at hrun; cases hrun
            | some p3 =>
              obtain ⟨b', st₃⟩ := p3
              rw [h3] at hrun
              simp only at hrun
              obtain ⟨a3, b3, c3⟩ := ih b hc.2.2 st₂ b' st₃ h3
              obtain ⟨a4, b4, c4⟩ := internE_fields hrun
              exact ⟨a4.trans (a3.trans (a2.trans a1)), b4.trans (b3.trans (b2.trans b1)),
                c4.trans (c3.trans (c2.trans c1))⟩
      · cases hrun
    | proj sn i x =>
      simp only at hrun
      split at hrun
      · rename_i hc
        cases h1 : taw names lvls holes x st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨x', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨a1, b1, c1⟩ := ih x hc st x' st₁ h1
          obtain ⟨a2, b2, c2⟩ := internE_fields hrun
          exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩
      · cases hrun

/-! ## The view the native contract is taken at, and the kept image after the call -/

variable [XHost]

abbrev taV (vi0 : StoreTImg) (st0 : Store) : Tables2 := freshT (dwT (wTg vi0)) st0

/-- The kept image after the call: the walk memo area's generation and words replaced (`ib_target_abs` bumps the
generation, or wraps). -/
def keptNew (k : KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) : KeptW :=
  { k with gen := gen', walk := ws' }

omit [XHost] in
/-- A live expression handle decodes (under `WF`). -/
theorem liveE_decodes {st : Store} {u : Handle} (hwf : st.WF) (hl : LiveE st u) :
    (st.decodeE u).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? u).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

omit [XHost] in
/-- A handle that decodes is a live expression node. -/
theorem live_of_decodes {st : Store} {u : Handle} (hd : (st.decodeE u).isSome) : LiveE st u := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  show (st.viewE? u).isSome = true
  rw [hv]; rfl

/-! ## The knot form with the entry state pinned -/

/-- The knot form of `ib_target_abs` with the entry's store and the entry's tables image pinned in its
arguments: what one `Contract.Meets.refine` from the native form gives. -/
def fixTa (T : TierI) (st0 : Store) (vi0 : T.V.T.Img) : Contract (KArgs T.V TaK) :=
  { targetAbsK T with
    args := fun a t => (targetAbsK T).args a t ∧ a.σ.store = st0 ∧ a.x.tv = vi0 }

/-! ## The bridge -/

end ConLecheX86.F2.Prove.F11.TargetAbs.Knot152
