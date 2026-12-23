import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMeets2
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopInduct
import ConLecheX86.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.FlushCone.Cap16.PromoteGoCuts
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.FlushCone.Cap16.PartTopValue
import ConLecheX86.FlushCone.Cap16.TopInductInv
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Top.Meets110
open_if_ns ConLecheX86.Prove.Cap16.Top.Meets110

open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Prove.Cap16.Zero74 (Callees0)
open ConLecheX86.F2.Prove.Cap16.GoTable (LoopCuts)
open ConLecheX86.F2.Prove.Cap16.Top (FromGen)

variable [XHost]

/-! ## 1. The top from its eight cuts -/

/-- The payload law of a table family: its `V.ok` gives `PayloadOK2` of the makers' units (`Makers.payload`). -/
abbrev PayloadLaw (V : Tables2) : Prop :=
  ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us

/-- **A middle region in `value_region`'s form**: for a table family whose seven callees meet their contracts,
whose three walkers have their zero paths and whose `V.ok` gives the payload, at every placement of the top's
code, the region of cut `c` for every call. -/
abbrev RegionC (V : Tables2) (c : ConLecheX86.Prove.Cap16.Top.Cut) : Prop :=
  Callees V → Callees0 V → PayloadLaw V → ∀ {k : Nat}, XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k → RegionOf V c

theorem value_regionC (V : Tables2) : RegionC V .value :=
  fun hC _ hP _ hk => TopValue.value_region hC hP hk

theorem induct_regionC (V : Tables2) : RegionC V .induct :=
  fun hC _ hP _ hk => TopValue.induct_region hC hP hk

/-- **(1) The top's Meets from its eight cuts.** -/
theorem capPromote_meets_top (V : Tables2) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hP : PayloadLaw V) (hC : Callees V) (hC0 : Callees0 V)
    (hentry : EntryRegion V) (hcrec : RegionC V .crec) (hvalue : RegionC V .value)
    (hinduct : RegionC V .induct) (hind : RegionC V .ind) (hrec : RegionC V .recr)
    (hnext : RegionC V .next) (hdone : DoneRegion V) : FromGen V :=
  capPromote_from_regions V hentry (hcrec hC hC0 hP hk) (hvalue hC hC0 hP hk)
    (hinduct hC hC0 hP hk) (hind hC hC0 hP hk) (hrec hC hC0 hP hk) (hnext hC hC0 hP hk) hdone

/-! ## 2. The seven callees from their regions -/

/-- The Meets of `cap_promote_go`. -/
abbrev GoM (V : Tables2) : Prop := (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go")

/-- The Meets of `cap_promote_kid`. -/
abbrev KidM (V : Tables2) : Prop := (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid")

/-- The Meets of `cap_promote_fire`. -/
abbrev FireM (V : Tables2) : Prop := (fireC V).Meets 0 (Kraken.Labels.label! "cap_promote_fire")

/-- **(2) The seven callees.** `go` and `kid` come out of store's strong induction over the go table's regions
(`GoMeets.goC_meets`, `kidC_meets`); each walker is a step over the callees its text calls. -/
theorem callees_meets (V : Tables2) (nw : Nat) (L : Nat → LoopCuts V)
    (hgent : GoMeets.EntryRegion V nw L) (hgout : GoMeets.OutRegion V nw L)
    (hgarm : GoMeets.ArmRegions V nw L) (hkid : GoMeets.KidStep V)
    (hfield : GoM V → (fieldC V).Meets 0 (Kraken.Labels.label! "cap_promote_field"))
    (hlist : GoM V → (listC V).Meets 0 (Kraken.Labels.label! "cap_promote_list"))
    (hfire : KidM V → FireM V)
    (hrules : KidM V → FireM V → (rulesC V).Meets 0 (Kraken.Labels.label! "cap_promote_rules"))
    (hproj : KidM V → (projC V).Meets 0 (Kraken.Labels.label! "cap_promote_proj")) :
    Callees V := by
  have hg : GoM V := GoMeets.goC_meets V nw L hgent hgout hgarm hkid
  have hk : KidM V := GoMeets.kidC_meets V nw L hgent hgout hgarm hkid
  have hf : FireM V := hfire hk
  exact ⟨hg, hk, hfield hg, hlist hg, hrules hk hf, hf, hproj hk⟩

/-! ## 3. The whole -/

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
