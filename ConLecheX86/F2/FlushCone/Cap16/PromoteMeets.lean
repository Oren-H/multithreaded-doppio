import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMeets2
import ConLecheX86.F2.FlushCone.Cap16.MovedCall
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopInduct
import ConLecheX86.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.FlushCone.Cap16.PromoteGoCuts
import ConLecheX86.FlushCone.Cap16.PromoteArea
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

theorem goKid_meets (W : Tables2) (nw : Nat) (L : Nat → LoopCuts W)
    (hgent : GoMeets.EntryRegion W nw L) (hgout : GoMeets.OutRegion W nw L)
    (hgarm : GoMeets.ArmRegions W nw L) (hkid : GoMeets.KidStep W) : GoM W ∧ KidM W :=
  ⟨GoMeets.goC_meets W nw L hgent hgout hgarm hkid, GoMeets.kidC_meets W nw L hgent hgout hgarm hkid⟩

structure Walkers (V : Tables2) : Prop where
  field : (goCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_go") → (fieldC V).Meets 0 (Kraken.Labels.label! "cap_promote_field")
  list : (goCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_go") → (listC V).Meets 0 (Kraken.Labels.label! "cap_promote_list")
  fire : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid") → FireM V
  rules : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid") → FireM V → (rulesC V).Meets 0 (Kraken.Labels.label! "cap_promote_rules")
  proj : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid") → (projC V).Meets 0 (Kraken.Labels.label! "cap_promote_proj")

theorem callees_built (V : Tables2) (hwalk : Walkers V) : Callees V :=
  have hf := hwalk.fire (kidCall_meets V)
  ⟨goCall_meets V, kidCall_meets V, hwalk.field (goCall_meets V), hwalk.list (goCall_meets V),
    hwalk.rules (kidCall_meets V) hf, hf, hwalk.proj (kidCall_meets V)⟩

theorem fromGen_callees (V : Tables2) {k k1 k2 k3 : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3) (hP : PayloadLaw V) (hwalk : Walkers V)
    (hentry : EntryRegion V) (hcrec : RegionC V .crec) (hind : RegionC V .ind) (hrec : RegionC V .recr)
    (hnext : RegionC V .next) (hdone : DoneRegion V) : FromGen V :=
  capPromote_meets_top V hk hP (callees_built V hwalk) (Zero74.callees0 V h1 h2 h3) hentry hcrec
    (value_regionC V) (induct_regionC V) hind hrec hnext hdone

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
