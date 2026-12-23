import ConLecheX86.Prove.F11.CrestForms
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest
open_if_ns ConLecheX86.Prove.F11.Crest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest

open ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

section Forms

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

def mkLZeroK (nd : Nat) : Contract (KArgs V Unit) :=
  rmC V { regs := fun _ _ _ => True, res := ConLecheX86.Prove.F11.Crest.resL, need := nd } (fun _ _ _ => ConLecheX86.Model.mkLF2 .zero) fuelTop

def mkSortK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F11.Crest.SA) :=
  rmC V { regs := ConLecheX86.Prove.F11.Crest.SA.regs, res := resH, need := nd } (fun x _ _ => ConLecheX86.Model.mkEF2 (.sort x.u)) fuelTop

end Forms

/-! ## The crests' contracts with the names bound -/

section Contracts

variable [XHost] (T : TierI)

end Contracts

/-! ## The model at the tier's context -/

section Model

variable (T : TierI)

theorem tier_zeroLevel : @zeroLevelF2 RState T.I = ConLecheX86.Model.mkLF2 .zero := by
  unfold zeroLevelF2 internLNodeF2
  rw [tier_intern]
  rfl

theorem tier_internSortE (u : Handle) : @internSortEF2 RState T.I u = ConLecheX86.Model.mkEF2 (.sort u) := by
  unfold internSortEF2
  rw [tier_internE]
  rfl

theorem tier_internFVarE (i : Nat) (s : Handle) : @internFVarEF2 RState T.I i s = M3c.mkFVarHF2 i s := by
  unfold internFVarEF2
  rw [tier_internE]
  rfl

/-- One step of `nestPhs`: the level zero, its sort, the fvar `i` at it. -/
noncomputable def phsF (i : Nat) : RM Handle := do
  let z ← @zeroLevelF2 RState T.I
  let s ← @internSortEF2 RState T.I z
  @internFVarEF2 RState T.I i s

theorem nestPhs_eq (n : Nat) : @nestPhsF2 RState T.I n = (List.range n).mapM (phsF T) := rfl

theorem phs_step {i : Nat} {σ σ1 σ2 σ3 : RState} {z s h : Handle}
    (h1 : ConLecheX86.Model.mkLF2 .zero σ = .ok (z, σ1)) (h2 : ConLecheX86.Model.mkEF2 (.sort z) σ1 = .ok (s, σ2))
    (h3 : M3c.mkFVarHF2 i s σ2 = .ok (h, σ3)) : phsF T i σ = .ok (h, σ3) := by
  unfold phsF
  rw [tier_zeroLevel, RM.bind_ok h1, tier_internSortE, RM.bind_ok h2, tier_internFVarE, h3]

theorem phs_succ {i : Nat} {σ0 σi σj : RState} {l : List Handle} {h : Handle}
    (hl : (List.range i).mapM (phsF T) σ0 = .ok (l, σi)) (hf : phsF T i σi = .ok (h, σj)) :
    (List.range (i + 1)).mapM (phsF T) σ0 = .ok (l ++ [h], σj) := by
  rw [List.range_succ, List.mapM_append, RM.bind_ok hl]
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  rw [RM.bind_ok hf]
  rfl

/-- `nestCanonCrest`: `instPisWith` answers `none`. -/
theorem ncc_none {names : List Handle} {us : Handle} {n : Nat} {cty : Handle} {σ0 σ1 σ2 : RState}
    {phs : List Handle} (hp : @nestPhsF2 RState T.I n σ0 = .ok (phs, σ1))
    (hi : @instPisWithF2 RState T.I phs cty σ1 = .ok (none, σ2)) :
    @nestCanonCrestF2 RState T.I names us n cty σ0 = .ok (none, σ2) := by
  unfold nestCanonCrestF2
  rw [RM.bind_ok hp, RM.bind_ok hi]
  rfl

/-- `nestCanonCrest`: `instPisWith` answers `some t`, `replaceApps` makes `r`. -/
theorem ncc_some {names : List Handle} {us : Handle} {n : Nat} {cty : Handle} {σ0 σ1 σ2 σ3 : RState}
    {phs : List Handle} {t r : Handle} (hp : @nestPhsF2 RState T.I n σ0 = .ok (phs, σ1))
    (hi : @instPisWithF2 RState T.I phs cty σ1 = .ok (some t, σ2))
    (hr : @replaceAppsF2 RState T.I names us 0 n t σ2 = .ok (r, σ3)) :
    @nestCanonCrestF2 RState T.I names us n cty σ0 = .ok (some r, σ3) := by
  unfold nestCanonCrestF2
  rw [RM.bind_ok hp, RM.bind_ok hi]
  show (do let r ← @replaceAppsF2 RState T.I names us 0 n t; pure (some r) : RM (Option Handle)) σ2 = _
  rw [RM.bind_ok hr]
  rfl

/-- `nestCrest`: the canonical crest is `none`. -/
theorem ncr_none {names : List Handle} {us : Handle} {ds holes : List Handle} {cty : Handle} {σ0 σ1 : RState}
    (hc : @nestCanonCrestF2 RState T.I names us ds.length cty σ0 = .ok (none, σ1)) :
    @nestCrestF2 RState T.I names us ds holes cty σ0 = .ok (none, σ1) := by
  unfold nestCrestF2
  rw [RM.bind_ok hc]
  rfl

/-- `nestCrest`: the canonical crest is `some c`, the key map put in. -/
theorem ncr_some {names : List Handle} {us : Handle} {ds holes : List Handle} {cty : Handle} {σ0 σ1 σ2 : RState}
    {c r : Handle} (hc : @nestCanonCrestF2 RState T.I names us ds.length cty σ0 = .ok (some c, σ1))
    (hr : @replaceFVarsF2 RState T.I (.keyMap ds holes) c σ1 = .ok (r, σ2)) :
    @nestCrestF2 RState T.I names us ds holes cty σ0 = .ok (some r, σ2) := by
  unfold nestCrestF2
  rw [RM.bind_ok hc]
  show (do let r ← @replaceFVarsF2 RState T.I (.keyMap ds holes) c; pure (some r) : RM (Option Handle)) σ1 = _
  rw [RM.bind_ok hr]
  rfl

end Model

/-! ## Lists and handles -/

/-! ## The u32 cells of a region -/

/-! ## The buffer's size -/

end ConLecheX86.F2.Prove.F11.Crest
