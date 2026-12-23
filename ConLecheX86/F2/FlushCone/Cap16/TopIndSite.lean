import ConLecheX86.F2.FlushCone.Cap16.TopIndRegion
import ConLecheX86.F2.FlushCone.Cap16.PartTopIndCtors
import ConLecheX86.F2.FlushCone.Cap16.PartProjStep
import ConLecheX86.F2.FlushCone.Cap16.PartProjRep
import ConLecheX86.F2.FlushCone.Cap16.TopIndProjRep
import ConLecheX86.F2.FlushCone.Cap16.TopIndListStep
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (code)
open ConLecheX86.F2.Prove.Cap16.Top
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top

variable [XHost]

theorem ind_region_ac {V : Tables2} (hC : Callees V) (hC0 : Zero74.Callees0 V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    (hPj : ProjStep V)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : IndRegion V :=
  ind_region hC hC0 hP (allStep V) (ConLecheX86.F2.Prove.Cap16.TopIndCtors.ctors_step V) hPj hk

theorem ind_region_r {V : Tables2} (hC : Callees V) (hC0 : Zero74.Callees0 V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    (hR : ProjRep V)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : IndRegion V :=
  ind_region_ac hC hC0 hP (projStep_of_rep V hR) hk

theorem ind_region_site {V : Tables2} (hC : Callees V) (hC0 : Zero74.Callees0 V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : IndRegion V :=
  ind_region_r hC hC0 hP (projRep V) hk

end ConLecheX86.F2.Prove.Cap16.TopInd
