import DoppioParAsm.CounterFold
import DoppioParAsm.Gate
import DoppioParAsm.Kind

/-!
# From `decl_kind` to `drv_fold`

The pieces put together: on a host that holds the texts of `decl_kind`, `decl_gate`, `decl_step` and `drv_fold`, and whose
other routines meet the contracts that the release proves, **`drv_fold` with `lo` in the counter runs the fold of a
worker whose range starts at `lo`** (`RangeFold … (recordM …)`).

What is still a hypothesis here, beside the release's contracts:

* `RecView A`: what the recording needs of the arms' view;
* `BasisStable`, `RecFacts`, `RecCur`: what the declaration level and the flush need of a recorded declaration;
* `factsC (recI …)`: `env_facts_ok` behind a recorded declaration. Its text did not change, its contract speaks of the
  step that led to the state.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.F2.Cap16.DrvFoldR (CurLaws)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit StartStep RiseStep)
open ConLecheX86.F2.Prove.F9 ConLecheX86.F2.Prove.F9.Sg ConLecheX86.F2.Prove.F9.Sg.DeclGate
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.Model.StrGate
open ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

namespace Doppio.Par

variable [XHost]

theorem drvFold_worker {A : ArmsIR} {T : Tables2} (hb : BasisStable A.toIface (recA A)) (L : FlushI A.toIface)
    -- the texts
    {k1 k2 k3 k4 : Nat} (hk1 : XInfixAt kindCode k1) (hk2 : XInfixAt DeclGate.code k2) (hk3 : XInfixAt Step.code k3)
    (hk4 : XInfixAt ConLecheX86.F2.Cap16.DrvFoldR.codeR k4)
    -- the arms and the installs
    (ha : Kind.ArmsX A.toIface 0) (hfv : AtDeclR A) (hV : RecView A)
    (hI2 : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn"))
    (hI3 : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm"))
    (hI4 : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque"))
    -- the gates
    (hP : PinsCIR A T) (hGE : DivModPin.GrowsExt A) (hTop : TopKeep A) (hByte : LitByteLaw A)
    (hM : GateModel A) (hN16 : gN gH 16 = some stringName) (hN100 : gN gH 100 = some stringOfByteArrayName)
    (hS : (storesA A).Meets 0 (Kraken.Labels.label! "decl_stores_string"))
    (hC : (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin"))
    (hT : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find"))
    -- the rest of the step
    (hbasis : (basisC A.toIface).Meets 0 (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : (factsC A.toIface).Meets 0 (Kraken.Labels.label! "env_facts_ok"))
    (hfactsR : (factsC (recI A.toIface (recA A) hb)).Meets 0 (Kraken.Labels.label! "env_facts_ok"))
    -- the fold
    (hR : RecFacts A.toIface (recA A) L) (K : MemoSplit L) {Cu : A.toIface.P.St → A.toIface.G → Prop}
    (hCu : CurLaws A.toIface L Cu) (hRC : RecCur A.toIface (recA A) L Cu) (N : StartStep L) (E : RiseStep L)
    (hfl : (flushCR A.toIface L).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    (withTbl (rangeFoldC A.toIface (recA A) L)).Meets 0 (Kraken.Labels.label! "drv_fold") :=
  drvFold_range A.toIface (recA A) hb L hR K hCu hRC N E hk4
    (declStep_cnt A.toIface (recA A) hb hk3
      (declGate_cnt hk2 hP hfv hGE hTop hByte hM hN16 hN100 hS hC
        (declKind_cnt hk1 ha hfv hV hI2 hI3 hI4) hT hF)
      hbasis hfacts hfactsR) hfl

#print axioms drvFold_worker

end Doppio.Par
