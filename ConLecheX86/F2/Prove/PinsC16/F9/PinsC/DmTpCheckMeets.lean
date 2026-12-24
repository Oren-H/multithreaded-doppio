import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmTpCheckDfq
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmTpCheckText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of frame32 wpS_open1)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost] (A : ArmsIR)

/-- **`dm_tp_check` meets `dmTpCheckC A W`** on every host that holds its code, at every placement, RELATIVE to the
contracts of `env_find` and `defeq` (`hKV`: the added hypothesis). -/
theorem dm_tp_check_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2) (W : BitVec 64) (hP : PinsCIR A T)
    (hV : PinsVIR A T W) (hKV : CoreKeepsFv A)
    (hEF : Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (dmTpCheckCR A W).Meets 0 (Kraken.Labels.label! "dm_tp_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 A W x R ra t).runs_label (fun
    | .entry => r_entry A hk T W hP hV x R ra t
    | .loop c g => r_loop A hk T W hP hV hEF x R ra t c g
    | .dfq c c1 g1 sty => r_dfq_pf A hk T W hP hV hKV hD x R ra t c c1 g1 sty) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem dm_tp_check_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check k)
    (T : Tables2) (W : BitVec 64) (hP : PinsCIR A T) (hV : PinsVIR A T W) (hKV : CoreKeepsFv A)
    (hEF : Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (dmTpCheckCR A W).Meets 0 (Kraken.Labels.label! "dm_tp_check") :=
  dm_tp_check_meets_code A (code_eq_text2 ▸ hk) T W hP hV hKV hEF hD

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck
