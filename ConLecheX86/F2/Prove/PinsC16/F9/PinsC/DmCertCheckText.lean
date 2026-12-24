import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheck
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck

export ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck (b0 b1 b2 b3 b4 b5 code stack_layout core_trans zext32
  wpS_swap pointsTo32_memRegion hcell69 storeWords32_noRO heapWords32_noRO envCells_noRO walkArea_noRO
  lends_words32 lends_dc Cut)

open ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck (CoreLaws)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC.C16
open ConLecheX86.Prove.F9.PinsC (DCArgs dcHyps DCCells IArgs DArgs LimitCell WalkArea wpS_held wpS_held_ent resB dec_BI_NAT hslot hslots)
open_if_ns ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

set_option maxRecDepth 8192 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.dm_cert_check := by rfl

variable [XHost] (A : ArmsIR)

theorem dm_cert_check_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check k)
    (T : Tables2) (hP : PinsCIR A T) (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi))
    (hL : CoreLaws A.C) (hFL : FvLiftR A) (hTK : TablesKeep2 T) (hMQ : MkQ T) (hMF : MkFQ T)
    (hDG : (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard"))
    (hFV : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hI : (inferDCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (dmCertCheckCR A).Meets 0 (Kraken.Labels.label! "dm_cert_check") :=
  dmCertCheck_meets_code A (code_eq_text ▸ hk) T hP hTno hL hFL hTK hMQ hMF hDG hFV hM hI hD

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck
