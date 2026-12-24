import ConLecheX86.Plain.F2.Prove.F1.PsLines6Close
import ConLecheX86.Plain.F2.Prove.F1.PsLines6QpAll
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Exit
import ConLecheX86.Plain.F2.Prove.F1.PsLines6QlHead
import ConLecheX86.Plain.F2.Prove.F1.PsLines6QlBody
import ConLecheX86.Plain.F2.Prove.F1.PsLines6MidNmQl
import ConLecheX86.Plain.F2.Prove.F1.PsLines6MidTyQ
import ConLecheX86.Plain.F2.Prove.F1.PsLines6QlEnd

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **A lambda line in the loop for nine digits.** -/
theorem ql_line {k : Nat} (hk : XInfixAt lcode k) : LineZ V W kLamW "ps_plain__ql" "ps_plain__lam_old" := by
  intro LG hLG hV room dc x R ra t T hA w v hwv j hold hst hN p q g c0 t0 s hS hm
  have hN' := NextLn.of_lt hN
  have hR : ∀ i, (Qlcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) i := fun
    | .head g => ql_head hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .k2 g => ql_k2 hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .k3 g => ql_k3 hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .k4 g => ql_k4 hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .body g bi => ql_body hk LG room dc x R ra t w v hA j p q c0 t0 g bi
    | .nmiss g bi P => ql_nmiss hk LG room dc x R ra t w v hA j p q c0 t0 g bi P
    | .nput g bi P d v2 => ql_nput hk LG room dc x R ra t w v hA j p q c0 t0 g bi P d v2
    | .name g bi P d v2 => ql_name hk LG room dc x R ra t w v hA j p q c0 t0 g bi P d v2
    | .tmiss g bi P => ql_tmiss hk LG room dc x R ra t w v j p q c0 t0 g bi P
    | .type g bi P d v3 => ql_type hk LG hLG room dc hV x R ra t w v hA j hN' p q c0 t0 g bi P d v3
    | .app g bi P v3 => ql_app hk LG hLG room dc hV x R ra t w v hA j hN' p q c0 t0 g bi P v3
    | .oth g bi P v3 => ql_oth hk LG hLG room dc hV x R ra t w v hwv j hst p q c0 t0 g bi P v3
    | .slow g => ql_slow hk LG room dc x R ra t w v hwv j p q c0 t0 (hold p q) g
  exact runs_trans ((Qlcuts LG room dc x R ra t w v j p q c0 t0).runs_label hR (.head g) rfl hS hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
