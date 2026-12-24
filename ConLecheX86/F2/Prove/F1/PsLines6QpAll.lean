import ConLecheX86.F2.Prove.F1.PsLines6Exit
import ConLecheX86.F2.Prove.F1.PsLines6QpHead
import ConLecheX86.F2.Prove.F1.PsLines6QpBody
import ConLecheX86.F2.Prove.F1.PsLines6MidNmQp
import ConLecheX86.F2.Prove.F1.PsLines6MidTyQ
import ConLecheX86.F2.Prove.F1.PsLines6QpEnd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **An arrow line in the loop for nine digits.** -/
theorem qp_line {k : Nat} (hk : XInfixAt lcode k) : LineZ V W kPiW "ps_lines__qp" "ps_lines__pi_old" := by
  intro LG hLG hV room dc x R ra t T hA w v hwv j hold hst hN p q g c0 t0 s hS hm
  have hN' := NextLn.of_lt hN
  have hR : ∀ i, (Qpcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) i := fun
    | .head g => qp_head hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .k2 g => qp_k2 hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .k3 g => qp_k3 hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .k4 g => qp_k4 hk LG room dc x R ra t w v hA j p q c0 t0 g
    | .body g bi => qp_body hk LG room dc x R ra t w v hA j p q c0 t0 g bi
    | .nmiss g bi P => qp_nmiss hk LG room dc x R ra t w v hA j p q c0 t0 g bi P
    | .nput g bi P d v2 => qp_nput hk LG room dc x R ra t w v hA j p q c0 t0 g bi P d v2
    | .name g bi P d v2 => qp_name hk LG room dc x R ra t w v hA j p q c0 t0 g bi P d v2
    | .tmiss g bi P => qp_tmiss hk LG room dc x R ra t w v j p q c0 t0 g bi P
    | .type g bi P d v3 m => qp_type hk LG hLG room dc hV x R ra t w v hA j hN' p q c0 t0 g bi P d v3 m
    | .app g bi P v3 m => qp_app hk LG hLG room dc hV x R ra t w v hA j hN' p q c0 t0 g bi P v3 m
    | .lam g bi P v3 m => qp_lam hk LG hLG room dc hV x R ra t w v hA j hN' p q c0 t0 g bi P v3 m
    | .oth g bi P v3 m => qp_oth hk LG hLG room dc hV x R ra t w v hwv j hst p q c0 t0 g bi P v3 m
    | .slow g m => qp_slow hk LG room dc x R ra t w v hwv j p q c0 t0 m (hold p (q.ahead p.exprs.size m)) g
  exact runs_trans ((Qpcuts LG room dc x R ra t w v j p q c0 t0).runs_label hR (.head g) rfl hS hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2
