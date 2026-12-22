import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F1.PsLinesTwinNG
import ConLecheX86.F2.Compose.Supply.LoopAppPi
import ConLecheX86.F2.Prove.F1.PsLinesIeTwin
import ConLecheX86.F2.Prove.F1.PsLinesLbodyTwin
import ConLecheX86.F2.Prove.F1.PsLinesPbodyT
import ConLecheX86.F2.Prove.F1.PsLinesC16Text
import ConLecheX86.F2.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
variable {V : Tables2} {W : RestView} [XHost]

theorem psLines_meets_codeT {k : Nat} (hk : XInfixAt code k) (room : Room) {dc : Nat}
    (hdc : dc + 72 < 2 ^ 64)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (hpg : (ConLecheX86.F2.Prove.Twin.pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 V)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi")) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Meets (dc + 64) (Kraken.Labels.label! "ps_lines") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsT room dc x R ra t).runs_label
    (fun
      | .entry => r_entryT hk room dc x R ra t
      | .next j p q => r_nextT hk room dc x R ra t j p q
      | .gen j p q => r_genT hk room dc hpg x R ra t j p q
      | .app j p q => r_appT hk room dc hpf hV hmk x R ra t j p q
      | .ie j p q => r_ieT hk room dc hpf x R ra t j p q
      | .pi j p q => r_piT hk room dc x R ra t j p q
      | .lbody j p q sI i bi => r_lbodyT hk room dc hpf hV hmkl x R ra t j p q sI i bi
      | .pbody j p q bi => r_pbodyT hk room dc hpf hV hmkp x R ra t j p q bi)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, hdc⟩ hmem

end ConLecheX86.F2.Prove.F1.PsLines

namespace ConLecheX86.F2.Prove.F1.PsLinesC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1
variable {V : Tables2} {W : RestView} [XHost]

theorem ps_lines_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.ps_lines k) (room : Room)
    {dc : Nat} (hdc : dc + 72 < 2 ^ 64)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (hpg : (ConLecheX86.F2.Prove.Twin.pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 V)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi")) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Meets (dc + 64) (Kraken.Labels.label! "ps_lines") :=
  ConLecheX86.F2.Prove.F1.PsLines.psLines_meets_codeT (code_eq_text ▸ hk) room hdc hpf hpg hV hmk hmkl hmkp

end ConLecheX86.F2.Prove.F1.PsLinesC16
