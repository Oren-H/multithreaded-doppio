import ConLecheX86.Prove.F1.PsLinesIe
import ConLecheX86.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesLamSite
import ConLecheX86.Hand.Prove.F1.PsLinesTwinOf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.F2.Prove.Twin
open ConLecheX86.Prove.Twin (IdKeep)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
variable {V : Tables2} {W : RestView} [XHost]

/-- The region at `ps_lines__ie`, at the twin. -/
theorem r_ieT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) :
    (cutsT room dc x R ra t).Region ((psLinesCT V W room).Outcome (dc + 64) x R ra t) (.ie j p q) :=
  fun s hpre m hm => by
    obtain ⟨hL, hj, hhead⟩ := hpre
    have hidk := hL.idk
    exact ConLecheX86.Hand.Prove.F1.PsLinesLamSite.ie_runs hk room dc hpf x R ra t j p q
      (T := (cutsT room dc x R ra t).Tgt ((psLinesCT V W room).Outcome (dc + 64) x R ra t)
        ((cutsT room dc x R ra t).meas (.ie j p q) s))
      (fun s' hL' hm' => Runs.done (Or.inr ⟨.gen j p q, rfl, ⟨⟨hL'.toTwin hidk, hj⟩, hm'⟩,
        show 10 * (x.ls.length - j) + 6 < 10 * (x.ls.length - j) + 8 by omega⟩))
      (fun a st hg hm' => Runs.done (Or.inl (ps_endT rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hg hm')))
      (fun sI i bi s' hL' hpre' hnum hi hr10 hrdx hm' => Runs.done (Or.inr ⟨.lbody j p q sI i bi, rfl,
        ⟨⟨hL'.toTwin hidk, hj, hpre', hnum, hi, hr10, hrdx⟩, hm'⟩,
        show 10 * (x.ls.length - j) + 7 < 10 * (x.ls.length - j) + 8 by omega⟩))
      hL.toPlain hj hhead hm

end ConLecheX86.F2.Prove.F1.PsLines
