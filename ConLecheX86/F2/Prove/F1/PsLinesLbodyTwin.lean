import ConLecheX86.Hand.Prove.F1.PsLinesInline
import ConLecheX86.F2.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesLbodySite403T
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

set_option linter.unusedVariables false in
/-- The region at `ps_lines__lbody` at the twin `psLinesCT`, with `pa_lam`'s twin contract `applyCT`. -/
theorem r_lbodyT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 V)
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) :
    (cutsT room dc x R ra t).Region ((psLinesCT V W room).Outcome (dc + 64) x R ra t) (.lbody j p q sI i bi) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hD, hI, hi, h10, hdx⟩ := hpre
  have hidk := hL.idk
  exact lbody_runsT hk room dc hV hmkl x R ra t j p q
    (T := (cutsT room dc x R ra t).Tgt ((psLinesCT V W room).Outcome (dc + 64) x R ra t)
      ((cutsT room dc x R ra t).meas (.lbody j p q sI i bi) s))
    hidk
    (fun s' hL' hm' => Runs.done (Or.inr ⟨.gen j p q, rfl, ⟨⟨hL'.toTwin hidk, hj⟩, hm'⟩,
      show 10 * (x.ls.length - j) + 6 < 10 * (x.ls.length - j) + 7 by omega⟩))
    (fun a st hg hm' => Runs.done (Or.inl (ps_endT rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hg hm')))
    (fun p' q' s' hL' hidk' hm' => Runs.done (Or.inr ⟨.next (j + 1) p' q', rfl, ⟨hL'.toTwin hidk', hm'⟩,
      show 10 * (x.ls.length - (j + 1)) + 9 < 10 * (x.ls.length - j) + 7 by omega⟩))
    sI i bi ⟨hL.toPlain, hj, hD, hI, hi, h10, hdx⟩ hm

end ConLecheX86.F2.Prove.F1.PsLines
