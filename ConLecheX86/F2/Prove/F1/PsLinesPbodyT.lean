import ConLecheX86.F2.Prove.F1.PsLinesPbody
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F1.PsLinesPi
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPbodyJoinT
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

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
variable {V : Tables2} {W : RestView} [XHost]

/-- **The region at `ps_lines__pbody` at the twin `psLinesCT`**, with `pa_pi`'s twin contract `applyCT`. -/
theorem r_pbodyT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 V)
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (bi : BinderInfoRec) :
    (cutsT room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t) (.pbody j p q bi) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hD, hdx⟩ := hpre
  have hidk := hL.idk
  exact pbody_runsT hk room dc hpf hV hmkp x R ra t j p q
    (T := (cutsT room dc x R ra t).Tgt ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t)
      ((cutsT room dc x R ra t).meas (.pbody j p q bi) s))
    hidk
    (fun s' hL' hm' => Runs.done (Or.inr ⟨.gen j p q, rfl, ⟨⟨hL'.toTwin hidk, hj⟩, hm'⟩,
      show 10 * (x.ls.length - j) + 6 < 10 * (x.ls.length - j) + 7 by omega⟩))
    (fun a st hg hm' => Runs.done (Or.inl (ps_endT rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hg hm')))
    (fun p' q' s' hL' hidk' hm' => Runs.done (Or.inr ⟨.next (j + 1) p' q', rfl, ⟨hL'.toTwin hidk', hm'⟩,
      show 10 * (x.ls.length - (j + 1)) + 9 < 10 * (x.ls.length - j) + 7 by omega⟩))
    bi ⟨hL.toPlain, hj, hD, hdx⟩ hm

end ConLecheX86.F2.Prove.F1.PsLines
