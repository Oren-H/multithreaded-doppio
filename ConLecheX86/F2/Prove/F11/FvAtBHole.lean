import ConLecheX86.F2.Prove.F11.FvAtBBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Prove.F11.RfvBCode
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.FvAtMBase

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
namespace ConLecheX86.F2.Prove.F11.RfvB.FvAtM

open ConLecheX86.F2.Prove.F11.Rfv.FvAtM (HoleCells any_of callD_of_sat hole_close hole_open wpS_open3)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_hole {k : Nat} (hk : XInfixAt fvCode k) (V : Tables2) (dm dd : Nat)
    (hh : (holeC V dm dd).Meets dd (Kraken.Labels.label! "ib_nest_hole_img_b")) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (N : Nat)
    (hF : x.F = .holeImg ctx prog N) :
    (cuts V dm dd x R ra t).Region ((fvAtC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, ⟨hent, hi32⟩, hacc, hstk, hd64⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hsA, hvA, hr56, hw532, hr928, hwA⟩ := hacc
  refine wpS_open3 (rc_open hF (hole_open _ ctx prog N)) fun w hw => ?_
  obtain ⟨a1, a2, a3, a4⟩ := w
  obtain ⟨h3, hrd⟩ := hw
  simp only [HoleCells]
  rw [← h14, ← h15, ← hbx]
  rw [← hbx] at hrd
  have hret := StackOK.ret hstk hd64
  simp only [WalkCells]
  have hl5 : [0#64, a1, a2, a3, a4].length = 5 := rfl
  have hcl := rc_close (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec) (img := x.img) (vi := x.vi)
    (ws := x.ws) hF (hole_close (ctx := ctx) (prog := prog) (w := ⟨a1, a2, a3, a4⟩) ⟨h3, hrd⟩)
  have hsav : Kraken.X64.SysV.SavedRegs t s := ⟨hbx, hbp, h12, h13, h14, h15⟩
  xrun hk
  all_goals first | (exfalso; simp (config := {decide := true}) only [List.getD_cons_zero] at *; done) | skip
  · xend
    exact fv_exh (dm := dm) (dd := dd) h14 h15 hdf hkept (any_of (by xent) hm)
  ·
    refine exit_runs (fun m hm => ?_)
    refine Contract.Meets.use hh (x := x) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine callD_of_sat (by lia) hal hdf ?_
      exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hcl))) hm
    · exact ⟨hent, hi32, ctx, prog, N, hF⟩
    · exact ⟨hsA, hvA, hr56, hw532, hr928, hwA⟩
    · exact hstk
    · intro st hst
      exact Eventually.done _ (Or.inl (hole_out hF hsp hsav hkept hdi hst))

end ConLecheX86.F2.Prove.F11.RfvB.FvAtM
