import ConLecheX86.F2.Prove.Walk.LrQtOut
import ConLecheX86.F2.Prove.Walk.LrQsKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.B.S
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem out_tail {Q : MachineData → Prop} {n : Nat} {dm dd : Nat} {x : LrArgs V Λ}
    {R : SepProp} {ra : Int64} {t : MachineData} (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) {s : MachineData}
    (hpre : ((cuts V Λ dd x R ra t).pre (.out c r)) s) {z : Program} :
    wpS (outQ ++ z) Q (fun a s' => Runs a s' ((cuts V Λ dd x R ra t).Tgt (PostL V Λ dm dd x R ra t) n)) s
      (Satisfies (frameQ t ra dd ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))) := by
  obtain ⟨⟨hsp, -, hbp, h12, h13, h14, h15, hdf, hg⟩, hax, hrun, hfix, hdr, hc⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hr13, -⟩ := id G.args
  simp only [MachineData.noMem] at hr13
  exact outQ_tail _ G.stk G.dd64 (by have := G.dd48; lia) hr13 c r hsp hbp h12 h13 h14 h15 hdf hax ⟨hrun, hfix⟩ hdr hc

/-- The way out at its label. -/
theorem r_out {k : Nat} (hk : XInfixAt SpineCode.code_inst_lr_go_s k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.out c r) := by
  xenter hk
  xstep 1
  exact out_tail G (R := R) (ra := ra) c r hpre (z := [])

end ConLecheX86.F2.Prove.Walk.Lr.B.S
