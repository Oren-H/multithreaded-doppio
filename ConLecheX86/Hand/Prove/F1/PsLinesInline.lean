import ConLecheX86.Hand.Prove.F1.PsLinesInlineJoin
import ConLecheX86.Hand.Prove.F1.PsLinesInlineLeaf
import ConLecheX86.Hand.Prove.F1.PsLinesInlineFn
import ConLecheX86.Hand.Prove.F1.PsLinesInlineIx

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.Hand.Prove.F1.PsLinesInline
open ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D)
open ConLecheX86.Prove.F1.PsLines (appHead)

variable {V : Tables2} {W : RestView} [XHost]

/-- Every region of the application path's cut table. -/
theorem regions {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hpf : ConLecheX86.Prove.F1.PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (hend : EndH R t T)
    (haj : AjH room dc x R ra t j p q T) :
    ∀ i, (acuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) i
  | .app => PsLinesInlineJoin.r_app hk room dc x R ra t j p q hgen
  | .z1 => PsLinesInlineLeaf.r_z1 hk room dc x R ra t j p q (hend := hend)
  | .d1 => PsLinesInlineLeaf.r_d1 hk room dc x R ra t j p q (hend := hend)
  | .l1 => PsLinesInlineLeaf.r_l1 hk room dc x R ra t j p q (hend := hend)
  | .t1 => PsLinesInlineLeaf.r_t1 hk room dc x R ra t j p q (hend := hend)
  | .r1 => PsLinesInlineJoin.r_r1 hk room dc x R ra t j p q hgen
  | .s1 n1 v1 => PsLinesInlineFn.r_s1 hk room dc x R ra t j p q hgen n1 v1
  | .fm n1 v1 => PsLinesInlineFn.r_fm hk room dc x R ra t j p q hend n1 v1
  | .fj n1 v1 => PsLinesInlineIx.r_fj hk room dc x R ra t j p q hgen n1 v1
  | .fs n1 v1 n2 v2 => PsLinesInlineIx.r_fs hk room dc x R ra t j p q hgen haj n1 v1 n2 v2
  | .am n1 v1 n2 v2 => PsLinesInlineIx.r_am hk room dc x R ra t j p q haj n1 v1 n2 v2
  | .ap n1 v1 n2 v2 => PsLinesInlineIx.r_ap hk room dc hpf x R ra t j p q hend haj n1 v1 n2 v2

/-- **From the head of an application line every run reaches `T`.** -/
theorem app_runs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hpf : ConLecheX86.Prove.F1.PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (hend : EndH R t T)
    (haj : AjH room dc x R ra t j p q T) {s : MachineData} (hL : LoopRegs room dc x t j p q s)
    (hj : j < x.ls.length) (hh : (D x j).take 8 = appHead)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__app") s T :=
  runs_trans ((acuts room dc x R ra t j p q).runs_label
    (regions hk room dc hpf x R ra t j p q hgen hend haj) .app rfl ⟨hL, hj, hh⟩ hm) fun _ h => h

end ConLecheX86.Hand.Prove.F1.PsLinesInline
