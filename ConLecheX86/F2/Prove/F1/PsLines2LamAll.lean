import ConLecheX86.F2.Prove.F1.PsLines2LamFld
import ConLecheX86.F2.Prove.F1.PsLines2LamEnd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem lam_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hE : GiveH R t T)
    (hmade : MadeH LG room dc x R ra t j p q T) {s : MachineData} (hL : LoopRegs LG room dc x t j p q g s) (hj : j < x.ls.length)
    (hh : (D x j).take 4 = lamHead) (hcnt0 : LoopCnt x j q g) (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__lam") s T := by
  refine lamHead_runs hk LG room dc x R ra t j p q g hgen ?_ hcnt0 hL hj hh hm
  intro g' sI bi s' hL' hw hI hcnt hdx h10 hm'
  have hF : Ln LG room dc x t j p q g' (ConLecheX86.Prove.F1.PsLines.lamPre sI bi) s' := ⟨hL', hj, hw, ConLecheX86.Prove.F1.PsLines.nlf_lamPre_lb hI.2.1 bi, h10, hcnt⟩
  exact lamFld_runs hk (HdLam p) LG room dc x R ra t j p q g' hgen
    (lamTy_runs hk (HdLam p) LG room dc x R ra t j p q g' hgen (lamEnd_runs hk LG hLG room dc hV hmk x R ra t j p q hE hmade))
    hF ⟨sI, rfl, hI⟩ hdx hm'

end ConLecheX86.F2.Prove.F1.PsLines2
