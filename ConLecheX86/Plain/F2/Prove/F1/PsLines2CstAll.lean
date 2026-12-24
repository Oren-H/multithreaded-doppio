import ConLecheX86.Plain.F2.Prove.F1.PsLines2CstName
import ConLecheX86.Plain.F2.Prove.F1.PsLines2CstEnd

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]
/-- **A constant line whole**, given the contracts of the two makers it calls: `st_mk_llist` and `st_mk_const` (this one with T_APP's room
kept, for the line counter). -/
theorem cst_runs {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
    {T : MachineState → Prop} (hgen : GenH lgList room dc x R ra t j p q T) (hE : EndC R t T) (hmade : MadeC room dc x R ra t j p q T)
    {g : Rd} {s : MachineData} (hL : LoopRegs lgList room dc x t j p q g s) (hj : j < x.ls.length) (hh : (D x j).take 8 = cstHead)
    (hcnt : LoopCnt x j q g) (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__cst") s T := by
  have hR : ∀ i, (ccuts room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .cst => cr_cst hk room dc x R ra t j p q g hgen
    | .nval => cr_nval hk room dc x R ra t j p q g hgen
    | .hit J sN sU n us l => cr_hit hk room dc x R ra t j p q g hgen J sN sU n us l
    | .miss J sN n => cr_miss hk room dc x R ra t j p q g J sN n
    | .next J sN sU n us ws => cr_next hk room dc x R ra t j p q g hgen J sN sU n us ws
    | .lval J sN sU n us ws => cr_lval hk room dc x R ra t j p q g hgen J sN sU n us ws
    | .lend J sN sU n us ws => cr_lend hk room dc x R ra t j p q g hll hgen hE J sN sU n us ws
    | .mk g1 n us l st1 img1 vi1 => cr_mk hk room dc x R ra t j p q g hD hmc hmade hE g1 n us l st1 img1 vi1
  exact runs_trans ((ccuts room dc x R ra t j p q g).runs_label hR .cst rfl ⟨hL, hj, hh, hcnt⟩ hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
