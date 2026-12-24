import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamFld
import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamEnd

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem lam_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V (withTab W)) (tk : Nat) (htk : tk ≤ 20) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hE : GiveH R t T)
    (hmade : MadeH LG room dc x R ra t j p q T) {s : MachineData} (hF0 : Ln LG room dc x t j p q g ConLecheX86.Prove.F1.Canon.kLam0 s tk)
    (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__lam_old") s T := by
  have hj := hF0.lt
  refine lamHead_runs hk LG room dc x tk R ra t j p q g hgen ?_ ⟨hF0.regs, hF0.lt, hF0.win, hF0.r10, hF0.cnt⟩ hm
  intro g' sI bi s' hL' hw hI hcnt hdx h10 hm'
  have hF : Ln LG room dc x t j p q g' (ConLecheX86.Prove.F1.PsLines.lamPre sI bi) s' tk := ⟨hL', hj, hw, ConLecheX86.Prove.F1.PsLines.nlf_lamPre_lb hI.2.1 bi, h10, hcnt⟩
  exact lamFld_runs hk (HdLam p) LG room dc x tk R ra t j p q g' hgen
    (lamTy_runs hk (HdLam p) LG room dc x tk R ra t j p q g' hgen (lamEnd_runs hk LG hLG room dc hV hmk x tk htk R ra t j p q hE hmade))
    hF ⟨sI, rfl, hI⟩ hdx hm'

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
