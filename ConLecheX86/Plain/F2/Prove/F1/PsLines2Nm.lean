import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmId
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmIdv
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmKnown
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmNum
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmTabStr
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmTabN
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmPvalS
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmPvalN
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmScan
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmStop
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmMkNum
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmMade

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem nm_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (hWN : NameKeep W) (room : Room) (dc : Nat)
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (hmn : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T) (hE : EndN R t T)
    (hnext : NextN LG room dc x R ra t j T) {s : MachineData} (hL : LoopRegs LG room dc x t j p q g s) (hj : j < x.ls.length)
    (hh : (D x j).take 4 = nmHead) (hcn : LoopCnt x j q g) (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__nm") s T := by
  refine runs_trans (T := fun st => Runs st.pc st.data T)
    ((ncuts LG room dc x R ra t j p q g).runs_label (fun i => ?_) .nm rfl ⟨hL, hj, hh⟩ hm) (fun _ h => h)
  cases i with
  | nm => exact nr_nm hk LG room dc x R ra t j p q g hcn hgen
  | rd => exact nr_rd hk LG room dc x R ra t j p q g hgen
  | rdv => exact nr_rdv hk LG room dc x R ra t j p q g hcn hgen
  | known g' r10 J sI => exact nr_known hk LG room dc x R ra t j p q g hgen g' r10 J sI
  | num g' r10 J sI => exact nr_num hk LG room dc x R ra t j p q g hgen g' r10 J sI
  | ival g' r10 J sI => exact nr_ival hk LG room dc x R ra t j p q g hgen g' r10 J sI
  | tab kd g' r10 J sI =>
    cases kd with
    | none => exact nr_tab_ns hk LG room dc x R ra t j p q g g' r10 J sI
    | some z => exact nr_tab_nn hk LG room dc x R ra t j p q g g' r10 J sI z
  | miss kd g' r10 J sI =>
    cases kd with
    | none => exact nr_miss_ns hk LG room dc x R ra t j p q g hgen g' r10 J sI
    | some z => exact nr_miss_nn hk LG room dc x R ra t j p q g hgen g' r10 J sI z
  | pval kd g' r10 J sI =>
    cases kd with
    | none => exact nr_pval_ns hk LG room dc x R ra t j p q g hgen g' r10 J sI
    | some z => exact nr_pval_nn hk LG room dc x R ra t j p q g hgen g' r10 J sI z
  | pre kd g' r10 J sI sP P =>
    cases kd with
    | none => exact nr_pre_ns hk LG room dc x R ra t j p q g hgen g' r10 J sI sP P
    | some z => exact nr_pre_nn hk LG room dc x R ra t j p q g hgen hE hmn g' r10 J sI sP P z
  | scan g' r10 J sI sP P m => exact nr_scan hk LG room dc x R ra t j p q g g' r10 J sI sP P m
  | strEnd g' r10 J sI sP P m n => exact nr_stop hk LG room dc x R ra t j p q g hgen hE hin hmk g' r10 J sI sP P m n
  | made g' r h st' img' vi' => exact nr_made hk LG hLG hWN room dc x R ra t j p q g hnext g' r h st' img' vi'

/-- **The region of the cut `nm`** in the loop's table. -/
theorem r_nm {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (hWN : NameKeep W) (room : Room) (dc : Nat)
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (hmn : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.nm j p q g) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  refine nm_runs hk LG hLG hWN room dc hin hmk hmn x R ra t j p q g ?_ ?_ ?_
    (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hj hh hcn hm
  · intro g' s' hL' hj' hm'
    exact Runs.done (Or.inr ⟨.gen j p q g', rfl, ⟨⟨hL', hj'⟩, hm'⟩, by show 10 * (x.ls.length - j) + 1006 < 10 * (x.ls.length - j) + 1008; omega⟩)
  · intro a s' hg hm'
    exact Runs.done (Or.inl (ps_end2 (s := t) rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hg hm'))
  · intro p' q' g' s' hL' hcn' hm'
    exact Runs.done (Or.inr ⟨.next (j + 1) p' q' g', rfl, ⟨⟨hL', hcn'⟩, hm'⟩, by
      show 10 * (x.ls.length - (j + 1)) + 1009 < 10 * (x.ls.length - j) + 1008; omega⟩)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
