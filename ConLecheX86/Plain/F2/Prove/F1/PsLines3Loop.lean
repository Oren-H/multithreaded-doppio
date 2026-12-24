import ConLecheX86.Plain.F2.Prove.F1.PsLines2Loop
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Entry
import ConLecheX86.Plain.F2.Prove.F1.PsLines3View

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

/-- The loop's words forgotten: 152 bytes of anything. -/
theorem lpInv_raw (S : BitVec 64) : LpInv S ⊢ memRegion (S + 2425088#64) 152 := by
  refine sepExists_elim fun w => sepExists_elim fun v => pure_elim fun _ => ?_
  unfold LpWords
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  rw [lpRaw_split]
  exact (sepConj_mono (pts4 _ _) (sepConj_mono (entails_refl _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))))))))))))))))

/-- The loops' words and tables forgotten: what stands between two calls. -/
theorem lpFr_raw (S : BitVec 64) : LpInv S ∗ KtCells S ⊢ RdLoop S := by
  unfold RdLoop
  exact entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono (kt_raw S) (lpInv_raw S))

/-- An image over the view with the loop's words read over the view without. -/
def dnLoop {W : RestView} (q : PImg V (withTab (withLoop W))) : PImg V (withTab W) := ⟨q.img, q.vi, q.ids, q.wi⟩

/-- The other way. -/
def upLoop {W : RestView} (q : PImg V (withTab W)) : PImg V (withTab (withLoop W)) := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem PCells_loop {W : RestView} (B S : BitVec 64) (q : PImg V (withTab (withLoop W))) :
    PCells V (withTab (withLoop W)) B S q = (PCells V (withTab W) B S (dnLoop q) ∗ RdLoop S) := by
  rw [PCells_withMem, PCells_withTab, sepConj_assoc]; rfl

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
