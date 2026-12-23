import ConLecheX86.FlushCone.Prove.Cap16.RehashCells
import ConLecheX86.FlushCone.Prove.Cap16.RehashInv

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16

/-- An empty hot table's occupancy is zero. -/
theorem occ_clearHot (t : HotImg) : (clearHot t).occ = 0 := by
  have hnil : ((List.range (clearHot t).n).filter (fun i => (clearHot t).slot i != 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    simp only [clearHot_slot t i, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true]
  simp only [HotImg.occ, hnil, List.length_nil]

/-- An empty T_GEN's occupancy is zero. -/
theorem occ_clearGen (t : GenImg) : (clearGen t).occ = 0 := by
  have hnil : ((List.range (clearGen t).n).filter (fun i => (clearGen t).slot i != 0#64)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    simp only [clearGen_slot t i, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true]
  simp only [GenImg.occ, hnil, List.length_nil]

/-- The image after the three hot tables are zeroed (the arena is not touched by the calls). -/
def clearImg (img : StoreImg) : StoreImg :=
  { img with tapp := clearHot img.tapp, tlam := clearHot img.tlam, tpi := clearHot img.tpi }

@[simp] theorem clearImg_ws (img : StoreImg) : (clearImg img).ws = img.ws := rfl
@[simp] theorem clearImg_top (img : StoreImg) : (clearImg img).top = img.top := rfl
@[simp] theorem clearImg_limit (img : StoreImg) : (clearImg img).limit = img.limit := rfl

end ConLecheX86.Prove.Cap16
