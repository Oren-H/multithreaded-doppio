import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Store.PadKeep2
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Compose.Bridge.B11Makers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.B11 (meets_any)

namespace ConLecheX86.F2.Compose.Bridge.B11

variable [XHost]

/-- **`st_mk_nstr`** in the tables form, at every reservation. -/
theorem mkNStrVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkNStrVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC)
    (fun t => .n (.str t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (fun _ _ _ _ _ _ hok e hg hp => Store.PadsOK2.intern2_ok hok e hg hp)
    (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_llist`** in the tables form, for every list of level handles, at every reservation. -/
theorem mkLListVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 e) {d : Nat} :
    ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets d e := by
  intro hs
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkLList.mkLListC) (fun _ => .ls (hs.map (·.toNat)))
    (fun st img g _ => ⟨st, img, g, hs⟩)
    (fun _ img _ _ => placeU img.top (.ls (hs.map (·.toNat))))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact GenMake.of_internC2 hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_assoc]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg, he⟩
  · intro _ _ _ _ _; exact entails_refl _
  · intro st img t s st' img' hok hm hg hpad
    exact Store.PadsOK2.internC2_ok hok rfl hm hg hpad

end ConLecheX86.F2.Compose.Bridge.B11
