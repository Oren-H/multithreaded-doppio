import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenByteMakersVC
import ConLecheX86.F2.Prove.Store.GenMkByteLit2
import ConLecheX86.F2.Store.PadKeep2
import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.B11 (meets_any)

namespace ConLecheX86.F2.Compose.Bridge.B11

/-- A fixed make (`intern2`) with the pad fact at the placement has it at the returned handle: a hit returns a live
handle below the old top (`Pad02` asks nothing there), a miss returns the placement. -/
theorem pad02_at_handle {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hi : st.intern2 v = some (h, st')) (hp : Pad02 img img' (placeU img.top v)) : Pad02 img img' h := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hx, -⟩ | ⟨-, -, -, rfl, -⟩
  · intro hlt
    exfalso
    obtain ⟨ent, hent, -⟩ := node?_eq_some ((hok.wf2.toWF.index _ _).mp hx)
    have hlt' := lt_top_of_nodes hok.wf2.toWF hent
    rw [hok.top] at hlt
    exact Nat.lt_asymm hlt hlt'
  · rw [← hok.top]; exact hp

/-- The node of a byte string is in the generation. -/
theorem inGen_bytesNode (b : ByteArray) : inGen (bytesNode b) = true := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

/-- The node of a byte string is a chunk node. -/
theorem genVar_bytesNode (b : ByteArray) : genVar (bytesNode b) = true := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

variable [XHost]

/-- **`st_mk_natlit`** in the tables form, at every reservation and every literal word `lr`. -/
theorem mkNatLitVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 e) {d : Nat} (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkNatLitVC V lr).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC)
    (fun t => .e (.natLit t.regs.rdi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, lr⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact GenMake.of_internC2 hi
  · intro _; exact gen_inGen_of_natLit _
  · intro _ _ _ _; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; exact entails_refl _
  · intro st img t s st' img' hok hm hg hpad
    rw [Store.mkNatLitC2_small (BitVec.isLt _)] at hm
    exact Store.PadsOK2.intern2_ok hok hm hg hpad

/-- **`st_mk_strlit`** in the tables form, at every reservation and every literal word `lr`. -/
theorem mkStrLitVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 e) {d : Nat} (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkStrLitVC V lr).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC)
    (fun t => .e (.strLit t.regs.rdi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, lr⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; exact entails_refl _
  · intro st img t s st' img' hok hm hg hpad
    exact Store.PadsOK2.intern2_ok hok hm hg hpad

/-- **`st_mk_bignat`** in the tables form, at every reservation, literal word `lr` and limb list `ls`. -/
theorem mkBigNatVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 e) {d : Nat}
    (lr : BitVec 64) (ls : List (BitVec 64)) : (ConLecheX86.F2.Prove.Store.mkBigNatVC V lr ls).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC)
    (fun _ => .e (.natLit (limbVal ls)))
    (fun st img g _ => ⟨st, img, g, ls, lr⟩)
    (fun _ img _ _ => placeU img.top (.e (.natLit (limbVal ls))))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact GenMake.of_internC2 hi
  · intro _; exact gen_inGen_of_natLit _
  · intro _ _ _ _; exact X86WP.Heap.Entails.of_eq (sepConj_assoc _ _ _).symm
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg, he⟩
  · intro _ _ _ _ _; exact X86WP.Heap.Entails.of_eq (sepConj_assoc _ _ _)
  · intro st img t s st' img' hok hm hg hpad
    refine Store.PadsOK2.internC2 hok hm hg (fun _ => hpad) (fun hf => ?_)
    have hc : (Node.e (.natLit (limbVal ls))).chunk2 = false := by rw [← Store.genVar_eq_chunk2]; exact hf
    have hi : st.intern2 (.e (.natLit (limbVal ls))) = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← Store.internC2_fixed hc]; exact hm
    exact pad02_at_handle hok hi hpad

/-- **`st_intern_str`** in the tables form, at every reservation and string `x`. -/
theorem internStrVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 e)
    {d : Nat} (x : String) : (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.InternStr.internStrC)
    (fun _ => .s x)
    (fun st img g _ => ⟨st, img, g, x, (utf8Bytes x).map UInt8.toBitVec⟩)
    (fun _ img _ _ => placeU img.top (.s x))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact GenMake.of_internC2 hi
  · intro _; rfl
  · intro _ _ _ _; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, rfl, hn⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg, he⟩
  · intro _ _ _ _ _; exact entails_refl _
  · intro st img t s st' img' hok hm hg hpad
    exact Store.PadsOK2.internC2_ok hok rfl hm hg hpad

/-- **`st_mk_bytelit`** in the tables form, at every reservation and every literal word `lr`. -/
theorem mkByteLitVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 e) {d : Nat} (lr : BitVec 64) :
    (ConLecheX86.F2.Prove.Store.mkByteLitVC V lr).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC)
    (fun t => .e (.strLit (t.regs.rdi.toBitVec.toNat + byteMark)))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, lr⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; exact entails_refl _
  · intro st img t s st' img' hok hm hg hpad
    exact Store.PadsOK2.intern2_ok hok hm hg hpad

/-- **`st_intern_str`** on any byte string `b` in the tables form, at every reservation. -/
theorem internBytesVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 e)
    {d : Nat} (b : ByteArray) : (ConLecheX86.F2.Prove.Store.internBytesVC V b).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.InternBytes.internBytesC)
    (fun _ => bytesNode b)
    (fun st img g _ => ⟨st, img, g, b, b.data.toList.map UInt8.toBitVec⟩)
    (fun _ img _ _ => placeU img.top (bytesNode b))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) ?_ (meets_any h d)
  · intro _ _ _ _ hi; exact GenMake.of_internC2 hi
  · intro _; exact inGen_bytesNode b
  · intro _ _ _ _; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, rfl, hn⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg, he⟩
  · intro _ _ _ _ _; exact entails_refl _
  · intro st img t s st' img' hok hm hg hpad
    exact Store.PadsOK2.internC2_ok hok (genVar_bytesNode b) hm hg hpad

end ConLecheX86.F2.Compose.Bridge.B11
