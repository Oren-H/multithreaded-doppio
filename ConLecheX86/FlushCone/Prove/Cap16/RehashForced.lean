import ConLecheX86.FlushCone.Prove.Cap16.RehashWord

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.Cap16

variable [XHost]

/-! ## The forced forms of the four word lemmas, beside the licence forms -/

omit [XHost] in
/-- Everything but the caller's frame dropped into `anyHeap`, for a give-up exit. -/
theorem cr_any {Q R : SepProp} : (Q ∗ R) ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
/-- A node whose tag is at most 11 is an expression node, and every expression node has three words or more
(`Node.words`), so the dispatch may read its cache word `h + 2`. -/
theorem words_of_tag_expr {v : Node} (h2 : tagOf v ≤ 11) : 3 ≤ v.words := by
  cases v with
  | e e => cases e <;> simp only [Node.words] <;> first | omega | (split <;> omega)
  | l l => cases l <;> simp only [tagOf] at h2 <;> omega
  | ls us => simp only [tagOf] at h2; omega
  | n n => cases n <;> simp only [tagOf] at h2 <;> omega
  | s y => simp only [tagOf] at h2; omega
  | bs y => simp only [tagOf] at h2; omega

omit [XHost] in
/-- A chunk of T_GEN whose tag is at most 11 is a big literal, whose key words start after its three node words
(`genOff` = 3): a level list and a string have tags 21 and 28. -/
theorem genOff_of_tag_expr {v : Node} (h2 : tagOf v ≤ 11) (hg : genVar v = true) : genOff v = 3 := by
  cases v with
  | e e => cases e <;> simp_all [genVar, genOff]
  | l l => cases l <;> simp only [tagOf] at h2 <;> omega
  | ls us => simp only [tagOf] at h2; omega
  | n n => cases n <;> simp only [tagOf] at h2 <;> omega
  | s y => simp only [tagOf] at h2; omega
  | bs y => simp only [tagOf] at h2; omega

omit [XHost] in
/-- A const node (tag 4): FIXED shape, no third key word, four words. -/
theorem const_facts {v : Node} (h : tagOf v = 4) :
    genFixed v = true ∧ genW3 v = 0#64 ∧ v.words = 4 := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h <;> first | omega | exact ⟨rfl, rfl, rfl⟩
  | l l => cases l <;> simp only [tagOf] at h <;> omega
  | ls us => simp only [tagOf] at h; omega
  | n n => cases n <;> simp only [tagOf] at h <;> omega
  | s y => simp only [tagOf] at h; omega
  | bs y => simp only [tagOf] at h; omega

omit [XHost] in
/-- A tag held in a full register, as the dispatch compares it in `%ecx` (32 bits). -/
theorem tag32' {w : BitVec 64} {ta : Nat} (hw : w.toNat = ta) (hlt : ta < 256) :
    (BitVec.setWidth 32 w).toNat = ta := by
  simp only [BitVec.toNat_setWidth]
  omega

omit [XHost] in
/-- A level node (tags 16 to 20) has three words, so the dispatch may read its cache word `h + 2`. -/
theorem words_of_tag_level {v : Node} (h1 : 16 ≤ tagOf v) (h2 : tagOf v ≤ 20) : 3 ≤ v.words := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h1 <;> omega
  | l l => cases l <;> simp only [Node.words] <;> omega
  | ls us => simp only [tagOf] at h2; omega
  | n n => cases n <;> simp only [tagOf] at h2 <;> omega
  | s y => simp only [tagOf] at h2; omega
  | bs y => simp only [tagOf] at h2; omega

omit [XHost] in
/-- A level node (tags 16 to 20) is no chunk of T_GEN (`genVar` holds of a level list, a string and a big
literal only) and no name node. -/
theorem level_not_var_name {v : Node} (h1 : 16 ≤ tagOf v) (h2 : tagOf v ≤ 20) :
    genVar v = false ∧ ∀ nm : NodeN, v ≠ .n nm := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h1 <;> omega
  | l l => exact ⟨by cases l <;> rfl, fun nm h => by cases h⟩
  | ls us => simp only [tagOf] at h2; omega
  | n n => cases n <;> simp only [tagOf] at h2 <;> omega
  | s y => simp only [tagOf] at h2; omega
  | bs y => simp only [tagOf] at h2; omega
