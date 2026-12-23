import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.TstrCopy2
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Flush.Interns2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Model2.RepairC2Back
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86 ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoTstr

open ConLecheX86.Prove.Cap16 (KeepsBelow)
open ConLecheX86.F2.Prove.Cap16 (Promoted PackedKeep)

/-! ## Part 2a.1. The model: a string re-interned is a promotion -/

/-- The STRING node of a byte string has one of the two forms, whichever node it is said to be. -/
theorem bytesNode_form {b : ByteArray} {w : Node} (h : bytesNode b = w) : (∃ x, w = .s x) ∨ ∃ c, w = .bs c := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨x, -, e⟩ | ⟨-, e⟩
  · exact .inl ⟨x, h ▸ e⟩
  · exact .inr ⟨b, h ▸ e⟩

/-- A node of tag 28 of a well-formed store is the STRING node of its bytes. -/
theorem str_of_tag {st : Store} {h : Handle} {v : Node} (hwf : st.WF) (hn : st.node? h = some v)
    (ht : tagOf v = 28) : ∃ b, v = bytesNode b := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|x|b)
  case s => exact ⟨x.toUTF8, (ConLecheX86.Link.bytesNode_toUTF8 x).symm⟩
  case bs =>
    have hv : st.viewB? h = some b := by unfold Store.viewB?; rw [hn]
    exact ⟨b, Option.some.inj (hn.symm.trans (ConLecheX86.Link.node?_of_viewB hwf hv))⟩
  all_goals simp_all [tagOf]

/-- Two STRING nodes of the same bytes denote the same thing in every reading. -/
theorem str_agree {st st' : Store} {h h' : Handle} {b : ByteArray}
    (hn : st.node? h = some (bytesNode b)) (hn' : st'.node? h' = some (bytesNode b)) :
    ConLecheX86.Cap16.denoteAgree st st' h h' := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨x, -, e⟩ | ⟨-, e⟩ <;> rw [e] at hn hn' <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (unfold Store.decodeE; simp only [Store.viewE?, hn, hn']; done)
    | (unfold Store.decodeL; simp only [Store.viewL?, hn, hn']; done)
    | (unfold Store.decodeLs; simp only [Store.viewLs?, hn, hn']; done)
    | (unfold Store.decodeN; simp only [Store.viewN?, hn, hn']; done)
    | (unfold Store.decodeS; simp only [Store.viewS?, hn, hn']; done)
    | (unfold Store.decodeB; simp only [Store.viewB?, hn, hn']; done)

theorem promoted_internB {src st st' : Store} {sb h h' : Handle} {b : ByteArray} (hwf : st.WF2)
    (hn : src.node? h = some (bytesNode b))
    (hi : st.internBC2 b = some (h', st')) : Promoted src st st' sb h h' := by
  obtain ⟨hwf', hX, hN, -⟩ := Store.internC2_spec_WF2 (v := bytesNode b) hwf (ConLecheX86.Link.kidsOK_bytes st b) hi
  refine { wf := hwf', ext := hX, keeps := ?_,
           packed := fun hp => Store.TiledS2.of_internC2_below (Store.WF2.nodesBelow2 hwf) hi hp,
           grows := ConLecheX86.Link.Kept.intern_growsC2 (v := bytesNode b) hwf.toWF (ConLecheX86.Link.kidsOK_bytes st b) hi,
           live := ?_, agree := str_agree hn hN }
  · intro g _ hg
    have hne : ¬ placeU st.top (bytesNode b) = g := by
      intro he
      have h1 : st.top ≤ g := he ▸ top_le_place st.top (bytesNode b)
      exact Nat.not_le.mpr hg h1
    rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · rfl
    · rfl
    · rw [ConLecheX86.Link.addNode2_nodes, if_neg hne]
  · obtain ⟨ent, he, -⟩ := node?_eq_some hN
    exact hwf'.toWF.lt_top he

/-! ## Part 2a.2. The arena: where a string keeps its bytes, in units -/

theorem bytesLE_lt : ∀ c : List UInt8, bytesLE c < 256 ^ c.length
  | [] => by simp [bytesLE]
  | b :: c => by
    have ih := bytesLE_lt c
    have hb := b.toNat_lt
    simp only [bytesLE, List.length_cons, Nat.pow_succ]
    omega

theorem bytesLE_div : ∀ (c : List UInt8) (o : Nat) (ho : o < c.length),
    bytesLE c / 256 ^ o % 256 = (c[o]'ho).toNat
  | b :: c, 0, _ => by
    have hb := b.toNat_lt
    simp only [bytesLE, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    omega
  | b :: c, o + 1, ho => by
    have ih := bytesLE_div c o (by simp only [List.length_cons] at ho; omega)
    have hb := b.toNat_lt
    simp only [bytesLE, List.getElem_cons_succ]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ o) 256, ← Nat.div_div_eq_div_mul,
      show (b.toNat + 256 * bytesLE c) / 256 = bytesLE c by omega]
    exact ih

/-- Byte `o` of the word that packs at most eight bytes `c`, little-endian. -/
theorem byte_of_word (c : List UInt8) (hc : c.length ≤ 8) (o : Nat) (ho : o < c.length) :
    (BitVec.ofNat 64 (bytesLE c) >>> (8 * o)).setWidth 8 = (c[o]'ho).toBitVec := by
  have hlt : bytesLE c < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (bytesLE_lt c) (by
      calc 256 ^ c.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) hc
        _ = 2 ^ 64 := rfl)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, show 2 ^ (8 * o) = 256 ^ o by rw [Nat.pow_mul]]
  exact bytesLE_div c o ho

/-- A STRING node's footprint in units: twice its word count (it is not a 12-byte node). -/
theorem units_bytes (b : ByteArray) : (bytesNode b).units = 2 * (2 + (b.size + 7) / 8) := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨x, rfl, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
    simp [Node.units, Node.small, Node.words]

/-- What the arena says of a STRING node's fields, on its bytes. -/
theorem fields_bytes {us : List (BitVec 32)} {h : Nat} {b : ByteArray} (hf : FieldsOK2 us h (bytesNode b)) :
    u64At us (h + 2) = BitVec.ofNat 64 b.size ∧ ∀ j, j < (b.size + 7) / 8 →
      u64At us (h + 4 + 2 * j) = BitVec.ofNat 64 (bytesLE ((b.data.toList.drop (8 * j)).take 8)) := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨x, rfl, e⟩ | ⟨-, e⟩ <;> rw [e] at hf
  · rw [← GenVar.byteArray_toList]; exact hf
  · rw [← GenVar.byteArray_toList]; exact hf

/-- **The units of a string in an arena unit list `us`** that places the store's nodes (`ArenaOK2`; for a node of
the read store, the joined list `img.us ++ sus` of `ScratchOK`): the 64-bit word at units `h + 2`, `h + 3` is the
byte length, the node's units lie inside the list, and the word at units `h + 4 + 2 j`, `h + 5 + 2 j` packs the
bytes `8j .. 8j + 7`. -/
theorem str_words {st : Store} {us : List (BitVec 32)} {h : Nat} {b : ByteArray} (hwf : st.WF2)
    (har : ArenaOK2 st us) (hn : st.node? h = some (bytesNode b)) :
    u64At us (h + 2) = BitVec.ofNat 64 b.data.toList.length ∧
    h + 4 + 2 * ((b.data.toList.length + 7) / 8) ≤ us.length ∧ us.length ≤ 2 ^ 32 ∧ 2 ≤ h ∧
    h + 4 + 2 * ((b.data.toList.length + 7) / 8) ≤ st.top ∧
    (∀ j, j < (b.data.toList.length + 7) / 8 →
      u64At us (h + 4 + 2 * j) = BitVec.ofNat 64 (bytesLE ((b.data.toList.drop (8 * j)).take 8))) := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hspan := hwf.span _ ent hent
  have htop := hwf.toWF.top_le
  have hcap := hwf.toWF.cap_le
  have hlen := har.len
  have hf := (har.node h ent hent).2
  rw [hev] at hspan hf
  rw [units_bytes] at hspan
  obtain ⟨hs1, hs2⟩ := hspan
  replace hs2 : h + 2 * (2 + (b.size + 7) / 8) ≤ st.top := hs2
  replace htop : st.top ≤ st.cap := htop
  replace hcap : st.cap ≤ 2 ^ 32 := hcap
  replace hlen : us.length = st.cap := hlen
  obtain ⟨hw1, hws⟩ := fields_bytes hf
  have hsz : b.data.toList.length = b.size := Array.length_toList
  rw [hsz]
  exact ⟨hw1, by omega, by omega, hs1, by omega, hws⟩

/-- **Byte `b` of the 64-bit word at unit `J` is byte `b % 4` of unit `J + b / 4`** (`b < 8`; little-endian, the
low unit first: `u64At`). -/
theorem unit_byte (us : List (BitVec 32)) (J : Nat) {b : Nat} (hb : b < 8) :
    (us.getD (J + b / 4) 0#32 >>> (8 * (b % 4))).setWidth 8 = (u64At us J >>> (8 * b)).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    toNat_u64AtU, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h0 := (us.getD J 0).isLt
  have h1 := (us.getD (J + 1) 0).isLt
  have e0 : (us.getD J 0#32).toNat = (us.getD J 0).toNat := rfl
  have e1 : (us.getD (J + 1) 0#32).toNat = (us.getD (J + 1) 0).toNat := rfl
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.add_zero] at h0 h1 ⊢ <;> omega

/-- **Byte `i` of a string in the arena**, at the unit and byte the text reads it from (`16(%r15,%rbx,4)` + `i`):
byte `i % 4` of unit `h + 4 + i / 4`. -/
theorem str_byte {st : Store} {us : List (BitVec 32)} {h : Nat} {b : ByteArray} (hwf : st.WF2)
    (har : ArenaOK2 st us) (hn : st.node? h = some (bytesNode b)) (i : Nat) (hi : i < b.data.toList.length) :
    (us.getD (h + 4 + i / 4) 0#32 >>> (8 * (i % 4))).setWidth 8 =
      wordOfBytes .W8 (List.take 1 (List.drop i (b.data.toList.map UInt8.toBitVec))) := by
  obtain ⟨-, -, -, -, -, hws⟩ := str_words hwf har hn
  have hj : i / 8 < (b.data.toList.length + 7) / 8 := by omega
  have hc : ((b.data.toList.drop (8 * (i / 8))).take 8).length ≤ 8 := by
    simp only [List.length_take]; omega
  have ho : i % 8 < ((b.data.toList.drop (8 * (i / 8))).take 8).length := by
    simp only [List.length_take, List.length_drop]; omega
  have e : h + 4 + i / 4 = (h + 4 + 2 * (i / 8)) + (i % 8) / 4 := by omega
  have e2 : i % 4 = (i % 8) % 4 := by omega
  rw [e, e2, unit_byte us _ (Nat.mod_lt i (by omega)), hws _ hj, byte_of_word _ hc _ ho,
    ConLecheX86.Prove.F1.take1_of_lt (by simpa using hi), TstrCopy.wob8_c]
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
  congr 2
  omega

end ConLecheX86.F2.Prove.Cap16.GoTstr
