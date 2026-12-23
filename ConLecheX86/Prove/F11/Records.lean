import X86WP.Heap.Store
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M4b.BlockRec

open Kraken.X64

open X86WP X86WP.Heap

namespace ConLecheX86.Prove.F11

open ConLecheX86.Model ConLecheX86.Model.Ind

/-- The 32-bit field at byte 0 of word `j` (what `movl 8j(%r), …` loads). -/
abbrev lo32 (ws : List (BitVec 64)) (j : Nat) : BitVec 32 := BitVec.setWidth 32 (ws.getD j 0#64)

/-- The 32-bit field at byte 4 of word `j` (what `movl 8j+4(%r), …` loads). -/
abbrev hi32 (ws : List (BitVec 64)) (j : Nat) : BitVec 32 := BitVec.setWidth 32 (ws.getD j 0#64 >>> 32)

/-! ## SHAPE (rows SH_*, 9 words) -/

/-- The SHAPE header's word count (`SH_BYTES` = 72). -/
def shWords : Nat := 9

/-- `SH_RECS` (word 8): the address of the RS array. -/
abbrev shRecs (hdr : List (BitVec 64)) : BitVec 64 := hdr.getD 8 0#64

/-- `SH_K` (byte 0): the member count `p.k`. -/
def ShK (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 0).toNat = p.k

/-- `SH_NC` (byte 4): the block's constructor count `p.numCtors`. -/
def ShNC (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (hi32 hdr 0).toNat = p.numCtors

/-- `SH_NR` (byte 8): the recursor count. -/
def ShNR (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 1).toNat = p.recs.length

/-- `SH_RESSORT` (byte 20): the result sort's level handle. -/
def ShResSort (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (hi32 hdr 2).toNat = p.resSort

/-- `SH_BITS` bit 0 (`SHB_LARGE`, byte 24): `p.large`. -/
def ShLarge (p : BlockShape) (hdr : List (BitVec 64)) : Prop :=
  (lo32 hdr 3).getLsbD 0 = p.large

/-! ## RS (rows RS_*, 6 words per recursor, in the stream's order) -/

/-- `RS_TGT` (byte 16 of entry `j`): the member the recursor's major names (`k` = none). -/
def RsTgt (p : BlockShape) (rs : List (BitVec 64)) : Prop :=
  rs.length = 6 * p.recs.length ∧
    ∀ j (hj : j < p.recs.length), (lo32 rs (6 * j + 2)).toNat = (p.recs[j]).tgt

/-! ## Word-list helpers -/

theorem wordsRO_split (a : BitVec 64) (ws : List (BitVec 64)) (n : Nat) :
    (a ↦₆₄ᵣ* ws) = (a ↦₆₄ᵣ* ws.take n) ∗ ((a + BitVec.ofNat 64 (8 * (ws.take n).length)) ↦₆₄ᵣ* ws.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ws]
  exact WordList.wordsRO_append a _ _

/-- The words before `6 j` and the words from `6 j` on, at the `j`-th 48-byte entry, are the whole list. -/
theorem rs_join (b : BitVec 64) (rs : List (BitVec 64)) (j : Nat) (h : 6 * j ≤ rs.length) :
    ((b ↦₆₄ᵣ* rs.take (6 * j)) ∗ ((b + BitVec.ofNat 64 (48 * j)) ↦₆₄ᵣ* rs.drop (6 * j))) = (b ↦₆₄ᵣ* rs) := by
  rw [wordsRO_split b rs (6 * j), List.length_take, Nat.min_eq_left h, show 8 * (6 * j) = 48 * j by omega]

/-- One 48-byte entry moves from the rest to the done part. -/
theorem rs_step (b : BitVec 64) (rs : List (BitVec 64)) (j : Nat) (h : 6 * j + 6 ≤ rs.length) :
    ((b ↦₆₄ᵣ* rs.take (6 * j)) ∗ ((b + BitVec.ofNat 64 (48 * j)) ↦₆₄ᵣ* rs.drop (6 * j))) =
      ((b ↦₆₄ᵣ* rs.take (6 * (j + 1))) ∗ ((b + BitVec.ofNat 64 (48 * j) + 48#64) ↦₆₄ᵣ* rs.drop (6 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (48 * j) + 48#64 = b + BitVec.ofNat 64 (48 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, rs_join b rs j (by omega), rs_join b rs (j + 1) (by omega)]

theorem getD_drop' (l : List (BitVec 64)) (n i : Nat) : (l.drop n).getD i 0#64 = l.getD (n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## TMAJ and CS entries -/

def tmWords : Nat := 8

/-- `TMAJ_CTORS` (word 4): the address of the first of the constructors' CS entries. -/
abbrev tmCtors (tm : List (BitVec 64)) : BitVec 64 := tm.getD 4 0#64

/-- `TMAJ_MEMBER` (word 2, low half): the member index; `TMAJ_NONE` = `0xFFFFFFFF` for an outside class. -/
def TmMember (M : TargetMajor) (tm : List (BitVec 64)) : Prop :=
  match M.member with
  | none => lo32 tm 2 = 0xFFFFFFFF#32
  | some i => lo32 tm 2 ≠ 0xFFFFFFFF#32 ∧ (lo32 tm 2).toNat = i

/-- `TMAJ_NCTORS` (word 7, low half): the number of constructors. -/
def TmNCtors (M : TargetMajor) (tm : List (BitVec 64)) : Prop := (lo32 tm 7).toNat = M.ctors.length

/-- A CS entry's word count (`CS_BYTES` = 24). -/
def csWords : Nat := 3

/-- `CS_NF` (word 1, low half, of each entry): the constructors' field counts; `cs` the words of the
`|M.ctors|` entries at `tmCtors`. -/
def CsNF (M : TargetMajor) (cs : List (BitVec 64)) : Prop :=
  cs.length = 3 * M.ctors.length ∧
    ∀ j (hj : j < M.ctors.length), (lo32 cs (3 * j + 1)).toNat = M.ctors[j].2

/-! ## OUT (u64 count, then 4-word entries, `OE_*`) -/

/-- An OUT entry's word count (`OE_BYTES` = 32). -/
def oeWords : Nat := 4

/-- `OUT_N` (word 0): the count. -/
def OutN {α : Type} (out : List α) (ws : List (BitVec 64)) : Prop := (ws.getD 0 0#64).toNat = out.length

end ConLecheX86.Prove.F11
