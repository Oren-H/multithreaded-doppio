import ConLecheX86.Prove.Pins.Spec
import ConLecheX86Text.Pins1b
import X86WP.Heap.LendContract
import X86WP.Heap.FieldBytes
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins.Variant

open ConLecheX86.Prove.Pins

/-! ## The ghost values of the parse path -/

/-- The slice length at the cursor: the 8-byte little-endian word at `next`. -/
def Lx (x : VarArgs) : Nat := u64le x.ps.buf x.ps.next

/-! ## Values -/

theorem bitsOf_get (buf : ByteArray) (j : Nat) (h : j < (bitsOf buf).length) :
    ((bitsOf buf)[j]).toNat = (buf.get! j).toNat := by
  have h' : j < buf.data.size := by rw [bitsOf_length] at h; exact h
  simp only [bitsOf, List.getElem_map, Array.getElem_toList]
  show _ = (buf.data[j]!).toNat
  rw [getElem!_pos buf.data j h']
  rfl

theorem u64le_gen (buf : ByteArray) : ∀ (n o : Nat), o + n ≤ buf.size →
    (List.range n).foldr (fun i acc => acc * 256 + (buf.get! (o + i)).toNat) 0 =
      leNat (((bitsOf buf).drop o).take n)
  | 0, o, _ => by simp
  | n + 1, o, h => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have e : (fun (i : Nat) (acc : Nat) => acc * 256 + (buf.get! (o + (i + 1))).toNat) =
        (fun (i : Nat) (acc : Nat) => acc * 256 + (buf.get! ((o + 1) + i)).toNat) := by
      funext i acc; rw [show o + (i + 1) = (o + 1) + i by omega]
    have ho : o < (bitsOf buf).length := by rw [bitsOf_length]; omega
    simp only [Nat.succ_eq_add_one]
    rw [e, u64le_gen buf n (o + 1) (by omega), List.drop_eq_getElem_cons ho, List.take_succ_cons,
      leNat_cons, bitsOf_get buf o ho]
    simp only [Nat.add_zero]
    omega

theorem u64le_eq (buf : ByteArray) (o : Nat) (h : o + 8 ≤ buf.size) :
    u64le buf o = leNat (((bitsOf buf).drop o).take 8) := u64le_gen buf 8 o h

theorem wob64_u64le (buf : ByteArray) (o : Nat) (h : o + 8 ≤ buf.size) :
    wordOfBytes .W64 (((bitsOf buf).drop o).take 8) = BitVec.ofNat 64 (u64le buf o) := by
  have hl : (((bitsOf buf).drop o).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, bitsOf_length]; omega
  apply BitVec.eq_of_toNat_eq
  rw [toNat_wordOfBytes (by rw [hl]; decide), BitVec.toNat_ofNat, u64le_eq buf o h, Nat.mod_eq_of_lt]
  have := leNat_lt (((bitsOf buf).drop o).take 8)
  rw [hl] at this
  exact this

/-- The load of the slice length (`movq (%rsi,%rbx), %rbp`): the length word as `u64le`. -/
theorem rd_len {P F : SepProp} {a ea : BitVec 64} {buf : ByteArray} {n : Nat}
    (h : P ⊢ (a ↦ᵣ bitsOf buf) ∗ F) (hk : ea = a + BitVec.ofNat 64 n) (hn : n + 8 ≤ buf.size) :
    X86WP.MemRd (Satisfies P) ea .W64 (BitVec.ofNat 64 (u64le buf n)) := by
  subst hk
  rw [← wob64_u64le buf n hn]
  exact MemRd.of_bytesRO_at h (by rw [bitsOf_length]; exact hn)

/-! ## The model's answers -/

/-! ## PNBUF during the copy -/

/-! ## Records and the dump's bytes -/

variable [XHost]

/-! ## The lending call of `pn_dump` -/

/-! ## The lending call of `pn_dump` -/

section EntryRules

attribute [local xside] rd_len

end EntryRules

/-! ## The copy loops -/

omit [XHost] in
/-- A load inside read-only bytes at an address the proof states (`hk`, an assumption of the region). -/
theorem rd_ro_at {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦ᵣ bs) ∗ F) (hk : ea = a + BitVec.ofNat 64 off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemRd (Satisfies P) ea w (wordOfBytes w ((bs.drop off).take w.bytes)) := by
  subst hk; exact MemRd.of_bytesRO_at h hoff

omit [XHost] in
/-- A store inside owned bytes at an address the proof states. -/
theorem wr_at {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width}
    {v : w.type} (h : P ⊢ (a ↦ₛ bs) ∗ F) (hk : ea = a + BitVec.ofNat 64 off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies ((a ↦ₛ replaceWindow bs off w.bytes (bytesW w v)) ∗ F)) := by
  subst hk; exact MemWr.of_bytes_at h hoff

section LoopRules

attribute [local xside] rd_ro_at wr_at

section CopiedRules

attribute [local irreducible] Lx

end CopiedRules

end LoopRules

/-! ## The composition -/

end ConLecheX86.Prove.Pins.Variant
