import ConLecheX86.Prove.F1.PvTele

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.PvRecs

open ConLecheX86.Prove.F1

/-- The bytes of a string as one little-endian number (at most 8 bytes: one word). -/
def bytesLE (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- The ghost values of a call: LREC (address, words), INDBUF (base, words) with the TYPE blocks at word offset
`o` (`n`) and the REC blocks at word offset `or` (`m`), the constructor count `c`, the arena (base, words) and its
store, and the declared parameter count `nPd`. -/
structure Args where
  lr : BitVec 64
  LR : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  n : Nat
  c : Nat
  or : Nat
  m : Nat
  B : BitVec 64
  AW : List (BitVec 64)
  st : Store
  nPd : Nat

/-- Some type of the block is nested (`numNested`, word 12, not 0). -/
def Nested (x : Args) : Prop := ∃ i, i < x.n ∧ wn x.IW (x.o + 20 * i + 12) ≠ 0

def RecOK (x : Args) (r : Nat) : Prop :=
  wn x.IW (x.or + 15 * r + 11) = x.nPd ∧ wn x.IW (x.or + 15 * r + 10) = x.n ∧
  wn x.IW (x.or + 15 * r + 9) = x.c ∧
  ∀ T sx, x.st.viewN? (wn x.IW (x.or + 15 * r + 7)) = some (.str T sx) → x.st.decodeS sx = some "rec" →
    ∀ i, i < x.n → wn x.IW (x.o + 20 * i + 10) = T →
      ∃ v, piSortTeleLenH x.st (wn x.IW (x.o + 20 * i + 14)) 0 = .ok v ∧
        ∀ len, v = some len → x.nPd + wn x.IW (x.or + 15 * r + 8) = len

variable [XHost]

/-- The stack reservation: four pushes and three 8-byte slots (56 bytes), then the call's return address (8 bytes);
the callee is a leaf (0). -/
abbrev D : Nat := 64

/-- A word load stated in front of a `wpS` goal, at the goal's own memory (`rd_word`). -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (ws.getD j 0#64) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := k (rd_word h j hj haddr)

omit [XHost] in
theorem rec_bytes : bytesLE "rec".toUTF8.toList = 6514034 := by
  have h : "rec".toUTF8.toList = [114, 101, 99] := by decide +kernel
  rw [h]; rfl

omit [XHost] in
theorem rec_size : "rec".utf8ByteSize = 3 := by decide

omit [XHost] in
theorem entry_of_node {st : Store} {h : Nat} {v : Node} (hn : st.node? h = some v) :
    ∃ hd, st.nodes[h]? = some ⟨v, hd⟩ := by
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨⟨v', hd⟩, he, rfl⟩ := hn
  exact ⟨hd, he⟩

omit [XHost] in
theorem meas_next {q W : Nat} (hW : 5 ≤ W) : q * W + 1 < (q + 1) * W - 1 := by
  rw [Nat.add_mul, Nat.one_mul]; omega

inductive Cut
  | entry
  | nest
  | rc (r : Nat)
  | next (r : Nat)
  | ty (r i T : Nat)
  | tynext (r i T : Nat)

omit [XHost] in
/-- The top 8 bytes of a stack grant of `n = k + 8` bytes below `r`, read from the bottom. -/
theorem region_peel (r : BitVec 64) (n k : Nat) (hn : n = k + 8) (hlt : n < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 n) n = memRegion (r - BitVec.ofNat 64 n) 8 ∗ memRegion (r - BitVec.ofNat 64 k) k := by
  subst hn
  rw [Nat.add_comm k 8, memRegion_split _ 8 k (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The grant of `D = 64` bytes as eight words. -/
theorem grant64 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 64) 64 =
      memRegion (r - 64#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗
        memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [region_peel r 64 56 rfl (by omega), region_peel r 56 48 rfl (by omega), region_peel r 48 40 rfl (by omega),
    region_peel r 40 32 rfl (by omega), region_peel r 32 24 rfl (by omega), region_peel r 24 16 rfl (by omega),
    region_peel r 16 8 rfl (by omega)]

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

omit [XHost] in
theorem ofNat_toNat64 (w : BitVec 64) : BitVec.ofNat 64 w.toNat = w := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end ConLecheX86.Prove.F1.PvRecs
