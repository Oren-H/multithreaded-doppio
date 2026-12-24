import ConLecheX86.F2.Prove.Store.HotRun2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.WordRd
open_if_ns ConLecheX86.F2.Prove.Store

/-- A load at the start of word `i`. -/
theorem rd_lo {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {i : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = 8 * i) (hi : i < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD i 0#64).setWidth w.bits) := by
  have e : ea = a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    have h1 := ea.isLt; have h2 := a.isLt
    rw [BitVec.toNat_sub] at hk
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hw : 0 + w.bytes ≤ 8 := by cases w <;> decide
  have r := MemRd.of_words64_word (w := w) (o := 0) h hw hi
  rw [e]
  simpa using r

/-- A 32-bit load of the high half of word `i`. -/
theorem rd_hi {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = 8 * i + 4) (hi : i < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 ((ws.getD i 0#64 >>> (8 * 4)).setWidth 32) := by
  have e : ea = a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4 := by
    apply BitVec.eq_of_toNat_eq
    have h1 := ea.isLt; have h2 := a.isLt
    rw [BitVec.toNat_sub] at hk
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact MemRd.of_words64_word (w := .W32) (o := 4) h (by decide) hi

/-- The unit at a displacement `c` behind unit `idx`. -/
theorem rd_u32 {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)} {c j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hc : c % 4 = 0) (hj : idx.toNat + c / 4 = j) (hb : j < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 c) .W32 (us.getD j 0#32) :=
  X86WP.Heap.MemRd.of_words32_ix rfl rfl hj hc h hb

/-- Unit `idx` itself. -/
theorem rd_u32_0 {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : idx.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64) .W32 (us.getD idx.toNat 0#32) :=
  X86WP.Heap.MemRd.of_words32_ix0 rfl rfl h hb

/-- The high 16 bits of unit `idx`. -/
theorem rd_u16hi {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : idx.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + 2#64) .W16 ((us.getD idx.toNat 0#32 >>> 16).setWidth 16) :=
  MemRd.of_words32_ix_atU (c := 2) (o := 2) rfl rfl rfl rfl h (by decide) hb

/-- A read access at byte `c` behind unit `idx` of a list of units that may be read. -/
theorem acc_unitR [XHost] {a idx : BitVec 64} {len n c : Nat} (hB : RdOK a (4 * len))
    (h : 4 * idx.toNat + c + n ≤ 4 * len) (hc : c < 2 ^ 32) : RdOK (a + idx * 4#64 + BitVec.ofNat 64 c) n := by
  refine hB.within ?_
  have e : a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc]; exact X86WP.bv_add_sub_cancel_left _ _
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The same at the unit's first byte. -/
theorem acc_unitR0 [XHost] {a idx : BitVec 64} {len n : Nat} (hB : RdOK a (4 * len))
    (h : 4 * idx.toNat + n ≤ 4 * len) : RdOK (a + idx * 4#64) n := by
  have := acc_unitR (c := 0) hB (by omega) (by decide)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- A 64-bit load at unit `idx`. -/
theorem rd_u64_0 {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : idx.toNat + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64) .W64 (u64At us idx.toNat) :=
  MemRd.of_words32_ix0_u64U rfl rfl h hb

/-- A 64-bit load at a displacement `c` behind unit `idx`. -/
theorem rd_u64 {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)} {c j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hc : c % 4 = 0) (hj : idx.toNat + c / 4 = j) (hb : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 c) .W64 (u64At us j) :=
  MemRd.of_words32_ix_u64U rfl rfl hj hc h hb

/-- A byte load at the start of the unit three before `idx`'s (`-12(%a,%idx,4)`). -/
theorem rd_u8back {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)} {j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hj : idx.toNat = j + 3) (hb : j < us.length) (hl : j < 2 ^ 32) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 - 12#64) .W8 ((us.getD j 0#32).setWidth 8) := by
  have e : a + idx * 4#64 - 12#64 = a + BitVec.ofNat 64 j * 4#64 := by
    have h1 : idx = BitVec.ofNat 64 j + 3#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hn : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  have r := FixRun.rd_tagU (idx := BitVec.ofNat 64 j) h (by rw [hn]; exact hb)
  rw [hn] at r
  rw [e]; exact r

/-- A read stated at an exit. -/
theorem exS_rd {E : Int64 → MachineData → Prop} {b : Int64} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : X86WP.MemRd (Satisfies P) a w v) (k : X86WP.MemRd (Satisfies P) a w v → X86WP.ExitS E b s (Satisfies P)) :
    X86WP.ExitS E b s (Satisfies P) := k hr

/-- Slot `i` of the H area, read at its displacement `c = 8192 + 4 i` from the state block. -/
theorem rd_hslot {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (i c : Nat)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i)
    (hb : c < 2 ^ 32) : X86WP.MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  subst hc
  rw [HotRun.slots_eq] at h
  have r := X86WP.Heap.MemRd.of_words32_in (P := P) (a := S + 8192#64) (vs := hs) (ea := S + BitVec.ofNat 64 (8192 + 4 * i))
    (off := 4 * i) h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  rwa [show 4 * i / 4 = i by omega] at r

/-- The same where the area is written with the rule library's list of cells. -/
theorem rd_hslotH {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (i c : Nat)
    (h : P ⊢ X86WP.Heap.pointsToWords32 (S + 8192#64) hs ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i)
    (hb : c < 2 ^ 32) : X86WP.MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) :=
  rd_hslot i c (by rw [HotRun.slots_eq]; exact h) hi hc hb

end ConLecheX86.F2.Prove.Store.WordRd
