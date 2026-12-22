module

public import X86WP.Heap.Window
public import X86WP.Attr

@[expose] public section

namespace X86WP.Heap

open SepProp

/-! ## The value of a window of a cell -/

private theorem byte_eq {x y : BitVec 8} (h : x.toNat = y.toNat) : x = y := BitVec.eq_of_toNat_eq h

/-- The window tactic: the explicit byte lists on both sides, then each byte by its numeric value. -/
local macro "window_bytes" : tactic =>
  `(tactic| (
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons.injEq,
      and_true]
    repeat' apply And.intro
    all_goals
      apply byte_eq
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Width.bits]
      omega))

/-- **The window of a 64-bit cell**: the `w.bytes` bytes at `off` of a word `v` are, as a value of width `w`,
`v` shifted right by `8 * off` bits and cut to `w.bits` (the value `MemRd.of_pts64_at` gives). -/
theorem wordOfBytes_bytesW64 (v : BitVec 64) (off : Nat) (w : Width) (h : off + w.bytes ≤ 8) :
    wordOfBytes w (((bytesW .W64 v).drop off).take w.bytes) = (v >>> (8 * off)).setWidth w.bits := by
  rw [← wordOfBytes_bytesW w ((v >>> (8 * off)).setWidth w.bits)]
  congr 1
  rw [bytesW_W64]
  cases w <;> simp only [Width.bytes] at h
  · rw [bytesW_W8]
    rcases off with _ | _ | _ | _ | _ | _ | _ | _ | off
    all_goals first | omega | window_bytes
  · rw [bytesW_W16]
    rcases off with _ | _ | _ | _ | _ | _ | _ | off
    all_goals first | omega | window_bytes
  · rw [bytesW_W32]
    rcases off with _ | _ | _ | _ | _ | off
    all_goals first | omega | window_bytes
  · rw [bytesW_W64]
    rcases off with _ | off
    all_goals first | omega | window_bytes

/-- **The window of a 32-bit cell.** -/
theorem wordOfBytes_bytesW32 (v : BitVec 32) (off : Nat) (w : Width) (h : off + w.bytes ≤ 4) :
    wordOfBytes w (((bytesW .W32 v).drop off).take w.bytes) = (v >>> (8 * off)).setWidth w.bits := by
  rw [← wordOfBytes_bytesW w ((v >>> (8 * off)).setWidth w.bits)]
  congr 1
  rw [bytesW_W32]
  cases w <;> simp only [Width.bytes] at h
  · rw [bytesW_W8]
    rcases off with _ | _ | _ | _ | off
    all_goals first | omega | window_bytes
  · rw [bytesW_W16]
    rcases off with _ | _ | _ | off
    all_goals first | omega | window_bytes
  · rw [bytesW_W32]
    rcases off with _ | off
    all_goals first | omega | window_bytes
  · omega

/-- **The window of a 16-bit cell.** -/
theorem wordOfBytes_bytesW16 (v : BitVec 16) (off : Nat) (w : Width) (h : off + w.bytes ≤ 2) :
    wordOfBytes w (((bytesW .W16 v).drop off).take w.bytes) = (v >>> (8 * off)).setWidth w.bits := by
  rw [← wordOfBytes_bytesW w ((v >>> (8 * off)).setWidth w.bits)]
  congr 1
  rw [bytesW_W16]
  cases w <;> simp only [Width.bytes] at h
  · rw [bytesW_W8]
    rcases off with _ | _ | off
    all_goals first | omega | window_bytes
  · rw [bytesW_W16]
    rcases off with _ | off
    all_goals first | omega | window_bytes
  · omega
  · omega

@[xnorm] theorem wordOfBytes_bytesW64_take (v : BitVec 64) (off n : Nat) (w : Width) (hn : n = w.bytes)
    (h : off + n ≤ 8) :
    wordOfBytes w (((bytesW .W64 v).drop off).take n) = (v >>> (8 * off)).setWidth w.bits := by
  subst hn; exact wordOfBytes_bytesW64 v off w h

@[xnorm] theorem wordOfBytes_bytesW32_take (v : BitVec 32) (off n : Nat) (w : Width) (hn : n = w.bytes)
    (h : off + n ≤ 4) :
    wordOfBytes w (((bytesW .W32 v).drop off).take n) = (v >>> (8 * off)).setWidth w.bits := by
  subst hn; exact wordOfBytes_bytesW32 v off w h

@[xnorm] theorem wordOfBytes_bytesW16_take (v : BitVec 16) (off n : Nat) (w : Width) (hn : n = w.bytes)
    (h : off + n ≤ 2) :
    wordOfBytes w (((bytesW .W16 v).drop off).take n) = (v >>> (8 * off)).setWidth w.bits := by
  subst hn; exact wordOfBytes_bytesW16 v off w h

/-! ## Narrow loads at the start of a cell -/

private theorem low_of_window {a : BitVec 64} {u : Width} {v : u.type} {w : Width} {P : SepProp}
    (hv : wordOfBytes w (((bytesW u v).drop 0).take w.bytes) = (v >>> (8 * 0)).setWidth w.bits)
    (hr : MemRd (Satisfies P) (a + BitVec.ofNat 64 0) w (wordOfBytes w (((bytesW u v).drop 0).take w.bytes))) :
    MemRd (Satisfies P) a w (v.setWidth w.bits) := by
  rw [hv, Nat.mul_zero, BitVec.ushiftRight_zero] at hr
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at hr
  exact hr

/-- **A load of any width at the address of a 64-bit cell** (`movzwl 8(%rsi)` on `(src + 8) ↦₆₄ w1`). -/
@[xside] theorem MemRd.of_pts64_low {P F : SepProp} {a v : BitVec 64} {w : Width}
    (h : P ⊢ (a ↦₆₄ v) ∗ F) : MemRd (Satisfies P) a w (v.setWidth w.bits) :=
  low_of_window (wordOfBytes_bytesW64 v 0 w (by cases w <;> decide))
    (MemRd.of_pts64_at (off := 0) h (by cases w <;> decide))

/-- **A load of any width at the address of a read-only 64-bit cell** (a lent word). -/
@[xside] theorem MemRd.of_pts64RO_low {P F : SepProp} {a v : BitVec 64} {w : Width}
    (h : P ⊢ (a ↦₆₄ᵣ v) ∗ F) : MemRd (Satisfies P) a w (v.setWidth w.bits) :=
  low_of_window (wordOfBytes_bytesW64 v 0 w (by cases w <;> decide))
    (MemRd.of_pts64RO_at (off := 0) h (by cases w <;> decide))

/-- **A load of at most 4 bytes at the address of a 32-bit cell.** -/
@[xside] theorem MemRd.of_pts32_low {P F : SepProp} {a : BitVec 64} {v : BitVec 32} {w : Width}
    (h : P ⊢ (a ↦₃₂ v) ∗ F) (hw : w.bytes ≤ 4) : MemRd (Satisfies P) a w (v.setWidth w.bits) := by
  have h' : P ⊢ (a ↦ₛ bytesW .W32 v) ∗ F := by rw [← ptsW_eq]; exact h
  exact low_of_window (wordOfBytes_bytesW32 v 0 w (by omega))
    (MemRd.of_bytes_at (off := 0) h' (by simpa using hw))

/-- **A load of at most 4 bytes at the address of a read-only 32-bit cell.** -/
@[xside] theorem MemRd.of_pts32RO_low {P F : SepProp} {a : BitVec 64} {v : BitVec 32} {w : Width}
    (h : P ⊢ (a ↦₃₂ᵣ v) ∗ F) (hw : w.bytes ≤ 4) : MemRd (Satisfies P) a w (v.setWidth w.bits) := by
  have h' : P ⊢ (a ↦ᵣ bytesW .W32 v) ∗ F := by rw [← ptsWRO_eq]; exact h
  exact low_of_window (wordOfBytes_bytesW32 v 0 w (by omega))
    (MemRd.of_bytesRO_at (off := 0) h' (by simpa using hw))

/-- **A load of at most 2 bytes at the address of a 16-bit cell.** -/
@[xside] theorem MemRd.of_pts16_low {P F : SepProp} {a : BitVec 64} {v : BitVec 16} {w : Width}
    (h : P ⊢ (a ↦₁₆ v) ∗ F) (hw : w.bytes ≤ 2) : MemRd (Satisfies P) a w (v.setWidth w.bits) := by
  have h' : P ⊢ (a ↦ₛ bytesW .W16 v) ∗ F := by rw [← ptsW_eq]; exact h
  exact low_of_window (wordOfBytes_bytesW16 v 0 w (by omega))
    (MemRd.of_bytes_at (off := 0) h' (by simpa using hw))

/-- **A load of at most 2 bytes at the address of a read-only 16-bit cell.** -/
@[xside] theorem MemRd.of_pts16RO_low {P F : SepProp} {a : BitVec 64} {v : BitVec 16} {w : Width}
    (h : P ⊢ (a ↦₁₆ᵣ v) ∗ F) (hw : w.bytes ≤ 2) : MemRd (Satisfies P) a w (v.setWidth w.bits) := by
  have h' : P ⊢ (a ↦ᵣ bytesW .W16 v) ∗ F := by rw [← ptsWRO_eq]; exact h
  exact low_of_window (wordOfBytes_bytesW16 v 0 w (by omega))
    (MemRd.of_bytesRO_at (off := 0) h' (by simpa using hw))

/-! ## A 64-bit word from narrower owned pieces (the method of `X86WP.Heap.Words`) -/

/-! ## From ARM's ProofLib (w-g01) -/

theorem SepProp.Entails.antisymm {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q :=
  SepProp.ext (funext fun h => propext ⟨h1 h, h2 h⟩)

/-- ARM's name. -/
theorem Entails.antisymm {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q :=
  SepProp.Entails.antisymm h1 h2

/-- Concatenated little-endian bytes of a list of 64-bit words. -/
def unpackL (ws : List (BitVec 64)) : List (BitVec 8) :=
  ws.flatMap unpack64

@[simp]
theorem unpackL_length (ws : List (BitVec 64)) : (unpackL ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [unpackL, List.flatMap_cons, List.length_append, unpack64_length] at ih ⊢
    rw [ih, List.length_cons]; omega

/-- A word list is its bytes. -/
theorem pointsToWords64_eq_pointsToBytes (ptr : BitVec 64) (ws : List (BitVec 64)) :
    (ptr ↦₆₄* ws) = (ptr ↦ₛ unpackL ws) := by
  induction ws generalizing ptr with
  | nil => simp [pointsToWords64_nil, unpackL, pointsToBytes_nil]
  | cons w ws ih =>
    simp only [pointsToWords64_cons, unpackL, List.flatMap_cons, pointsToBytes_append,
      pointsTo64_eq_pointsToBytes ptr w, ih (ptr + 8#64)]
    have hlen : (unpack64 w).length = 8 := rfl
    rw [hlen]

/-- A read-only word list is its read-only bytes. -/
theorem pointsToWords64RO_eq_pointsToBytesRO (ptr : BitVec 64) (ws : List (BitVec 64)) :
    (ptr ↦₆₄ᵣ* ws) = (ptr ↦ᵣ unpackL ws) := by
  induction ws generalizing ptr with
  | nil => simp [pointsToWords64RO_nil, unpackL, pointsToBytesRO_nil]
  | cons w ws ih =>
    simp only [pointsToWords64RO_cons, unpackL, List.flatMap_cons, pointsToBytesRO_append,
      pointsTo64RO_eq_pointsToBytesRO ptr w, ih (ptr + 8#64)]
    have hlen : (unpack64 w).length = 8 := rfl
    rw [hlen]

end X86WP.Heap
