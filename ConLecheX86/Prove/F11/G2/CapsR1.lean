import ConLecheX86.Prove.F11.G2.CapsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Caps

open ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf

/-! ## Helpers of the two copy loops -/

/-- The loop's store `movl %edi, 4(%rax,%rdx,4)` at `rdx = j`, as `put32` at u32 index `j + 1`. -/
theorem r_allp_set (ws : List (BitVec 64)) (x : BitVec 64) (j : Nat) (hx : x.toNat = j) (hj : j < 2 ^ 32)
    (v : BitVec 32) :
    ws.set (((x * 4#64).toNat + 4) / 8) (putW (ws.getD (((x * 4#64).toNat + 4) / 8) 0#64)
      (((x * 4#64).toNat + 4) % 8) Width.W32 v) = put32 ws (j + 1) v := by
  have h4 : (x * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hx]; simp only [BitVec.toNat_ofNat]; omega
  rw [h4]; unfold put32
  rw [show 4 * (j + 1) = 4 * j + 4 by omega]

/-- The loop's test `incq %rdx; cmpq %rcx, %rdx` at `rdx = j`, `rcx = n`. -/
theorem r_allp_inc {x y : BitVec 64} {j n : Nat} (hx : x.toNat = j) (hy : y.toNat = n) (hj : j < n)
    (hn : n < 2 ^ 32) : x + 1#64 = y ↔ j + 1 = n := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, hx, hy] at h'
    simp only [BitVec.toNat_ofNat] at h'
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hx, hy]
    simp only [BitVec.toNat_ofNat]
    omega

theorem r_allp_rdx {x : BitVec 64} {j : Nat} (hx : x.toNat = j) (hj : j + 1 < 2 ^ 64) :
    (x + 1#64).toNat = j + 1 := by
  rw [BitVec.toNat_add, hx]; simp only [BitVec.toNat_ofNat]; omega

theorem r_allp_rsi (b : BitVec 64) (c j : Nat) :
    b + BitVec.ofNat 64 (c * j) + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (c * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mul_succ]; omega

theorem r_allp_cells (ws : List (BitVec 64)) (j : Nat) (v : BitVec 32) (hj : (j + 1) / 2 < ws.length)
    {c0 : Nat} (f : Nat → Nat) (h0 : (u32At ws 0).toNat = c0)
    (hl : ∀ l, l < j → (u32At ws (l + 1)).toNat = f l) (hv : v.toNat = f j) :
    (u32At (put32 ws (j + 1) v) 0).toNat = c0 ∧
      ∀ l, l < j + 1 → (u32At (put32 ws (j + 1) v) (l + 1)).toNat = f l := by
  refine ⟨?_, fun l hl' => ?_⟩
  · rw [u32At_put32 ws (j + 1) v hj]
    simp only [show (0 = j + 1) = False from eq_false (by omega), ↓reduceIte]; exact h0
  · rw [u32At_put32 ws (j + 1) v hj]
    by_cases hlj : l = j
    · subst hlj; simp only [↓reduceIte]; exact hv
    · simp only [show (l + 1 = j + 1) = False from eq_false (by omega), ↓reduceIte]; exact hl l (by omega)

/-- A finished list: the cells as `LpsAt`. -/
theorem r_allp_lps (ws : List (BitVec 64)) (lps : List Handle)
    (hlen : ws.length = (lps.length + 2) / 2) (h0 : (u32At ws 0).toNat = lps.length)
    (hl : ∀ l, l < lps.length → (u32At ws (l + 1)).toNat = lps.getD l 0) : LpsAt lps ws := by
  refine ⟨hlen, h0, fun j hj => ?_⟩
  rw [hl j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

section R1

variable [XHost] (T : TierI)

end R1

end ConLecheX86.Prove.F11.G2.Caps
