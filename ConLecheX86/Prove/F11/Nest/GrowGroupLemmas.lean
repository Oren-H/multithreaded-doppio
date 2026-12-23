import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import X86WP.Heap.Words
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.GrowGroup

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

section Copied

variable (T : TierI)

variable [XHost]

theorem IbRoomAcc.mono' {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

/-- The memory assertion of a `wpS` goal, weakened by an entailment. -/
theorem wpS_sat_mono {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  exact h m (SepProp.Satisfies.mono he hm)

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

end Copied

/-! ## Memory facts of this proof -/

section Mem

/-- A 64-bit word from its two 32-bit halves (low `x`, high `y`). -/
def join32 (x y : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (x.toNat + y.toNat * 2 ^ 32)

theorem join32_lt (x y : BitVec 32) : x.toNat + y.toNat * 2 ^ 32 < 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  calc x.toNat + y.toNat * 2 ^ 32 < 2 ^ 32 + y.toNat * 2 ^ 32 := Nat.add_lt_add_right hx _
    _ = (y.toNat + 1) * 2 ^ 32 := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hy
    _ = 2 ^ 64 := by rw [← Nat.pow_add]

theorem join32_toNat (x y : BitVec 32) : (join32 x y).toNat = x.toNat + y.toNat * 2 ^ 32 := by
  unfold join32; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (join32_lt x y)]

theorem join32_div (x y : BitVec 32) : (x.toNat + y.toNat * 2 ^ 32) / 2 ^ 32 = y.toNat := by
  rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem join32_lo (x y : BitVec 32) : (join32 x y).extractLsb' 0 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, join32_toNat, Nat.shiftRight_zero, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt x.isLt]

theorem join32_hi (x y : BitVec 32) : (join32 x y).extractLsb' 32 32 = y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, join32_toNat, Nat.shiftRight_eq_div_pow, join32_div, Nat.mod_eq_of_lt y.isLt]

/-- A 64-bit cell from its two 32-bit halves. -/
theorem pts32_pair (a : BitVec 64) (x y : BitVec 32) :
    ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) = (a ↦₆₄ join32 x y) := by
  rw [pointsTo64_halves, join32_lo, join32_hi]

/-- Four owned bytes are some 32-bit cell. -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  intro h hh
  obtain ⟨bs, hh⟩ := hh
  dsimp only at hh
  rw [pure_sepConj] at hh
  obtain ⟨hl, hh⟩ := hh
  match bs, hl with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
    show (a ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)).holds h
    rw [← pointsToBytes4_eq_pointsTo32]; exact hh

/-- An owned word list is owned bytes. -/
theorem words64_memRegion : ∀ (a : BitVec 64) (ws : List (BitVec 64)), ws.length < 2 ^ 61 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | a, w :: ws, hl => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 _ (by simp only [List.length_cons] at hl; omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words64_memRegion _ ws (by simp only [List.length_cons] at hl; omega))

/-- An owned region with `n` bytes taken from its bottom, the rest at `c`. -/
theorem region_peel (b c : BitVec 64) (n k m : Nat) (hm : n + k = m) (hc : b + BitVec.ofNat 64 n = c)
    (h : m ≤ 2 ^ 64) : memRegion b m = memRegion b n ∗ memRegion c k := by
  subst hm hc; exact memRegion_split b n k h

end Mem

/-! ## The KEY views: the caller's (read-only) and the stack KEY (owned) -/

section Keys

variable [XHost]

end Keys

/-! ## The model, one mate at a time -/

section Model

variable (T : TierI) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (hi : Nat) (us : Handle)
  (ds : List Handle)

variable {T mode fe ctx hi us ds}

end Model

/-! ## The GRP words -/

end ConLecheX86.Prove.F11.Nest.GrowGroup
