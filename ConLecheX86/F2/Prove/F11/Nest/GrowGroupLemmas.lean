import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import X86WP.Heap.Words
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.GrowGroup
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

section Copied

variable (T : TierI)

theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by lia
  rw [e, memRegion_split _ _ _ (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := b.isLt; lia

variable [XHost]

theorem wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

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

theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

theorem ROPlain.words32RO' (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem ROPlain.hsRO' (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.words32RO' _ _)

end Copied

/-! ## Memory facts of this proof -/

section Mem

/-- A read-only list of handles held twice. -/
theorem hsRO_dup [XHost] (L : BitVec 64) (hs : List Handle) : HsRO L hs ⊢ HsRO L hs ∗ HsRO L hs :=
  Lend.dup (ROPlain.hsRO' L hs)

/-- **A memory holds what a part of its assertion says** (a satisfying heap's part is matched by the memory). -/
theorem sat_drop {P Q : SepProp} {m : Mem 64} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨_, ⟨h1, h2, _, rfl, hp, _⟩, hk⟩ := h
  refine ⟨h1, hp, fun a c hc => hk a c ?_⟩
  show (h1.phys a).or (h2.phys a) = some c
  rw [hc]; rfl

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

theorem join32_setWidth (x y : BitVec 32) : (join32 x y).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, join32_toNat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

theorem join32_shr (x y : BitVec 32) : (join32 x y >>> 32).setWidth 32 = y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, join32_toNat, Nat.shiftRight_eq_div_pow, join32_div,
    Nat.mod_eq_of_lt y.isLt]

/-- A 64-bit cell from its two 32-bit halves. -/
theorem pts32_pair (a : BitVec 64) (x y : BitVec 32) :
    ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) = (a ↦₆₄ join32 x y) := by
  rw [pointsTo64_halves, join32_lo, join32_hi]

/-- A byte of a half word is a byte of the word. -/
theorem ex_ex (v : BitVec 64) (s j : Nat) (h : j + 8 ≤ 32) :
    (v.extractLsb' s 32).extractLsb' j 8 = v.extractLsb' (s + j) 8 := by
  ext k hk
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', show j + k < 32 by lia, decide_true,
    Bool.true_and, Nat.add_assoc]

/-- A read-only 64-bit cell is its two read-only 32-bit halves (after `pointsTo64_halves`). -/
theorem pointsTo64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ex_ex v 0 0 (by decide)).symm
  · exact (ex_ex v 0 8 (by decide)).symm
  · exact (ex_ex v 0 16 (by decide)).symm
  · exact (ex_ex v 0 24 (by decide)).symm
  · exact (ex_ex v 32 0 (by decide)).symm
  · exact (ex_ex v 32 8 (by decide)).symm
  · exact (ex_ex v 32 16 (by decide)).symm
  · exact (ex_ex v 32 24 (by decide)).symm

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

/-- A 32-bit cell is four owned bytes. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  rw [pointsTo32_eq_pointsToBytes]
  have := pointsToBytes_memRegion a (unpack32 v)
  simpa [unpack32] using this

/-- An owned word list with one word at its end. -/
theorem words64_snoc (a : BitVec 64) (ws : List (BitVec 64)) (w : BitVec 64) :
    (a ↦₆₄* (ws ++ [w])) = ((a ↦₆₄* ws) ∗ ((a + BitVec.ofNat 64 (8 * ws.length)) ↦₆₄ w)) := by
  induction ws generalizing a with
  | nil => simp only [List.nil_append, pointsToWords64_cons, pointsToWords64_nil, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, sepConj_emp, emp_sepConj]
  | cons v ws ih =>
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, ih, sepConj_assoc, List.length_cons]
    congr 3
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- An owned region with `n` bytes taken from its bottom, the rest at `c`. -/
theorem region_peel (b c : BitVec 64) (n k m : Nat) (hm : n + k = m) (hc : b + BitVec.ofNat 64 n = c)
    (h : m ≤ 2 ^ 64) : memRegion b m = memRegion b n ∗ memRegion c k := by
  subst hm hc; exact memRegion_split b n k h

/-- **The frame of `ib_nest_grow_group`** (four pushed words, 72 bytes of locals, the stack KEY's first and last
words in halves), below the entry's `rsp` `r`. -/
theorem frame13 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 104#64) 8 ∗ (memRegion (r - 96#64) 8 ∗ (memRegion (r - 88#64) 8 ∗ (memRegion (r - 80#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 56#64) 4 ∗ (memRegion (r - 52#64) 4 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 4 ∗ (memRegion (r - 36#64) 4 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 104#64).toNat - lo.toNat))))))))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 104) h]
  have e7 : r.toNat - 104 - lo.toNat = (r - 104#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e7, show r - BitVec.ofNat 64 104 = r - 104#64 from rfl]
  rw [region_peel (r - 104#64) (r - 96#64) 8 96 104 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 96#64) (r - 88#64) 8 88 96 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 88#64) (r - 80#64) 8 80 88 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 80#64) (r - 72#64) 8 72 80 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 72#64) (r - 64#64) 8 64 72 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 64#64) (r - 56#64) 8 56 64 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 56#64) (r - 52#64) 4 52 56 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 52#64) (r - 48#64) 4 48 52 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 48#64) (r - 40#64) 8 40 48 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 40#64) (r - 36#64) 4 36 40 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 36#64) (r - 32#64) 4 32 36 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 32#64) (r - 24#64) 8 24 32 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 24#64) (r - 16#64) 8 16 24 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    region_peel (r - 16#64) (r - 8#64) 8 8 16 rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
  simp only [sepConj_assoc]

/-- The caller's KEY words, read-only, in the pieces the entry reads. -/
theorem keyWords_split (K k0 k1 k2 : BitVec 64) :
    (K ↦₆₄ᵣ* [k0, k1, k2]) = ((K ↦₃₂ᵣ k0.extractLsb' 0 32) ∗ ((K + 4#64) ↦₃₂ᵣ k0.extractLsb' 32 32) ∗
      ((K + 8#64) ↦₆₄ᵣ k1) ∗ ((K + 16#64) ↦₃₂ᵣ k2.extractLsb' 0 32) ∗ ((K + 20#64) ↦₃₂ᵣ k2.extractLsb' 32 32)) := by
  rw [pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
    pointsTo64RO_halves, pointsTo64RO_halves (K + 8#64 + 8#64)]
  have e1 : K + 8#64 + 8#64 = K + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : K + 16#64 + 4#64 = K + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]
  simp only [sepConj_assoc]

/-- The stack KEY's words, owned, in the pieces the loop writes. -/
theorem stackKey_split (A w0 w1 w2 : BitVec 64) :
    (A ↦₆₄* [w0, w1, w2]) = ((A ↦₃₂ w0.extractLsb' 0 32) ∗ ((A + 4#64) ↦₃₂ w0.extractLsb' 32 32) ∗
      ((A + 8#64) ↦₆₄ w1) ∗ ((A + 16#64) ↦₆₄ w2)) := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    pointsTo64_halves]
  have e1 : A + 8#64 + 8#64 = A + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1]
  simp only [sepConj_assoc]

end Mem

/-! ## The KEY views: the caller's (read-only) and the stack KEY (owned) -/

section Keys

variable [XHost]

/-- The stack KEY at the loop head: some name, the key's level list and ds list (`instTypeC`'s `KeyIn false`), some
`KEY_NPC` (the function never reads it). -/
def KeySt (A : BitVec 64) (key : NestKey) : SepProp :=
  ∃∗ c : Handle, ∃∗ n : Nat, KeyIn false A ⟨c, key.lvls, key.ds⟩ n

/-- **The stack KEY made from its pieces**. -/
theorem keyIn_mk (A : BitVec 64) (c32 l32 : BitVec 32) (d w2 : BitVec 64) (k : NestKey)
    (hc : c32.toNat = k.cname) (hl : l32.toNat = k.lvls) (hn : (w2.setWidth 32).toNat = k.ds.length)
    (hrd : RdOK A 24) :
    ((A ↦₃₂ c32) ∗ ((A + 4#64) ↦₃₂ l32) ∗ ((A + 8#64) ↦₆₄ d) ∗ ((A + 16#64) ↦₆₄ w2) ∗ HsRO d k.ds) ⊢
      KeyIn false A k (BitVec.setWidth 32 (w2 >>> 32)).toNat := by
  unfold KeyIn
  refine SepProp.entails_trans ?_ (sepExists_intro [join32 c32 l32, d, w2])
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine SepProp.entails_trans ?_ (pure_intro ⟨⟨rfl, ?_, ?_, hn, hrd⟩, rfl⟩)
  · rw [stackKey_split, join32_lo, join32_hi]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    xent
  · show (BitVec.setWidth 32 (join32 c32 l32)).toNat = _
    rw [join32_setWidth]; exact hc
  · show (BitVec.setWidth 32 (join32 c32 l32 >>> 32)).toNat = _
    rw [join32_shr]; exact hl

theorem keySt_entry (A : BitVec 64) (l32 n32 p32 : BitVec 32) (d : BitVec 64) (key : NestKey)
    (hl : l32.toNat = key.lvls) (hn : n32.toNat = key.ds.length) (hrd : RdOK A 24) :
    (memRegion A 4 ∗ ((A + 4#64) ↦₃₂ l32) ∗ ((A + 8#64) ↦₆₄ d) ∗ ((A + 16#64) ↦₃₂ n32) ∗
      ((A + 20#64) ↦₃₂ p32) ∗ HsRO d key.ds) ⊢ KeySt A key := by
  refine SepProp.entails_trans (sepConj_mono_left (memRegion_four A)) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun v => ?_
  unfold KeySt
  refine SepProp.entails_trans ?_ (sepExists_intro v.toNat)
  refine SepProp.entails_trans ?_ (sepExists_intro (BitVec.setWidth 32 (join32 n32 p32 >>> 32)).toNat)
  have e : A + 16#64 + 4#64 = A + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hp : (((A + 16#64) ↦₃₂ n32) ∗ ((A + 20#64) ↦₃₂ p32)) = ((A + 16#64) ↦₆₄ join32 n32 p32) := by
    rw [← e]; exact pts32_pair _ _ _
  refine SepProp.entails_trans ?_ (keyIn_mk A v l32 d (join32 n32 p32) ⟨v.toNat, key.lvls, key.ds⟩ rfl hl
    (by rw [join32_setWidth]; exact hn) hrd)
  rw [← hp]
  xent

/-- The stack KEY given back to the frame (its words as owned bytes; the ds copy into `anyHeap`). -/
theorem keySt_free (A : BitVec 64) (key : NestKey) :
    KeySt A key ⊢ (memRegion A 4 ∗ memRegion (A + 4#64) 4 ∗ memRegion (A + 8#64) 8 ∗ memRegion (A + 16#64) 4 ∗
      memRegion (A + 20#64) 4) ∗ anyHeap := by
  unfold KeySt KeyIn
  refine sepExists_elim fun c => sepExists_elim fun n => sepExists_elim fun kw => ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_elim fun ⟨⟨hl, _⟩, _⟩ => ?_
  match kw, hl with
  | [w0, w1, w2], _ =>
    rw [stackKey_split, pointsTo64_halves (A + 16#64)]
    have e : A + 16#64 + 4#64 = A + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]
    refine SepProp.entails_trans ?_ (sepConj_mono_right (entails_anyHeap (HsRO (([w0, w1, w2] : List _).getD 1 0#64) key.ds)))
    simp only [sepConj_assoc]
    refine sepConj_mono (pointsTo32_memRegion _ _) (sepConj_mono (pointsTo32_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo32_memRegion _ _)
        (sepConj_mono (pointsTo32_memRegion _ _) (entails_refl _)))))

/-- The caller's KEY closed again after the entry's reads. -/
theorem keyRO_close (K k0 k1 k2 : BitVec 64) (key : NestKey)
    (h : ([k0, k1, k2] : List (BitVec 64)).length = 3 ∧ (lo32 [k0, k1, k2] 0).toNat = key.cname ∧
      (hi32 [k0, k1, k2] 0).toNat = key.lvls ∧ (lo32 [k0, k1, k2] 2).toNat = key.ds.length ∧ RdOK K 24) :
    ((K ↦₃₂ᵣ k0.extractLsb' 0 32) ∗ ((K + 4#64) ↦₃₂ᵣ k0.extractLsb' 32 32) ∗ ((K + 8#64) ↦₆₄ᵣ k1) ∗
      ((K + 16#64) ↦₃₂ᵣ k2.extractLsb' 0 32) ∗ ((K + 20#64) ↦₃₂ᵣ k2.extractLsb' 32 32) ∗ HsRO k1 key.ds) ⊢
      KeyRO K key := by
  unfold KeyRO
  refine SepProp.entails_trans ?_ (sepExists_intro [k0, k1, k2])
  refine SepProp.entails_trans ?_ (pure_intro h)
  rw [keyWords_split]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  xent

end Keys

/-! ## The model, one mate at a time -/

section Model

variable (T : TierI) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (hi : Nat) (us : Handle)
  (ds : List Handle)

theorem gg_cons (c : Handle) (cs : List Handle) (grp : List (Handle × Handle)) :
    @nestGrowGroupF2 RState T.I mode fe ctx hi us ds (c :: cs) grp = (do
      let (_, cty) ← @nestInstTypeF2 RState T.I mode fe ctx hi ⟨c, us, ds⟩
      @nestGrowGroupF2 RState T.I mode fe ctx hi us ds cs (grp ++ [(c, cty)])) := rfl

def Done (mates : List Handle) (σ0 : RState) (g0 : List (Handle × Handle)) (i : Nat) (σi : RState)
    (grp : List (Handle × Handle)) : Prop :=
  ∀ v σ', @nestGrowGroupF2 RState T.I mode fe ctx hi us ds (mates.drop i) grp σi = .ok (v, σ') →
    @nestGrowGroupF2 RState T.I mode fe ctx hi us ds mates g0 σ0 = .ok (v, σ')

variable {T mode fe ctx hi us ds}

theorem Done.zero (mates : List Handle) (σ0 : RState) (g0 : List (Handle × Handle)) :
    Done T mode fe ctx hi us ds mates σ0 g0 0 σ0 g0 := by
  intro v σ' h; simpa using h

theorem Done.step {mates : List Handle} {σ0 σi σj : RState} {g0 grp : List (Handle × Handle)} {i nI : Nat}
    {cty : Handle} (hlt : i < mates.length) (hd : Done T mode fe ctx hi us ds mates σ0 g0 i σi grp)
    (hc : @nestInstTypeF2 RState T.I mode fe ctx hi ⟨mates[i], us, ds⟩ σi = .ok ((nI, cty), σj)) :
    Done T mode fe ctx hi us ds mates σ0 g0 (i + 1) σj (grp ++ [(mates[i], cty)]) := by
  intro v σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hlt, gg_cons, ConLecheX86.Prove.F7.RM.bind_ok hc]
  exact h

theorem Done.last {mates : List Handle} {σ0 σn : RState} {g0 grp : List (Handle × Handle)}
    (hd : Done T mode fe ctx hi us ds mates σ0 g0 mates.length σn grp) :
    @nestGrowGroupF2 RState T.I mode fe ctx hi us ds mates g0 σ0 = .ok (grp, σn) :=
  hd grp σn (by rw [List.drop_length]; rfl)

end Model

/-! ## The GRP words -/

/-- The entry words `ws` stand for the group `grp` (`GrpOut`'s facts). -/
def GrpOK (ws : List (BitVec 64)) (grp : List (Handle × Handle)) : Prop :=
  ws.length = grp.length ∧
    ∀ i (hi : i < grp.length), (lo32 ws i).toNat = (grp[i]).1 ∧ (hi32 ws i).toNat = (grp[i]).2

theorem GrpOK.snoc {ws : List (BitVec 64)} {grp : List (Handle × Handle)} (h : GrpOK ws grp) (x y : BitVec 32)
    (c t : Handle) (hx : x.toNat = c) (hy : y.toNat = t) : GrpOK (ws ++ [join32 x y]) (grp ++ [(c, t)]) := by
  obtain ⟨hl, hw⟩ := h
  refine ⟨by simp [hl], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i grp.length with h1 | h1
  · have e1 : (ws ++ [join32 x y]).getD i 0#64 = ws.getD i 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by lia)]
    rw [List.getElem_append_left h1]
    simp only [lo32, hi32, e1]
    exact hw i h1
  · have hi' : i = grp.length := by lia
    subst hi'
    have e1 : (ws ++ [join32 x y]).getD grp.length 0#64 = join32 x y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by lia), hl, Nat.sub_self]; rfl
    rw [List.getElem_append_right (by lia)]
    simp only [lo32, hi32, e1, Nat.sub_self, List.getElem_cons_zero]
    exact ⟨by rw [join32_setWidth]; exact hx, by rw [join32_shr]; exact hy⟩

end ConLecheX86.F2.Prove.F11.Nest.GrowGroup
