import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.Halves
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons words32RO_append)
open ConLecheX86.Prove.F9.Pin (halves words64_halves lends_words32 halves_length)

namespace ConLecheX86.Prove.F11.Iota.LpsSeg

/-! ## Lending two slices of an owned u32 list -/

theorem roplain_words32RO : ∀ (a : BitVec 64) (vs : List (BitVec 32)), ROPlain (a ↦₃₂ᵣ* vs)
  | _, [] => ROPlain.emp
  | a, v :: vs => by
    rw [pointsToWords32RO_cons]
    exact ROPlain.sepConj (ROPlain.pointsTo32RO a v) (roplain_words32RO _ vs)

theorem lends_drop {O L J : SepProp} (h : Lends O (L ∗ J)) : Lends O L := by
  intro hh hO
  obtain ⟨h₁, h₂, hd, he, hp, hl, ⟨la, lb, _, hel, hLa, _⟩, hsub⟩ := h hh hO
  refine ⟨h₁, h₂, hd, he, hp, la, hLa, ⟨fun a c hc => hsub.cells a c ?_, ?_⟩⟩
  · rw [hel]; exact Lend.union_phys_left hc
  · funext a
    have e := congrFun hsub.mapped a
    rw [hel] at e
    simp only [Heap.union, Bool.or_eq_false_iff] at e
    exact e.1

/-- The cells `[i, i + k)` of a read-only u32 list, the rest dropped. -/
theorem slice_out32 (a : BitVec 64) (vs : List (BitVec 32)) (i k : Nat) :
    (a ↦₃₂ᵣ* vs) ⊢ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* (vs.drop i).take k) ∗ anyHeap := by
  by_cases hi : i ≤ vs.length
  · have e := words32RO_append a (vs.take i) ((vs.drop i).take k ++ (vs.drop i).drop k)
    rw [words32RO_append (a + BitVec.ofNat 64 (4 * (vs.take i).length)) ((vs.drop i).take k)
      ((vs.drop i).drop k), List.take_append_drop, List.take_append_drop, List.length_take_of_le hi] at e
    rw [e, sepConj_left_comm]
    exact sepConj_mono_right (entails_anyHeap _)
  · rw [List.drop_eq_nil_of_le (by omega), List.take_nil, pointsToWords32RO_nil, emp_sepConj]
    exact entails_anyHeap _

theorem swap_mid (P Q R S : SepProp) : ((P ∗ Q) ∗ (R ∗ S)) = ((P ∗ R) ∗ (Q ∗ S)) := by
  rw [sepConj_assoc P Q (R ∗ S), sepConj_left_comm Q R S, ← sepConj_assoc P R (Q ∗ S)]

/-- **Two u32 slices of an owned word list, lent read-only** (any `i, k, j, l`: equal, overlapping or apart). -/
theorem lends_two32 (B : BitVec 64) (ws : List (BitVec 64)) (i k j l : Nat) :
    Lends (B ↦₆₄* ws) (((B + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* ((halves ws).drop i).take k) ∗
      ((B + BitVec.ofNat 64 (4 * j)) ↦₃₂ᵣ* ((halves ws).drop j).take l)) := by
  rw [words64_halves]
  refine lends_drop (J := anyHeap ∗ anyHeap) (Lends.mono (Lends.mono (lends_words32 B (halves ws))
    (Lend.dup (roplain_words32RO B (halves ws)))) ?_)
  refine entails_trans (sepConj_mono (slice_out32 B _ i k) (slice_out32 B _ j l)) ?_
  rw [swap_mid]
  exact entails_refl _

/-! ## The contract -/

/-- The ghost: the segment `B ↦₆₄* ws`; slice `a` = `na` u32 cells from cell `ia` (pointer `pa`), slice `b`
likewise. -/
structure LS where
  B : BitVec 64
  ws : List (BitVec 64)
  pa : BitVec 64
  ia : Nat
  na : Nat
  pb : BitVec 64
  ib : Nat
  nb : Nat

/-- Slice `a`. -/
def LS.a (y : LS) : List (BitVec 32) := ((halves y.ws).drop y.ia).take y.na
/-- Slice `b`. -/
def LS.b (y : LS) : List (BitVec 32) := ((halves y.ws).drop y.ib).take y.nb

theorem LS.a_length {y : LS} (h : y.ia + y.na ≤ 2 * y.ws.length) : y.a.length = y.na := by
  simp only [LS.a, List.length_take, List.length_drop, halves_length]; omega

theorem LS.b_length {y : LS} (h : y.ib + y.nb ≤ 2 * y.ws.length) : y.b.length = y.nb := by
  simp only [LS.b, List.length_take, List.length_drop, halves_length]; omega

/-- An empty list sits at any address. -/
theorem addr_any {p q : BitVec 64} {vs : List (BitVec 32)} {n : Nat} (hl : vs.length = n)
    (h : n ≠ 0 → p = q) : (q ↦₃₂ᵣ* vs) = (p ↦₃₂ᵣ* vs) := by
  by_cases hn : n = 0
  · subst hn
    rw [List.length_eq_zero_iff.mp hl]; rfl
  · rw [h hn]

variable [XHost]

/-- The arguments: the registers and where each nonempty slice starts. -/
def LS.args (y : LS) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = y.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 y.na ∧
    t.regs.rdx.toBitVec = y.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 y.nb ∧
    (y.na ≠ 0 → y.pa = y.B + BitVec.ofNat 64 (4 * y.ia)) ∧ (y.nb ≠ 0 → y.pb = y.B + BitVec.ofNat 64 (4 * y.ib)) ∧
    y.ia + y.na ≤ 2 * y.ws.length ∧ y.ib + y.nb ≤ 2 * y.ws.length ∧ y.na < 2 ^ 60 ∧ y.nb < 2 ^ 60

/-- The two slices read-only at their places. -/
def LS.lent (y : LS) : SepProp :=
  ((y.B + BitVec.ofNat 64 (4 * y.ia)) ↦₃₂ᵣ* y.a) ∗ ((y.B + BitVec.ofNat 64 (4 * y.ib)) ↦₃₂ᵣ* y.b)

/-- `lps_eq` on the two slices, lent. -/
def lentC : Contract LS where
  pre y _ := y.lent
  args := LS.args
  post y _ _ := y.lent
  res y t s := s.regs.rax.toBitVec = (if y.a = y.b then 1#64 else 0#64) ∧ ConLecheX86.Prove.F9.LpsEq.Untouched t s
  acc y _ := RdOK y.pa (4 * y.na) ∧ RdOK y.pb (4 * y.nb)

theorem lentC_meets {e : Int64} (h : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 e) : lentC.Meets 0 e := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hdi, hsi, hdx, hcx, hpa, hpb, hA, hB, h60a, h60b⟩ := hargs
  have ea := addr_any (LS.a_length hA) hpa
  have eb := addr_any (LS.b_length hB) hpb
  refine ⟨⟨y.pa, y.pb, y.a, y.b⟩, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show y.lent ⊢ _
    rw [LS.lent, ea, eb, sepConj_emp]
    exact entails_refl _
  · refine ⟨hdi, ?_, hdx, ?_, ?_, ?_⟩
    · show _ = BitVec.ofNat 64 y.a.length; rw [hsi, LS.a_length hA]
    · show _ = BitVec.ofNat 64 y.b.length; rw [hcx, LS.b_length hB]
    · show y.a.length < _; rw [LS.a_length hA]; exact h60a
    · show y.b.length < _; rw [LS.b_length hB]; exact h60b
  · show RdOK _ (4 * y.a.length) ∧ RdOK _ (4 * y.b.length)
    rw [LS.a_length hA, LS.b_length hB]; exact hacc
  · intro s
    show _ ∗ emp ⊢ y.lent
    rw [sepConj_emp, LS.lent, ea, eb]
    exact entails_refl _
  · intro s hr; exact hr
  · intro a s he; exact he.elim

/-- **`lps_eq` on two slices of one owned word list**: `pre`/`post` the list (and `emp`), the answer whether the
two slices are equal. -/
def segC : Contract LS := lendC lentC (fun y _ => y.B ↦₆₄* y.ws) (fun _ _ => emp) (fun _ _ _ => emp)

theorem seg_meets {e : Int64} (h : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 e) : segC.Meets 0 e :=
  meets_lend (lentC_meets h) (fun y _ => y.B ↦₆₄* y.ws) (fun y _ => y.lent) _ _
    (fun y _ => lends_two32 y.B y.ws y.ia y.na y.ib y.nb)
    (fun _ _ => by rw [sepConj_emp]; exact SepProp.entails_refl _)
    (fun _ _ _ => by rw [emp_sepConj]; exact entails_anyHeap _) (fun _ _ _ => NoRO.emp)

end ConLecheX86.Prove.F11.Iota.LpsSeg
