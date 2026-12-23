import ConLecheX86.Prove.F11.Iota.LpsSeg

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons words32RO_append)
open ConLecheX86.Prove.F9.Pin (halves words64_halves lends_words32 halves_length)

namespace ConLecheX86.Prove.F11.Iota.LpsSeg

/-! ## Lending one slice of each of two owned u32 lists -/

theorem lends_one32 (B : BitVec 64) (ws : List (BitVec 64)) (i k : Nat) :
    Lends (B ↦₆₄* ws) ((B + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* ((halves ws).drop i).take k) := by
  rw [words64_halves]
  exact lends_drop (J := anyHeap) (Lends.mono (lends_words32 B (halves ws)) (slice_out32 B _ i k))

/-- **One slice of each of two owned word lists, lent read-only.** -/
theorem lends_each32 (Ba : BitVec 64) (wa : List (BitVec 64)) (ia na : Nat)
    (Bb : BitVec 64) (wb : List (BitVec 64)) (ib nb : Nat) :
    Lends ((Ba ↦₆₄* wa) ∗ (Bb ↦₆₄* wb))
      (((Ba + BitVec.ofNat 64 (4 * ia)) ↦₃₂ᵣ* ((halves wa).drop ia).take na) ∗
        ((Bb + BitVec.ofNat 64 (4 * ib)) ↦₃₂ᵣ* ((halves wb).drop ib).take nb)) :=
  Lends.sepConj (lends_one32 Ba wa ia na) (lends_one32 Bb wb ib nb)

/-! ## The contract -/

/-- The ghost: the segments `Ba ↦₆₄* wa` and `Bb ↦₆₄* wb`; slice `a` = `na` u32 cells from cell `ia` of the
first (pointer `pa`), slice `b` = `nb` u32 cells from cell `ib` of the second (pointer `pb`). -/
structure LS2 where
  Ba : BitVec 64
  wa : List (BitVec 64)
  pa : BitVec 64
  ia : Nat
  na : Nat
  Bb : BitVec 64
  wb : List (BitVec 64)
  pb : BitVec 64
  ib : Nat
  nb : Nat

/-- Slice `a`, of the first segment. -/
def LS2.a (y : LS2) : List (BitVec 32) := ((halves y.wa).drop y.ia).take y.na
/-- Slice `b`, of the second segment. -/
def LS2.b (y : LS2) : List (BitVec 32) := ((halves y.wb).drop y.ib).take y.nb

theorem LS2.a_length {y : LS2} (h : y.ia + y.na ≤ 2 * y.wa.length) : y.a.length = y.na := by
  simp only [LS2.a, List.length_take, List.length_drop, halves_length]; omega

theorem LS2.b_length {y : LS2} (h : y.ib + y.nb ≤ 2 * y.wb.length) : y.b.length = y.nb := by
  simp only [LS2.b, List.length_take, List.length_drop, halves_length]; omega

variable [XHost]

/-- The arguments: the registers and where each nonempty slice starts. -/
def LS2.args (y : LS2) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = y.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 y.na ∧
    t.regs.rdx.toBitVec = y.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 y.nb ∧
    (y.na ≠ 0 → y.pa = y.Ba + BitVec.ofNat 64 (4 * y.ia)) ∧
    (y.nb ≠ 0 → y.pb = y.Bb + BitVec.ofNat 64 (4 * y.ib)) ∧
    y.ia + y.na ≤ 2 * y.wa.length ∧ y.ib + y.nb ≤ 2 * y.wb.length ∧ y.na < 2 ^ 60 ∧ y.nb < 2 ^ 60

/-- The two slices read-only at their places. -/
def LS2.lent (y : LS2) : SepProp :=
  ((y.Ba + BitVec.ofNat 64 (4 * y.ia)) ↦₃₂ᵣ* y.a) ∗ ((y.Bb + BitVec.ofNat 64 (4 * y.ib)) ↦₃₂ᵣ* y.b)

/-- `lps_eq` on the two slices, lent. -/
def lentC2 : Contract LS2 where
  pre y _ := y.lent
  args := LS2.args
  post y _ _ := y.lent
  res y t s := s.regs.rax.toBitVec = (if y.a = y.b then 1#64 else 0#64) ∧ ConLecheX86.Prove.F9.LpsEq.Untouched t s
  acc y _ := RdOK y.pa (4 * y.na) ∧ RdOK y.pb (4 * y.nb)

theorem lentC2_meets {e : Int64} (h : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 e) : lentC2.Meets 0 e := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hdi, hsi, hdx, hcx, hpa, hpb, hA, hB, h60a, h60b⟩ := hargs
  have ea := addr_any (LS2.a_length hA) hpa
  have eb := addr_any (LS2.b_length hB) hpb
  refine ⟨⟨y.pa, y.pb, y.a, y.b⟩, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show y.lent ⊢ _
    rw [LS2.lent, ea, eb, sepConj_emp]
    exact entails_refl _
  · refine ⟨hdi, ?_, hdx, ?_, ?_, ?_⟩
    · show _ = BitVec.ofNat 64 y.a.length; rw [hsi, LS2.a_length hA]
    · show _ = BitVec.ofNat 64 y.b.length; rw [hcx, LS2.b_length hB]
    · show y.a.length < _; rw [LS2.a_length hA]; exact h60a
    · show y.b.length < _; rw [LS2.b_length hB]; exact h60b
  · show RdOK _ (4 * y.a.length) ∧ RdOK _ (4 * y.b.length)
    rw [LS2.a_length hA, LS2.b_length hB]; exact hacc
  · intro s
    show _ ∗ emp ⊢ y.lent
    rw [sepConj_emp, LS2.lent, ea, eb]
    exact entails_refl _
  · intro s hr; exact hr
  · intro a s he; exact he.elim

/-- **`lps_eq` on one slice of each of two owned word lists**: `pre`/`post` the two lists (and `emp`), the
answer whether the two slices are equal. -/
def segC2 : Contract LS2 :=
  lendC lentC2 (fun y _ => (y.Ba ↦₆₄* y.wa) ∗ (y.Bb ↦₆₄* y.wb)) (fun _ _ => emp) (fun _ _ _ => emp)

theorem seg2_meets {e : Int64} (h : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 e) : segC2.Meets 0 e :=
  meets_lend (lentC2_meets h) (fun y _ => (y.Ba ↦₆₄* y.wa) ∗ (y.Bb ↦₆₄* y.wb)) (fun y _ => y.lent) _ _
    (fun y _ => lends_each32 y.Ba y.wa y.ia y.na y.Bb y.wb y.ib y.nb)
    (fun _ _ => by rw [sepConj_emp]; exact SepProp.entails_refl _)
    (fun _ _ _ => by rw [emp_sepConj]; exact entails_anyHeap _) (fun _ _ _ => NoRO.emp)

end ConLecheX86.Prove.F11.Iota.LpsSeg
