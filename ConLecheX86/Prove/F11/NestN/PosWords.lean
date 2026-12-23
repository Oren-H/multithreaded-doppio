import ConLecheX86.Prove.F11.NestN.PosOuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11 (lo32 hi32)
open ConLecheX86.Prove.F11.Nest (OutsCells nkCode)

namespace ConLecheX86.Prove.F11.NestN.Nctx

variable [XHost]

/-! ## Two words of an owned word list -/

/-- A word list cut after its first two words. -/
theorem words64_two (a w0 kp : BitVec 64) (ws : List (BitVec 64)) :
    (a ↦₆₄* (w0 :: kp :: ws)) = ((a ↦₆₄* [w0, kp]) ∗ ((a + 16#64) ↦₆₄* ws)) := by
  have h16 : a + 8#64 + 8#64 = a + 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt; omega
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_nil, sepConj_emp, h16, sepConj_assoc]

/-! ## The kinds arrays -/

/-- **The kinds arrays of the OUTS entries**, each at the pointer word of its entry (word `2 j + 1`), the
entries' own 16 bytes left out. -/
def OutsKA : List (BitVec 64) → List (List NestFieldKind × Handle) → SepProp
  | _, [] => emp
  | ow, e :: es =>
      ConLecheX86.Prove.F9.pointsToWords32RO (ow.getD 1 0#64) (e.1.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
        OutsKA (ow.drop 2) es

@[simp] theorem outsKA_nil (ow : List (BitVec 64)) : OutsKA ow [] = emp := rfl

theorem outsKA_cons2 (w0 kp : BitVec 64) (rest : List (BitVec 64))
    (ks : List NestFieldKind) (closed : Handle) (es : List (List NestFieldKind × Handle)) :
    OutsKA (w0 :: kp :: rest) ((ks, closed) :: es) =
      (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
        OutsKA rest es) := rfl

/-! ## The pure facts the two forms share -/

/-- What `ib_abs_ctor_sorts` reads from the words: the closed handle and the field count of every entry. -/
def OutsW (ow : List (BitVec 64)) (L : List (List NestFieldKind × Handle)) : Prop :=
  ow.length = 2 * L.length ∧
    ∀ j, (hj : j < L.length) → (lo32 ow (2 * j)).toNat = L[j].2 ∧
      (hi32 ow (2 * j)).toNat = L[j].1.length ∧
      WrOK (ow.getD (2 * j + 1) 0#64) (4 * L[j].1.length)

/-- Word `2 (j + 1)` of a list is word `2 j` of its tail's tail. -/
theorem getD_shift2 (w0 kp : BitVec 64) (rest : List (BitVec 64)) (j : Nat) :
    (w0 :: kp :: rest).getD (2 * (j + 1)) 0#64 = rest.getD (2 * j) 0#64 := by
  rw [show 2 * (j + 1) = (2 * j) + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]

/-- Word `2 (j + 1) + 1` of a list is word `2 j + 1` of its tail's tail (the kinds pointer). -/
theorem getD_shift2' (w0 kp : BitVec 64) (rest : List (BitVec 64)) (j : Nat) :
    (w0 :: kp :: rest).getD (2 * (j + 1) + 1) 0#64 = rest.getD (2 * j + 1) 0#64 := by
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]

/-- Word `1` of a list is its second word. -/
theorem getD_one (w0 kp : BitVec 64) (rest : List (BitVec 64)) :
    (w0 :: kp :: rest).getD (2 * 0 + 1) 0#64 = kp := rfl

theorem lo32_shift2 (w0 kp : BitVec 64) (rest : List (BitVec 64)) (j : Nat) :
    lo32 (w0 :: kp :: rest) (2 * (j + 1)) = lo32 rest (2 * j) :=
  congrArg (BitVec.setWidth 32) (getD_shift2 w0 kp rest j)

theorem hi32_shift2 (w0 kp : BitVec 64) (rest : List (BitVec 64)) (j : Nat) :
    hi32 (w0 :: kp :: rest) (2 * (j + 1)) = hi32 rest (2 * j) := by
  show BitVec.setWidth 32 ((w0 :: kp :: rest).getD (2 * (j + 1)) 0#64 >>> 32)
      = BitVec.setWidth 32 (rest.getD (2 * j) 0#64 >>> 32)
  rw [getD_shift2]

theorem lo32_head (w0 kp : BitVec 64) (rest : List (BitVec 64)) :
    lo32 (w0 :: kp :: rest) 0 = lo32 [w0, kp] 0 := rfl

theorem hi32_head (w0 kp : BitVec 64) (rest : List (BitVec 64)) :
    hi32 (w0 :: kp :: rest) 0 = hi32 [w0, kp] 0 := rfl

theorem outsW_cons (w0 kp : BitVec 64) (rest : List (BitVec 64)) (e : List NestFieldKind × Handle)
    (es : List (List NestFieldKind × Handle))
    (h1 : (lo32 [w0, kp] 0).toNat = e.2) (h2 : (hi32 [w0, kp] 0).toNat = e.1.length)
    (h3 : WrOK kp (4 * e.1.length))
    (h : OutsW rest es) :
    OutsW (w0 :: kp :: rest) (e :: es) := by
  obtain ⟨hlen, hj⟩ := h
  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
  intro j hjlt
  match j with
  | 0 =>
    rw [Nat.mul_zero, lo32_head, hi32_head, show (0 : Nat) + 1 = 2 * 0 + 1 from rfl, getD_one]
    exact ⟨h1, h2, h3⟩
  | j + 1 =>
    rw [lo32_shift2, hi32_shift2, getD_shift2']
    have hjl : j < es.length := by simp only [List.length_cons] at hjlt; omega
    simpa only [List.getElem_cons_succ] using hj j hjl

theorem outsW_tail (w0 kp : BitVec 64) (rest : List (BitVec 64))
    (e : List NestFieldKind × Handle) (es : List (List NestFieldKind × Handle))
    (h : OutsW (w0 :: kp :: rest) (e :: es)) : OutsW rest es := by
  obtain ⟨hlen, hj⟩ := h
  refine ⟨by simp only [List.length_cons] at hlen; omega, ?_⟩
  intro j hjl
  have h := hj (j + 1) (by simp only [List.length_cons]; omega)
  rwa [lo32_shift2, hi32_shift2, getD_shift2', List.getElem_cons_succ] at h

/-! ## The two steps -/

/-- **The OUTS array as words**: the entries' 16-byte pairs as one flat word list, the kinds arrays parked. -/
theorem outsCells_to_words :
    ∀ (L : List (List NestFieldKind × Handle)) (O : BitVec 64),
      OutsCells O L ⊢ ∃∗ ow : List (BitVec 64), ⌜OutsW ow L⌝ ∗ (O ↦₆₄* ow) ∗ OutsKA ow L
  | [], O => by
    show OutsCells O [] ⊢ _
    refine Entails.sepExists_right [] ?_
    show emp ⊢ ⌜OutsW [] []⌝ ∗ (O ↦₆₄* []) ∗ OutsKA [] []
    rw [pointsToWords64_nil, outsKA_nil, sepConj_emp]
    exact Entails.pure_right ⟨rfl, fun j hj => absurd hj (by simp)⟩ (SepProp.entails_refl _)
  | (ks, closed) :: es, O => by
    show (∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
        ⌜(lo32 [w0, kp] 0).toNat = closed ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧
          WrOK kp (4 * ks.length)⌝ ∗
          (O ↦₆₄* [w0, kp]) ∗
            ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
              OutsCells (O + 16#64) es) ⊢ _
    refine sepExists_elim (fun w0 => ?_)
    refine sepExists_elim (fun kp => ?_)
    refine Entails.pure_left (fun hp => ?_)
    obtain ⟨h1, h2, h3⟩ := hp
    have ih := outsCells_to_words es (O + 16#64)
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right ih)) ?_
    rw [sepConj_sepExists, sepConj_sepExists]
    refine sepExists_elim (fun ow => ?_)
    rw [sepConj_pure_left_comm, sepConj_pure_left_comm]
    refine Entails.pure_left (fun hw => ?_)
    refine Entails.sepExists_right (w0 :: kp :: ow) ?_
    refine Entails.pure_right (outsW_cons w0 kp ow (ks, closed) es h1 h2 h3 hw) ?_
    rw [outsKA_cons2]
    rw [words64_two O w0 kp ow, sepConj_assoc, sepConj_left_comm ((O + 16#64) ↦₆₄* ow)]
    xent

/-- **The OUTS array from its words**: the step back, with the kinds arrays. -/
theorem outsCells_of_words :
    ∀ (L : List (List NestFieldKind × Handle)) (ow : List (BitVec 64)) (O : BitVec 64),
      OutsW ow L → (O ↦₆₄* ow) ∗ OutsKA ow L ⊢ OutsCells O L
  | [], ow, O, hw => by
    obtain ⟨hlen, -⟩ := hw
    have : ow = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst this
    show _ ⊢ OutsCells O []
    show _ ⊢ emp
    rw [pointsToWords64_nil, outsKA_nil, sepConj_emp]
    exact SepProp.entails_refl _
  | (ks, closed) :: es, ow, O, hw => by
    have hlen := hw.1
    rcases ow with _ | ⟨w0, tl⟩
    · exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega
    rcases tl with _ | ⟨kp, rest⟩
    · exfalso; simp only [List.length_cons, List.length_nil] at hlen; omega
    have h0 := hw.2 0 (by simp)
    rw [Nat.mul_zero, List.getElem_cons_zero, lo32_head, hi32_head,
      show (0 : Nat) + 1 = 2 * 0 + 1 from rfl, getD_one] at h0
    have ih := outsCells_of_words es rest (O + 16#64) (outsW_tail w0 kp rest (ks, closed) es hw)
    show _ ⊢ ∃∗ w0' : BitVec 64, ∃∗ kp' : BitVec 64,
        ⌜(lo32 [w0', kp'] 0).toNat = closed ∧ (hi32 [w0', kp'] 0).toNat = ks.length ∧
          WrOK kp' (4 * ks.length)⌝ ∗
          (O ↦₆₄* [w0', kp']) ∗
            ConLecheX86.Prove.F9.pointsToWords32RO kp' (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
              OutsCells (O + 16#64) es
    refine Entails.sepExists_right w0 (Entails.sepExists_right kp ?_)
    refine Entails.pure_right ⟨h0.1, h0.2.1, h0.2.2⟩ ?_
    rw [outsKA_cons2, words64_two]
    refine SepProp.entails_trans (by xent) (sepConj_mono_right (sepConj_mono_right ?_))
    exact ih

end ConLecheX86.Prove.F11.NestN.Nctx
