import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.G4.Part144.MtRO
import ConLecheX86.Prove.F11.G4.Part144.MtModel
import ConLecheX86.Prove.F11.G4.Part144.MtGiveBack238
import ConLecheX86.Prove.F11.G4.Part144.MtRConclB
import ConLecheX86.Prove.F11.G4.Part144.MtRLoopB
import ConLecheX86.Prove.F11.G4.Part144.MtIhsStep153

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-! ## The model's `recs` list, one field at a time -/

omit [XHost] in
/-- **The KIND word's low half is zero exactly for an ordinary field**: `kindWord .ordinary = 0` and
`kindWord (.recursive t n) = (t + 1) + n·2³²`, whose low half is `t + 1 ≠ 0` because `KindsOK` bounds
`t + 1 < 2³²`. -/
theorem kind_lo_toNat_eq_zero_iff {k : ClassField}
    (hk : ∀ t n, k = .recursive t n → t + 1 < 2 ^ 32 ∧ n < 2 ^ 32) :
    (BitVec.extractLsb' 0 32 (kindWord k)).toNat = 0 ↔ k = .ordinary := by
  have key : ∀ m : Nat, (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m)).toNat = m % 2 ^ 64 % 2 ^ 32 := by
    intro m
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  cases k with
  | ordinary =>
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    have h0 : (BitVec.extractLsb' 0 32 (kindWord ClassField.ordinary)).toNat
        = 0 % 2 ^ 64 % 2 ^ 32 := key 0
    omega
  | recursive t n =>
    obtain ⟨ht, _⟩ := hk t n rfl
    refine ⟨fun h => ?_, fun h => absurd h (by intro hc; exact ClassField.noConfusion hc)⟩
    exfalso
    have h' : (BitVec.extractLsb' 0 32 (kindWord (ClassField.recursive t n))).toNat
        = ((t + 1) + n * 2 ^ 32) % 2 ^ 64 % 2 ^ 32 := key _
    omega

omit [XHost] in
/-- **The KIND word of a recursive field, low half**: `t + 1`, under `KindsOK`'s bound. Stated over
`.toNat`: the BitVec form is proved by `simp [kindWord]` or `rfl` only at the price of
`(kernel) deep recursion detected`. -/
theorem kind_lo_recursive {t n : Nat} (ht : t + 1 < 2 ^ 32) (hn : n < 2 ^ 32) :
    (BitVec.extractLsb' 0 32 (kindWord (ClassField.recursive t n))).toNat = t + 1 := by
  have key : ∀ m : Nat, (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m)).toNat = m % 2 ^ 64 % 2 ^ 32 := by
    intro m
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have h' : (BitVec.extractLsb' 0 32 (kindWord (ClassField.recursive t n))).toNat
      = ((t + 1) + n * 2 ^ 32) % 2 ^ 64 % 2 ^ 32 := key _
  omega

omit [XHost] in
/-- **The KIND word of a recursive field, high half**: the telescope length `n`. -/
theorem kind_hi_recursive {t n : Nat} (ht : t + 1 < 2 ^ 32) (hn : n < 2 ^ 32) :
    (BitVec.extractLsb' 32 32 (kindWord (ClassField.recursive t n))).toNat = n := by
  have key : ∀ m : Nat,
      (BitVec.extractLsb' 32 32 (BitVec.ofNat 64 m)).toNat = m % 2 ^ 64 / 2 ^ 32 % 2 ^ 32 := by
    intro m
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h' : (BitVec.extractLsb' 32 32 (kindWord (ClassField.recursive t n))).toNat
      = ((t + 1) + n * 2 ^ 32) % 2 ^ 64 / 2 ^ 32 % 2 ^ 32 := key _
  omega

omit [XHost] in
/-- A prefix: the recursive fields among the first `m` are a prefix of those among the first `n`. -/
theorem recsUpto_prefix (x : ClassCtor) : ∀ {m n : Nat}, m ≤ n →
    ∃ r, recsUpto x n = recsUpto x m ++ r := by
  intro m n h
  induction n with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; simp⟩
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · obtain ⟨r, hr⟩ := ih (by omega)
      rw [recsUpto_succ]
      cases hk : x.kinds.getD n ClassField.ordinary with
      | ordinary => exact ⟨r, by rw [hr]; simp⟩
      | recursive t tele => exact ⟨r ++ [(n, t, tele)], by rw [hr, List.append_assoc]⟩
    · exact ⟨[], by rw [show m = n + 1 by omega]; simp⟩

omit [XHost] in
/-- **At most one entry per field**: `l` never runs ahead of `i`. The `r8` of every call in the body is
`d + nF + l`, and `mtSig.regs` bounds only `d + 2 nF`, so this is what makes that sum fit. -/
theorem recsUpto_length_le (x : ClassCtor) : ∀ n : Nat, (recsUpto x n).length ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [recsUpto_succ]
    cases hk : x.kinds.getD n ClassField.ordinary with
    | ordinary => simpa using Nat.le_succ_of_le ih
    | recursive t tele =>
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

omit [XHost] in
/-- **An ordinary field adds nothing to `recs`**: the loop's `l` and `ihs` are unchanged. -/
theorem recsUpto_ordinary {x : ClassCtor} {n : Nat} (h : x.kinds.getD n .ordinary = .ordinary) :
    recsUpto x (n + 1) = recsUpto x n := by
  rw [recsUpto_succ, h]; simp

omit [XHost] in
/-- **A recursive field adds its entry**, so `l` grows by one. -/
theorem recsUpto_recursive {x : ClassCtor} {n t tele : Nat}
    (h : x.kinds.getD n .ordinary = .recursive t tele) :
    recsUpto x (n + 1) = recsUpto x n ++ [(n, t, tele)] := by
  rw [recsUpto_succ, h]

omit [XHost] in
/-- **The entry `IDone.step` asks for**: at the position `l = |recsUpto x i|` the model's own list holds the
entry of field `i`, as soon as field `i` is recursive and `i < nF`. -/
theorem recsOf_getElem_of_recursive {x : ClassCtor} {i t tele : Nat} (hi : i < x.nF)
    (h : x.kinds.getD i .ordinary = .recursive t tele) :
    (recsOf x)[(recsUpto x i).length]? = some (i, t, tele) := by
  obtain ⟨r, hr⟩ := recsUpto_prefix x (m := i + 1) (n := x.nF) (by omega)
  have e : recsOf x = (recsUpto x i ++ [(i, t, tele)]) ++ r := by
    rw [show recsOf x = recsUpto x x.nF from rfl, hr, recsUpto_recursive h]
  rw [e, List.append_assoc, List.getElem?_append_right (by omega), Nat.sub_self]
  rfl

omit [XHost] in
/-- **The six scratch slots of the frame, as six regions at their own addresses.** `LoopSlots` ends in the
aggregate `cellsDown (rsp+56) 6` and the stepper writes into a region, not into the
aggregate. This is ONE equation, so the aggregate is opened by a `rw` of this one factor: a
`simp only [cellsDown]` over the block's whole assertion does not finish in 95 s, because the assertion here
also carries the CCT's cells and the KIND array's `take`/`drop` split and simp traverses all of it. -/
theorem cellsDown6 (q : BitVec 64) :
    cellsDown q 6 = (memRegion q 8 ∗ memRegion (q + 8#64) 8 ∗ memRegion (q + 16#64) 8 ∗
      memRegion (q + 24#64) 8 ∗ memRegion (q + 32#64) 8 ∗ memRegion (q + 40#64) 8) := by
  simp only [cellsDown, sepConj_emp]
  rw [show q + 8#64 + 8#64 = q + 16#64 by bv_omega,
    show q + 16#64 + 8#64 = q + 24#64 by bv_omega,
    show q + 24#64 + 8#64 = q + 32#64 by bv_omega,
    show q + 32#64 + 8#64 = q + 40#64 by bv_omega]

/-- A give-up's memory: everything but the caller's own frame absorbed. Each region of the project states
this one locally (`end_any` in five modules, `end_any_mtE` in `MtREntry`, `end_any_mtC` in `MtRConcl`);
importing another region's copy would tie this module's build to that region's. -/
theorem end_any_mtL {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
