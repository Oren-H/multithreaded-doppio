import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinC
import ConLecheX86.Pilot.WordArrays
import X86WP.Heap.Words
import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.Prove.F11.InstPisWith
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code)

/-! ## The code from the JoinC point -/

def jcCode : Program := ⸨prog|
  movq 24(%r12), %rdi
  movl 8(%r12), %esi
  movl %eax, %edx
  callq ib_inst_pis_with
  testq %rax, %rax
  je cl_exhausted
  movq 48(%rsp), %rcx
  movl 0(%rcx), %edx
  movl %edx, 0(%r13)
  movl 8(%rcx), %edx
  movl %edx, 4(%r13)
  movl %eax, 8(%r13)
  movq 104(%rsp), %rax
  movl %eax, 12(%r13)
  movq 96(%rsp), %rax
  movq %rax, 16(%r13)
  addq $24, %r13
  addq $1, %rbp
  jmp ib_classes_ctors__ctor⸩

theorem jc_append_toNat (a b : BitVec 32) : (b ++ a).toNat = a.toNat + b.toNat * 2 ^ 32 := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt a.isLt]
  lia

theorem jc_lo (a b : BitVec 32) : BitVec.setWidth 32 (b ++ a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, jc_append_toNat]
  have := a.isLt
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]

theorem jc_hi (a b : BitVec 32) : BitVec.setWidth 32 ((b ++ a) >>> 32) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, jc_append_toNat, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt
  rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by lia)]
  lia

theorem jc_xlo (a b : BitVec 32) : (b ++ a).extractLsb' 0 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, jc_append_toNat, Nat.shiftRight_zero]
  have := a.isLt; lia

theorem jc_xhi (a b : BitVec 32) : (b ++ a).extractLsb' 32 32 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, jc_append_toNat, Nat.shiftRight_eq_div_pow]
  have := a.isLt; have := b.isLt
  rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by lia)]
  lia

theorem jc_cct_cells (r : BitVec 64) :
    memRegion r 24 = memRegion r 4 ∗ (memRegion (r + 4#64) 4 ∗ (memRegion (r + 8#64) 4 ∗
      (memRegion (r + 12#64) 4 ∗ memRegion (r + 16#64) 8))) := by
  have h1 : memRegion r 24 = memRegion r 4 ∗ memRegion (r + BitVec.ofNat 64 4) 20 :=
    memRegion_split r 4 20 (by decide)
  have h2 : memRegion (r + 4#64) 20 = memRegion (r + 4#64) 4 ∗ memRegion (r + 4#64 + BitVec.ofNat 64 4) 16 :=
    memRegion_split _ 4 16 (by decide)
  have h3 : memRegion (r + 8#64) 16 = memRegion (r + 8#64) 4 ∗ memRegion (r + 8#64 + BitVec.ofNat 64 4) 12 :=
    memRegion_split _ 4 12 (by decide)
  have h4 : memRegion (r + 12#64) 12 = memRegion (r + 12#64) 4 ∗ memRegion (r + 12#64 + BitVec.ofNat 64 4) 8 :=
    memRegion_split _ 4 8 (by decide)
  have e2 : r + 4#64 + BitVec.ofNat 64 4 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 8#64 + BitVec.ofNat 64 4 = r + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 12#64 + BitVec.ofNat 64 4 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  rw [h1, h2, h3, h4]

theorem jc_cct_words (r : BitVec 64) (a b c d : BitVec 32) (w : BitVec 64) :
    ((r ↦₃₂ a) ∗ (((r + 4#64) ↦₃₂ b) ∗ (((r + 8#64) ↦₃₂ c) ∗ (((r + 12#64) ↦₃₂ d) ∗ ((r + 16#64) ↦₆₄ w))))) =
      (r ↦₆₄* [b ++ a, d ++ c, w]) := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    pointsTo64_halves r, pointsTo64_halves (r + 8#64), jc_xlo, jc_xhi, jc_xlo, jc_xhi]
  have e1 : r + 8#64 + 4#64 = r + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 8#64 + 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, sepConj_assoc, sepConj_assoc]

/-- Two adjacent regions are one. -/
theorem jc_join (a b : BitVec 64) (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) (h : n + m ≤ 2 ^ 64) :
    memRegion a n ∗ memRegion b m = memRegion a (n + m) := by
  subst hb; rw [memRegion_split a n m h]

theorem jc_pt_region (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [memRegion_eight]; exact sepExists_intro (P := fun v => a ↦₆₄ v) v

theorem jc_words_region (a : BitVec 64) : ∀ (ws : List (BitVec 64)), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | w :: ws, hl => by
    simp only [List.length_cons] at hl
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia,
      memRegion_split a 8 _ (by lia)]
    exact sepConj_mono (jc_pt_region a w) (jc_words_region _ ws (by lia))

theorem jc_pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem jc_words32_region : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, hl => by
    simp only [List.length_cons] at hl
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 _ (by lia)]
    exact sepConj_mono (jc_pts32_region a v) (jc_words32_region vs _ (by lia))

/-- The slots `48(b) ... 112(b)` given back as any bytes. -/
theorem jc_slots_close (b v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64) :
    ((b + 48#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 64#64) ↦₆₄ v3) ∗ ((b + 72#64) ↦₆₄ v4) ∗
      ((b + 80#64) ↦₆₄ v5) ∗ ((b + 88#64) ↦₆₄ v6) ∗ ((b + 96#64) ↦₆₄ v7) ∗ ((b + 104#64) ↦₆₄ v8) ∗
      ((b + 112#64) ↦₆₄ v9) ⊢ memRegion (b + 48#64) 72 := by
  have e : ((b + 48#64) ↦₆₄* [v1, v2, v3, v4, v5, v6, v7, v8, v9]) =
      ((b + 48#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 64#64) ↦₆₄ v3) ∗ ((b + 72#64) ↦₆₄ v4) ∗
      ((b + 80#64) ↦₆₄ v5) ∗ ((b + 88#64) ↦₆₄ v6) ∗ ((b + 96#64) ↦₆₄ v7) ∗ ((b + 104#64) ↦₆₄ v8) ∗
      ((b + 112#64) ↦₆₄ v9) := by
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    have a1 : b + 48#64 + 8#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a2 : b + 56#64 + 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a3 : b + 64#64 + 8#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a4 : b + 72#64 + 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a5 : b + 80#64 + 8#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a6 : b + 88#64 + 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a7 : b + 96#64 + 8#64 = b + 104#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a8 : b + 104#64 + 8#64 = b + 112#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [a1, a2, a3, a4, a5, a6, a7, a8]
  rw [← e]
  exact jc_words_region _ _ (by simp)

/-- Two adjacent regions are one (Nat form). -/
theorem jc_join' (a b : BitVec 64) (n m : Nat) (hb : b.toNat = a.toNat + n) (h : a.toNat + n + m ≤ 2 ^ 64) :
    memRegion a n ∗ memRegion b m = memRegion a (n + m) := by
  have hbl := b.isLt
  refine jc_join a b n m (BitVec.eq_of_toNat_eq ?_) (by lia)
  rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]

theorem jc_toNat_add {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- **The room after the es list, as three records** (the es list, the KIND words, the CX), any bytes between and
after them (the fvs list, the callees' room bytes). -/
theorem jc_tail (E KA F CX rtB rtC rt2 : BitVec 64) (ew kws cw : List (BitVec 64)) (vs : List (BitVec 32))
    (nn nf : Nat) (hew : ew.length ≤ nn) (hE : E.toNat + 8 + 8 * nn ≤ rtB.toNat) (hvs : vs.length = nf)
    (hk : kws.length = nf) (hc : cw.length = 8) (hKC : KA.toNat + 8 * nf ≤ CX.toNat) (hCX : CX.toNat + 64 ≤ rtB.toNat)
    (h1 : rtB.toNat ≤ rtC.toNat) (h2 : rtC.toNat ≤ rt2.toNat) :
    (E ↦₆₄* ew) ∗ memRegion (E + BitVec.ofNat 64 (8 * ew.length)) (8 + 8 * nn - 8 * ew.length) ∗
      RoomWith (E + BitVec.ofNat 64 (8 + 8 * nn)) KA F (4 * nf) (IbList F vs) ∗ (KA ↦₆₄* kws) ∗
      memRegion (KA + BitVec.ofNat 64 (8 * nf)) (CX.toNat - KA.toNat - 8 * nf) ∗ (CX ↦₆₄* cw) ∗
      memRegion (CX + 64#64) (rtB.toNat - (CX + 64#64).toNat) ∗ memRegion rtB (rtC.toNat - rtB.toNat) ∗
      memRegion rtC (rt2.toNat - rtC.toNat) ⊢ RoomRecs E rt2 [(E, ew), (KA, kws), (CX, cw)] := by
  have hrt2 := rt2.isLt
  have eE8 : (E + BitVec.ofNat 64 (8 + 8 * nn)).toNat = E.toNat + 8 + 8 * nn := by
    rw [jc_toNat_add (by lia)]; lia
  have eEw : (E + BitVec.ofNat 64 (8 * ew.length)).toNat = E.toNat + 8 * ew.length := jc_toNat_add (by lia)
  have eC64 : (CX + 64#64).toNat = CX.toNat + 64 := jc_toNat_add (n := 64) (by lia)
  unfold RoomWith
  simp only [sepConj_assoc, sepConj_pure_left_comm (φ := (E + BitVec.ofNat 64 (8 + 8 * nn)).toNat ≤ F.toNat ∧
    F.toNat + 4 * nf ≤ KA.toNat)]
  refine pure_elim fun hF => ?_
  rw [eE8] at hF
  have eF4 : (F + BitVec.ofNat 64 (4 * nf)).toNat = F.toNat + 4 * nf := jc_toNat_add (by lia)
  have eKA : (KA + BitVec.ofNat 64 (8 * nf)).toNat = KA.toNat + 8 * nf := jc_toNat_add (by lia)
  simp only [RoomRecs, hk, hc]
  rw [pure_sepConj_of_true ⟨Nat.le_refl _, by lia⟩, Nat.sub_self, memRegion_zero, emp_sepConj,
    pure_sepConj_of_true ⟨by lia, by lia⟩, pure_sepConj_of_true ⟨by lia, by lia⟩,
    show (8 * 8 : Nat) = 64 from rfl]
  have r1 : memRegion (E + BitVec.ofNat 64 (8 * ew.length)) (KA.toNat - (E + BitVec.ofNat 64 (8 * ew.length)).toNat) =
      memRegion (E + BitVec.ofNat 64 (8 * ew.length)) (8 + 8 * nn - 8 * ew.length) ∗
        (memRegion (E + BitVec.ofNat 64 (8 + 8 * nn)) (F.toNat - (E + BitVec.ofNat 64 (8 + 8 * nn)).toNat) ∗
          (memRegion F (4 * nf) ∗ memRegion (F + BitVec.ofNat 64 (4 * nf)) (KA.toNat - (F.toNat + 4 * nf)))) := by
    rw [jc_join' F _ (4 * nf) _ eF4 (by lia), jc_join' (E + BitVec.ofNat 64 (8 + 8 * nn)) F _ _ (by lia) (by lia),
      jc_join' _ (E + BitVec.ofNat 64 (8 + 8 * nn)) _ _ (by lia) (by lia)]
    congr 1
    lia
  have r2 : memRegion (CX + 64#64) (rt2.toNat - (CX + 64#64).toNat) =
      memRegion (CX + 64#64) (rtB.toNat - (CX + 64#64).toNat) ∗
        (memRegion rtB (rtC.toNat - rtB.toNat) ∗ memRegion rtC (rt2.toNat - rtC.toNat)) := by
    rw [jc_join' rtB rtC _ _ (by lia) (by lia), jc_join' (CX + 64#64) rtB _ _ (by lia) (by lia)]
    congr 1
    lia
  rw [r1, r2]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (jc_words32_region vs F (by lia)))))) ?_
  rw [hvs, eKA, show CX.toNat - (KA.toNat + 8 * nf) = CX.toNat - KA.toNat - 8 * nf by lia]
  simp only [sepConj_assoc]
  exact entails_refl _

section
variable [XHost]

theorem jc_wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

theorem jc_wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

end

/-- A give-up's memory: the frame `R` beside anything. -/
theorem jc_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The room's access facts at a higher top. -/
theorem jc_roomAcc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

theorem jc_bind_ok {σ ε α β : Type} {m : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s1 : σ} {v : α}
    (h : m s = .ok (v, s1)) : (m >>= f) s = f v s1 := by
  show (do let p ← m s; f p.1 p.2 : Except ε (β × σ)) = _
  rw [h]; rfl

/-- A CS array around entry `j` (a machine word): its first word at `C + j * 24`. -/
theorem jc_cs_split (C j : BitVec 64) (ws : List (BitVec 64)) (hj : 3 * j.toNat < ws.length) :
    (C ↦₆₄ᵣ* ws) =
      (C ↦₆₄ᵣ* ws.take (3 * j.toNat)) ∗ ((C + j * 24#64) ↦₆₄ᵣ ws.getD (3 * j.toNat) 0#64) ∗
        ((C + j * 24#64 + 8#64) ↦₆₄ᵣ* ws.drop (3 * j.toNat + 1)) := by
  have e : BitVec.ofNat 64 (3 * j.toNat) * 8#64 = j * 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h8 : (8 : Nat) % 2 ^ 64 = 8 := by decide
    have h24 : (24 : Nat) % 2 ^ 64 = 24 := by decide
    rw [h8, h24]
    lia
  have := ConLecheX86.WordArrays.wordsRO_split C ws (3 * j.toNat) hj
  rw [e] at this
  exact this

/-- The CS array closed again around entry `j` (its words `3 j` and `3 j + 1` apart). -/
theorem jc_cs_close [XHost] {C j : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)}
    {Loc : BitVec 64 → List Handle → Prop} (hj1 : 3 * j.toNat + 1 < cw.length)
    (h : CsRep cs cw ∧ CsLps Loc cs cw ∧ RdOK C (8 * cw.length)) :
    (C ↦₆₄ᵣ* cw.take (3 * j.toNat)) ∗ ((C + j * 24#64) ↦₆₄ᵣ cw.getD (3 * j.toNat) 0#64) ∗
        ((C + j * 24#64 + 8#64) ↦₆₄ᵣ cw[3 * j.toNat + 1]) ∗
        ((C + j * 24#64 + 16#64) ↦₆₄ᵣ* cw.drop (3 * j.toNat + 1 + 1)) ⊢ CsRO C cs Loc := by
  have e : C + j * 24#64 + 16#64 = C + j * 24#64 + 8#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, ← pointsToWords64RO_cons, ← List.drop_eq_getElem_cons hj1, ← jc_cs_split C j cw (by lia)]
  unfold CsRO
  refine entails_trans ?_ (sepExists_intro cw)
  exact pure_intro h

/-- `Cc.cells` closed again from the opened cells, with their three pure facts given, beside any `P`. -/
theorem jc_cells_close [XHost] {x : Cc} {c : Nat} {M : TargetMajor} {tm as : List (BitVec 64)}
    (hM : x.ms[c]? = some M) (h1 : RdOK x.rda 16 ∧ RdOK x.SA (24 * x.rd.slots.length))
    (h2 : TmOK M tm ∧ RdOK (x.msa + BitVec.ofNat 64 (64 * c)) 64)
    (h3 : as.length = M.nfs.length ∧ RdOK (tmNfs tm) (8 * as.length)) (P : SepProp) :
    (ShapeRO x.pa x.hdr x.mws ∗ HsRO x.ft x.formerTys ∗ RdRO x.rda x.rd x.ncls x.SA x.RC x.Ps ∗
      minorPayloadsRO x.rd.slots x.Ps ∗ msROc x.E x.msa (x.ms.take c) ∗
      ((x.msa + BitVec.ofNat 64 (64 * c)) ↦₆₄ᵣ* tm) ∗
      HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors (LocOf x.E M) ∗
      (tmNfs tm ↦₆₄ᵣ* as) ∗ nfsCellsRO as M.nfs ∗
      msROc x.E (x.msa + BitVec.ofNat 64 (64 * (c + 1))) (x.ms.drop (c + 1))) ∗ P ⊢
      x.cells ∗ P := by
  apply sepConj_mono_left
  refine entails_trans ?_ (cells_close (tm := tm) (as := as) hM)
  unfold CcCellsOpen
  rw [pure_sepConj_of_true h1, pure_sepConj_of_true h2, pure_sepConj_of_true h3]
  simp only [sepConj_assoc]
  exact entails_refl _

/-! ## The code split -/

set_option maxRecDepth 100000 in
theorem jc_code_split : code = code.take 118 ++ (jcCode ++ code.drop 137) := rfl

theorem jc_infix [XHost] {k : Nat} (hk : XInfixAt code k) : XInfixAt jcCode (k + 118) := by
  rw [jc_code_split] at hk
  have h := infix_append_left (infix_append_right hk)
  have e : (code.take 118).length = 118 := rfl
  rw [e] at h
  exact h

theorem jc_wr [XHost] {base ea : BitVec 64} {N n : Nat} (h : WrOK base N) (h1 : base.toNat ≤ ea.toNat)
    (h2 : ea.toNat + n ≤ base.toNat + N) : WrOK ea n :=
  h.within (by rw [BitVec.toNat_sub]; have := ea.isLt; have := base.isLt; lia)

/-- The CCTL's unwritten bytes after `lw` (`|lw| = 1 + 3 j`, `j < nc`): the CCT `j`'s 24 bytes, then the rest. -/
theorem jc_cct_split (L : BitVec 64) (lwn j nc : Nat) (hl : lwn = 1 + 3 * j) (hj : j < nc)
    (hb : 24 * nc < 2 ^ 64) :
    memRegion (L + BitVec.ofNat 64 (8 * lwn)) (8 + 24 * nc - 8 * lwn) =
      memRegion (L + BitVec.ofNat 64 (8 + 24 * j)) 24 ∗
        memRegion (L + BitVec.ofNat 64 (8 + 24 * j) + 24#64) (24 * (nc - j) - 24) := by
  have e1 : 8 * lwn = 8 + 24 * j := by lia
  have e2 : 8 + 24 * nc - 8 * lwn = 24 + (24 * (nc - j) - 24) := by lia
  rw [e2, e1, memRegion_split _ 24 _ (by lia)]

/-- A piece `L` of the memory assertion weakened to `L'` in place: the rest `Q` (an open frame, given by `xent`). -/
theorem jc_frame {m : Mem 64} {P L L' Q : SepProp} (hm : m ⊨ P) (hP : P ⊢ L ∗ Q) (hL : L ⊢ L') : m ⊨ L' ∗ Q :=
  SepProp.Satisfies.mono (entails_trans hP (sepConj_mono_left hL)) hm

variable (T : TierI) [XHost]

variable (L : Leaf.EnvLink T.V)

omit [XHost] in
theorem jc_ew (as : List (BitVec 64)) (nfs : List NestCtorNf) (C : Handle) :
    (esAddrs as nfs C).length ≤ nfs.length := by
  rw [esAddrs, List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_zip]; exact Nat.min_le_right _ _)

omit [XHost] in
theorem jc_cct (csw : List (BitVec 64)) (cs : List (CValH × Nat)) (j : Nat) (hj : j < cs.length)
    (h3j1 : 3 * j + 1 < csw.length) (hcs : CsRep cs csw) (ct : CValH × Nat) (hct : cs[j]? = some ct)
    (kinds : List ClassField) (tyD : Handle) (e0ty : Nat) (r : BitVec 64) (htr : r.toNat = tyD)
    (htyb : tyD < 2 ^ 32) (he : e0ty < 2 ^ 32) (KA : BitVec 64) :
    CctOK ⟨ct.1, ct.2, kinds, tyD, e0ty⟩
      [BitVec.setWidth 32 (csw[3 * j + 1]'h3j1) ++ BitVec.setWidth 32 (csw.getD (3 * j) 0#64),
        BitVec.setWidth 32 (BitVec.ofNat 64 e0ty) ++ BitVec.setWidth 32 r, KA] KA := by
  have hc := hcs.2 j hj
  have hct' : cs[j] = ct := by rw [List.getElem?_eq_getElem hj] at hct; exact Option.some.inj hct
  rw [hct'] at hc
  obtain ⟨hn, -, hl⟩ := hc
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [lo32, List.getD_cons_zero, jc_lo]
    exact hn
  · simp only [hi32, List.getD_cons_zero, jc_hi]
    rw [lo32, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3j1, Option.getD_some] at hl
    exact hl
  · simp only [lo32, List.getD_cons_succ, List.getD_cons_zero, jc_lo]
    rw [BitVec.toNat_setWidth, htr, Nat.mod_eq_of_lt htyb]
  · simp only [hi32, List.getD_cons_succ, List.getD_cons_zero, jc_hi]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans he (by decide)),
      Nat.mod_eq_of_lt he]

end ConLecheX86.Prove.F11.G4T.ClassesCtors
