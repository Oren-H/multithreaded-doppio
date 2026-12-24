import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.LeafCall
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KArm
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.FrameSorts

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## Small facts -/

theorem liveL_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveL st h) : LiveL st' h := by
  unfold LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]
  rfl

/-- **The stack area at the frame of four pushed words and three local words** (`[r - 56, r)`). -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-- A 32-bit cell is an owned region of 4 bytes. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

/-- A W_IB list is an owned region of `4 n` bytes. -/
theorem ibList_memRegion (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil => simp only [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact fun _ h => h
  | cons v vs ih =>
    simp only [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons] at h ⊢
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia, memRegion_split _ 4 _ (by lia)]
    exact sepConj_mono (pointsTo32_memRegion _ _) (ih (L + 4#64) (by lia))

/-- Two adjacent owned regions are one. -/
theorem memRegion_join (a : BitVec 64) (i j : Nat) (b : BitVec 64) (hb : b = a + BitVec.ofNat 64 i)
    (h : i + j ≤ 2 ^ 64) : memRegion a i ∗ memRegion b j = memRegion a (i + j) := by
  rw [memRegion_split a i j h, hb]

/-- **A record made in the room folded into the junk**: the junk `[art, rt)`, then the bytes `[rt, rt1)` with the list
`vs` at `r` inside them, are the junk `[art, rt1)`. -/
theorem room_fold {art rt rt1 r : BitVec 64} (vs : List (BitVec 32)) (h1 : art.toNat ≤ rt.toNat)
    (h2 : rt.toNat ≤ r.toNat) (h3 : r.toNat + 4 * vs.length ≤ rt1.toNat) :
    memRegion art (rt.toNat - art.toNat) ∗ (memRegion rt (r.toNat - rt.toNat) ∗ IbList r vs ∗
      memRegion (r + BitVec.ofNat 64 (4 * vs.length)) (rt1.toNat - (r.toNat + 4 * vs.length))) ⊢
      memRegion art (rt1.toNat - art.toNat) := by
  have hl := rt1.isLt
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (ibList_memRegion r vs (by lia))))) ?_
  have j1 := memRegion_join r (4 * vs.length) (rt1.toNat - (r.toNat + 4 * vs.length)) (r + BitVec.ofNat 64 (4 * vs.length))
    rfl (by lia)
  have j2 := memRegion_join rt (r.toNat - rt.toNat) (4 * vs.length + (rt1.toNat - (r.toNat + 4 * vs.length))) r
    (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
  have j3 := memRegion_join art (rt.toNat - art.toNat)
    (r.toNat - rt.toNat + (4 * vs.length + (rt1.toNat - (r.toNat + 4 * vs.length)))) rt
    (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
  rw [j1, j2, j3, show rt.toNat - art.toNat + (r.toNat - rt.toNat + (4 * vs.length + (rt1.toNat -
    (r.toNat + 4 * vs.length)))) = rt1.toNat - art.toNat by lia]
  exact fun _ h => h

variable [XHost] in
theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

variable [XHost] in
theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The entry's memory with its four pure facts in front (`ac_rfl`). -/
theorem entry_shape (c K W I NB Xc CW OK FR R : SepProp) (φN φX φC φO : Prop) :
    c ∗ ((K ∗ (W ∗ (I ∗ (((⌜φN⌝ ∗ NB) ∗ ((⌜φX⌝ ∗ (Xc ∗ (⌜φC⌝ ∗ CW))) ∗ (⌜φO⌝ ∗ OK))) ∗ FR)))) ∗ R) =
    ⌜φN⌝ ∗ (⌜φX⌝ ∗ (⌜φC⌝ ∗ (⌜φO⌝ ∗ (c ∗ ((K ∗ (W ∗ (I ∗ ((NB ∗ ((Xc ∗ CW) ∗ OK)) ∗ FR)))) ∗ R))))) := by
  ac_rfl

/-! ## The OUTS entries as one word list -/

/-- The kinds' cells of the OUTS entries, the entry `j`'s at its word `2 j + 1`. -/
def ksCells : List (List NestFieldKind × Handle) → List (BitVec 64) → SepProp
  | [], _ => emp
  | (ks, _) :: rest, ow => ConLecheX86.Prove.F9.pointsToWords32RO (ow.getD 1 0#64)
      (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗ ksCells rest (ow.drop 2)

variable [XHost] in
/-- The OUTS words `ow` stand for the entries `outs`: two words each, `NO_CLOSED` and `NO_NF` in the first, and
the kinds array of the entry writable. -/
def OutsW : List (List NestFieldKind × Handle) → List (BitVec 64) → Prop
  | [], ow => ow = []
  | (ks, closed) :: rest, ow => 2 ≤ ow.length ∧ (lo32 ow 0).toNat = closed ∧ (hi32 ow 0).toNat = ks.length ∧
      WrOK (ow.getD 1 0#64) (4 * ks.length) ∧ OutsW rest (ow.drop 2)

variable [XHost] in
theorem OutsW.len : ∀ {outs : List (List NestFieldKind × Handle)} {ow : List (BitVec 64)},
    OutsW outs ow → ow.length = 2 * outs.length
  | [], ow, h => by simp only [OutsW] at h; simp [h]
  | (_, _) :: _, _, ⟨hl, _, _, _, h⟩ => by
    have := OutsW.len h
    simp only [List.length_drop, List.length_cons] at this ⊢
    lia

variable [XHost] in
theorem OutsW.closed : ∀ {outs : List (List NestFieldKind × Handle)} {ow : List (BitVec 64)},
    OutsW outs ow → ∀ j (hj : j < outs.length), (lo32 ow (2 * j)).toNat = (outs[j]).2
  | [], _, _, j, hj => absurd hj (by simp)
  | (_, _) :: _, ow, ⟨_, h1, _, _, h⟩, j, hj => by
    cases j with
    | zero => simpa using h1
    | succ j =>
      have := OutsW.closed h j (by simpa using hj)
      simp only [lo32, List.getD_eq_getElem?_getD, List.getElem?_drop] at this ⊢
      rw [show 2 * (j + 1) = 2 + 2 * j by lia]
      simpa using this

variable [XHost] in
/-- **`OutsCells` is one word list and the kinds' cells.** -/
theorem outs_eq : ∀ (outs : List (List NestFieldKind × Handle)) (O : BitVec 64),
    OutsCells O outs = ∃∗ ow : List (BitVec 64), ⌜OutsW outs ow⌝ ∗ ((O ↦₆₄* ow) ∗ ksCells outs ow)
  | [], O => by
    apply SepProp.ext; funext h; apply propext
    simp only [OutsCells, OutsW, ksCells, holds_sepExists_iff, pure_sepConj]
    constructor
    · intro hh; exact ⟨[], rfl, by rw [pointsToWords64_nil, sepConj_emp]; exact hh⟩
    · rintro ⟨ow, rfl, hh⟩; rw [pointsToWords64_nil, sepConj_emp] at hh; exact hh
  | (ks, closed) :: rest, O => by
    have ih := outs_eq rest (O + 16#64)
    have hw : ∀ (w0 kp : BitVec 64) (ow' : List (BitVec 64)),
        (O ↦₆₄* (w0 :: kp :: ow')) = (O ↦₆₄* [w0, kp]) ∗ ((O + 16#64) ↦₆₄* ow') := by
      intro w0 kp ow'
      rw [show (w0 :: kp :: ow') = [w0, kp] ++ ow' from rfl, X86WP.Heap.WordList.words_append]
      rfl
    apply SepProp.ext; funext h; apply propext
    constructor
    · intro hh
      simp only [OutsCells, holds_sepExists_iff] at hh
      obtain ⟨w0, kp, hh⟩ := hh
      rw [pure_sepConj] at hh
      obtain ⟨⟨h1, h2, hwr⟩, hh⟩ := hh
      rw [ih] at hh
      simp only [sepExists_sepConj_right, holds_sepExists_iff] at hh
      obtain ⟨ow', hh⟩ := hh
      simp only [sepConj_pure_left_comm] at hh
      rw [pure_sepConj] at hh
      obtain ⟨h3, hh⟩ := hh
      rw [holds_sepExists_iff]
      refine ⟨w0 :: kp :: ow', ?_⟩
      rw [pure_sepConj]
      refine ⟨⟨by simp, h1, h2, by simpa using hwr, h3⟩, ?_⟩
      rw [hw]
      simp only [ksCells, List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
      exact (show (O ↦₆₄* [w0, kp]) ∗ (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗
          (((O + 16#64) ↦₆₄* ow') ∗ ksCells rest ow')) ⊢
          ((O ↦₆₄* [w0, kp]) ∗ ((O + 16#64) ↦₆₄* ow')) ∗
          (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗ ksCells rest ow') by xent) h hh
    · intro hh
      rw [holds_sepExists_iff] at hh
      obtain ⟨ow, hh⟩ := hh
      rw [pure_sepConj] at hh
      obtain ⟨⟨hl, h1, h2, hwr, h3⟩, hh⟩ := hh
      obtain ⟨w0, kp, ow', rfl⟩ : ∃ w0 kp ow', ow = w0 :: kp :: ow' := by
        rcases ow with _ | ⟨w0, _ | ⟨kp, ow'⟩⟩
        · simp at hl
        · simp at hl
        · exact ⟨w0, kp, ow', rfl⟩
      simp only [OutsCells, holds_sepExists_iff]
      refine ⟨w0, kp, ?_⟩
      rw [pure_sepConj]
      refine ⟨⟨h1, h2, by simpa using hwr⟩, ?_⟩
      rw [ih]
      simp only [sepExists_sepConj_right, holds_sepExists_iff]
      refine ⟨ow', ?_⟩
      simp only [sepConj_pure_left_comm]
      rw [pure_sepConj]
      refine ⟨h3, ?_⟩
      rw [hw] at hh
      simp only [ksCells, List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero] at hh
      exact (show ((O ↦₆₄* [w0, kp]) ∗ ((O + 16#64) ↦₆₄* ow')) ∗
          (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗ ksCells rest ow') ⊢
          (O ↦₆₄* [w0, kp]) ∗ (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗
          (((O + 16#64) ↦₆₄* ow') ∗ ksCells rest ow')) by xent) h hh

variable [XHost] in
/-- **The CTS view folded back** from its count word and its CS words. -/
theorem cts_fold (X : BitVec 64) (cs : List (CValH × Nat)) (cw : List (BitVec 64)) (h1 : cs.length < 2 ^ 64)
    (h2 : RdOK X 8) (h3 : CsRep cs cw) (h4 : CsLps (fun _ _ => True) cs cw) (h5 : RdOK (X + 8#64) (8 * cw.length))
    (h6 : 24 * cs.length + 8 < 2 ^ 64) :
    (X ↦₆₄ᵣ BitVec.ofNat 64 cs.length) ∗ ((X + 8#64) ↦₆₄ᵣ* cw) ⊢ CtsRO X cs := by
  unfold CtsRO CsRO
  refine SepProp.entails_trans ?_ (pure_intro ⟨h1, h2, h6⟩)
  exact sepConj_mono_right (Entails.sepExists_right cw (pure_intro ⟨h3, h4, h5⟩))

variable [XHost] in
/-- **The OUTS view folded back** from its words and the kinds' cells. -/
theorem outs_fold (O : BitVec 64) (outs : List (List NestFieldKind × Handle)) (ow : List (BitVec 64))
    (h : OutsW outs ow) : (O ↦₆₄* ow) ∗ ksCells outs ow ⊢ OutsCells O outs := by
  rw [outs_eq]
  exact Entails.sepExists_right ow (pure_intro h)

/-- `frame7` at `r = s + 56`. -/
theorem frame7s {lo s : BitVec 64} (h : lo.toNat + 56 ≤ (s + 56#64).toNat) (hs : s.toNat + 56 < 2 ^ 64) :
    memRegion lo ((s + 56#64).toNat - lo.toNat) = memRegion s 8 ∗ (memRegion (s + 8#64) 8 ∗
      (memRegion (s + 16#64) 8 ∗ (memRegion (s + 24#64) 8 ∗ (memRegion (s + 32#64) 8 ∗
        (memRegion (s + 40#64) 8 ∗ (memRegion (s + 48#64) 8 ∗ memRegion lo (s.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : s + 56#64 - 56#64 = s := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : s + 56#64 - 48#64 = s + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : s + 56#64 - 40#64 = s + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : s + 56#64 - 32#64 = s + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : s + 56#64 - 24#64 = s + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : s + 56#64 - 16#64 = s + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : s + 56#64 - 8#64 = s + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-! ## The model, one entry at a time -/

/-! ## The cuts -/

/-- The blocks of `Code.IbNestFrameSorts` (one unfolding for the stepper). -/
def fsCode : Program := Code.IbNestFrameSorts.b0 ++ Code.IbNestFrameSorts.b1 ++ Code.IbNestFrameSorts.b2

theorem fsCode_eq : fsCode = Code.IbNestFrameSorts.code := rfl

section Proof

variable [XHost] (T : TierI)

theorem ld32' (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

theorem ld32 (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

end Proof

end ConLecheX86.Prove.F11.Nest.FrameSorts
