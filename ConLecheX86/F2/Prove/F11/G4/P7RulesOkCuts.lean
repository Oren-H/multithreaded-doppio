import ConLecheX86.F2.Prove.F11.G4.P7RulesOkModel
import ConLecheX86.F2.Prove.F11.G4.P7RoLemmas
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.Prove.F11.G4.P1TmajAt
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.G2.IdxSorts
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.Prove.F11.G4.P7.RulesOf (words64RO_append pts64RO_halves dup_part GFacts words8)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_split ofNat_mul4)

/-! ## Separation pieces -/

section
variable [XHost]

theorem pure_of_true {φ : Prop} (h : φ) : (⌜φ⌝ : SepProp) = emp := by
  have e := pure_sepConj_of_true h emp
  rwa [sepConj_emp] at e

theorem sat_keep {m : Mem 64} {P J : SepProp} (h : m ⊨ P ∗ J) : m ⊨ P := by
  rw [sepConj_comm] at h; exact h.drop_left

/-- **A read-only part of a part, held twice.** -/
theorem dup_from {P X Q J J' : SepProp} (hQ : ROPlain Q) (hP : P ⊢ X ∗ J) (hX : X ⊢ Q ∗ J') : P ⊢ Q ∗ P :=
  dup_part (J := J' ∗ J) hQ (entails_trans hP (entails_trans (sepConj_mono_left hX)
    (Entails.of_eq (sepConj_assoc _ _ _))))

theorem mr8 (b : BitVec 64) (k : Nat) (hk : 8 + k ≤ 2 ^ 64) :
    memRegion b (8 + k) = memRegion b 8 ∗ memRegion (b + 8#64) k := memRegion_split b 8 k hk

/-- **The stack area at the frame of four pushed words and five local words** (`[r - 72, r)`). -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  have s72 : memRegion (r - BitVec.ofNat 64 72) 72 = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          memRegion (r - 8#64) 8))))))) := by
    rw [mr8 _ 64 (by decide), show r - BitVec.ofNat 64 72 + 8#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr8 _ 56 (by decide), show r - 64#64 + 8#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr8 _ 48 (by decide), show r - 56#64 + 8#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr8 _ 40 (by decide), show r - 48#64 + 8#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr8 _ 32 (by decide), show r - 40#64 + 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr8 _ 24 (by decide), show r - 32#64 + 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr8 _ 16 (by decide), show r - 24#64 + 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr8 _ 8 (by decide), show r - 16#64 + 8#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e9 : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [s72, e9]
  simp only [sepConj_assoc]

/-- The prologue's cells, from the new `rsp` `r - 72`. -/
theorem pro_addr9 (r : BitVec 64) :
    r - 72#64 + 72#64 = r ∧ r - 72#64 + 64#64 = r - 8#64 ∧ r - 72#64 + 56#64 = r - 16#64 ∧
      r - 72#64 + 48#64 = r - 24#64 ∧ r - 72#64 + 40#64 = r - 32#64 ∧ r - 72#64 + 32#64 = r - 40#64 ∧
      r - 72#64 + 24#64 = r - 48#64 ∧ r - 72#64 + 16#64 = r - 56#64 ∧ r - 72#64 + 8#64 = r - 64#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A word list read-only at `A`, opened at its word `c`. -/
theorem words64RO_at (A : BitVec 64) (as : List (BitVec 64)) (c : Nat) (hc : c < as.length) :
    (A ↦₆₄ᵣ* as) = ((A + BitVec.ofNat 64 (8 * c)) ↦₆₄ᵣ as.getD c 0#64) ∗
      ((A ↦₆₄ᵣ* as.take c) ∗ ((A + BitVec.ofNat 64 (8 * c) + 8#64) ↦₆₄ᵣ* as.drop (c + 1))) := by
  conv => lhs; rw [← List.take_append_drop c as]
  rw [words64RO_append, List.length_take, Nat.min_eq_left (by lia), List.drop_eq_getElem_cons hc,
    pointsToWords64RO_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact (by ac_rfl)

/-- The SHAPE's word 1 (`SH_NR` in its low half), a copy at `A = pa`. -/
theorem hdr1 {pa A : BitVec 64} {hdr : List (BitVec 64)} (hA : A = pa) (h : 2 ≤ hdr.length) :
    (pa ↦₆₄ᵣ* hdr) ⊢ ((A + 8#64) ↦₆₄ᵣ hdr.getD 1 0#64) ∗ (pa ↦₆₄ᵣ* hdr) := by
  subst hA
  exact dup_part (ROPlain.pointsTo64RO _ _) (by rw [words64RO_at A hdr 1 (by lia)]; exact entails_refl _)

/-- **Copies of a G's words (at `A = a`) and of its RD's `RD_RECCLS` word**, the G staying whole. -/
theorem gro_pins {a A : BitVec 64} {g : ClassGen} {q : GGhost} (hA : A = a) :
    GRO a g q ⊢ ((A ↦₆₄ᵣ* q.gw) ∗ ((gRD q.gw + 16#64) ↦₆₄ᵣ q.RC)) ∗ GRO a g q := by
  subst hA
  refine dup_part (J := ⌜GOK g q.gw ∧ RdOK A 64 ∧ q.rd.slots = g.slots ∧ G4T.MinorSlot.RdFits q.rd q.Ps ∧
      RdOK (gRD q.gw) 24 ∧ RdOK q.SA (24 * q.rd.slots.length)⌝ ∗ (HsRO (gParams q.gw) g.params ∗
      msRO (gMS q.gw) g.cls ∗ HsRO (gFormers q.gw) g.formerTys ∗
      (((gRD q.gw) ↦₃₂ᵣ BitVec.ofNat 32 q.rd.slots.length) ∗
        ((gRD q.gw + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 g.cls.length) ∗ ((gRD q.gw + 8#64) ↦₆₄ᵣ q.SA)) ∗
      G4T.MinorSlot.slotArrRO q.SA q.rd.slots q.Ps ∗ CtorsRO (gCtors q.gw) g.ctors ∗ HsRO (gPre q.gw) g.pre))
    ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsTo64RO _ _)) ?_
  simp only [GRO, GROw, G4T.MinorSlot.RdRO, G4T.MinorSlot.RdCellsRO]
  exact Entails.of_eq (by ac_rfl)

/-- The CVG entry `j`'s two words, a part of the CVG array. -/
theorem cvg_pair {cA : BitVec 64} {cvw : List (BitVec 64)} {j : Nat} (hj : 2 * j + 2 ≤ cvw.length) :
    (cA ↦₆₄ᵣ* cvw) ⊢ ((cA + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* [cvw.getD (2 * j) 0#64, cvw.getD (2 * j + 1) 0#64]) ∗
      (cA ↦₆₄ᵣ* cvw) := by
  refine dup_part (J := (cA ↦₆₄ᵣ* cvw.take (2 * j)) ∗
    ((cA + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (8 * 2)) ↦₆₄ᵣ* cvw.drop (2 * j + 2)))
    (ROPlain.pointsToWords64RO _ _) ?_
  have hs : cvw = cvw.take (2 * j) ++ ([cvw.getD (2 * j) 0#64, cvw.getD (2 * j + 1) 0#64] ++ cvw.drop (2 * j + 2)) := by
    have h1 : cvw.drop (2 * j) = cvw.getD (2 * j) 0#64 :: cvw.drop (2 * j + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some,
        List.drop_eq_getElem_cons (by lia)]
    have h2 : cvw.drop (2 * j + 1) = cvw.getD (2 * j + 1) 0#64 :: cvw.drop (2 * j + 2) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some,
        List.drop_eq_getElem_cons (by lia)]
    conv => lhs; rw [← List.take_append_drop (2 * j) cvw]
    rw [h1, h2]; rfl
  conv => lhs; rw [hs]
  rw [words64RO_append, words64RO_append, List.length_take, Nat.min_eq_left (by lia)]
  have e : cA + BitVec.ofNat 64 (8 * (2 * j)) = cA + BitVec.ofNat 64 (16 * j) := by congr 2; lia
  rw [e, show ([cvw.getD (2 * j) 0#64, cvw.getD (2 * j + 1) 0#64] : List (BitVec 64)).length = 2 from rfl]
  exact Entails.of_eq (by ac_rfl)

theorem cvg_cells {cA : BitVec 64} {cvw : List (BitVec 64)} {j : Nat} (hj : 2 * j + 2 ≤ cvw.length) :
    (cA ↦₆₄ᵣ* cvw) ⊢ (((cA + BitVec.ofNat 64 (16 * j)) ↦₃₂ᵣ (cvw.getD (2 * j) 0#64).extractLsb' 0 32) ∗
      (((cA + BitVec.ofNat 64 (16 * j)) + 4#64) ↦₃₂ᵣ (cvw.getD (2 * j) 0#64).extractLsb' 32 32) ∗
      (((cA + BitVec.ofNat 64 (16 * j)) + 8#64) ↦₆₄ᵣ cvw.getD (2 * j + 1) 0#64)) ∗ (cA ↦₆₄ᵣ* cvw) := by
  refine entails_trans (cvg_pair hj) (sepConj_mono_left ?_)
  rw [pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, pts64RO_halves,
    sepConj_assoc]
  exact entails_refl _

/-- **A handle of a read-only u32 list, as a cell** (a copy), with its access fact. -/
theorem hs_cell (L : BitVec 64) (hs : List Handle) (i : Nat) (hi : i < hs.length) :
    HsRO L hs ⊢ ∃∗ v : BitVec 32, ⌜v.toNat = hs.getD i 0 ∧ RdOK (L + BitVec.ofNat 64 (4 * i)) 4⌝ ∗
      (((L + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ v) ∗ HsRO L hs) := by
  refine sepExists_elim (fun vs => pure_elim (fun hvs => ?_))
  obtain ⟨hvs, hrd⟩ := hvs
  have hl : i < vs.length := by rw [← List.length_map (f := BitVec.toNat), hvs]; exact hi
  refine entails_trans ?_ (sepExists_intro (vs.getD i 0#32))
  have hv : (vs.getD i 0#32).toNat = hs.getD i 0 := by
    subst hvs
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  have hrd' : RdOK (L + BitVec.ofNat 64 (4 * i)) 4 := RdOK.within hrd (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
  rw [pure_sepConj_of_true ⟨hv, hrd'⟩]
  have hdup : (L ↦₃₂ᵣ* vs) ⊢ ((L + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ vs.getD i 0#32) ∗ (L ↦₃₂ᵣ* vs) := by
    refine dup_part (J := (L ↦₃₂ᵣ* vs.take i) ∗ ((L + BitVec.ofNat 64 (4 * i) + 4#64) ↦₃₂ᵣ* vs.drop (i + 1)))
      (ROPlain.pointsTo32RO _ _) ?_
    rw [words32RO_split L vs i hl, ofNat_mul4]
    exact Entails.of_eq (by ac_rfl)
  have hφ : vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length) := ⟨hvs, hrd⟩
  have hback : (L ↦₃₂ᵣ* vs) ⊢ HsRO L hs := by
    unfold HsRO
    exact entails_trans (pure_intro hφ) (sepExists_intro (P := fun vs : List (BitVec 32) =>
      ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs)) vs)
  exact entails_trans hdup (sepConj_mono_right hback)

end

/-! ## The OUT record and the rooms behind it -/

def entW (x : ConLecheX86.Prove.F11.G4.P7.RkA) (j : Nat) (r : BitVec 64) : List (BitVec 64) :=
  [x.cvw.getD (2 * j) 0#64, x.cvw.getD (2 * j + 1) 0#64,
    gMS x.q.gw + BitVec.ofNat 64 (64 * x.q.rd.recCls.getD j 0), r]

/-- The OUT entries `j, j + 1, ...` for the rules' addresses `rs`. -/
def entsW (x : ConLecheX86.Prove.F11.G4.P7.RkA) : Nat → List (BitVec 64) → List (BitVec 64)
  | _, [] => []
  | j, r :: rs => entW x j r ++ entsW x (j + 1) rs

theorem entsW_length (x : ConLecheX86.Prove.F11.G4.P7.RkA) : ∀ (j : Nat) (rs : List (BitVec 64)), (entsW x j rs).length = 4 * rs.length
  | _, [] => rfl
  | j, r :: rs => by
    simp only [entsW, List.length_append, entsW_length x (j + 1) rs, List.length_cons, List.length_nil, entW]
    lia

theorem entsW_snoc (x : ConLecheX86.Prove.F11.G4.P7.RkA) (r : BitVec 64) : ∀ (j : Nat) (rs : List (BitVec 64)),
    entsW x j (rs ++ [r]) = entsW x j rs ++ entW x (j + rs.length) r
  | j, [] => by simp [entsW]
  | j, r' :: rs => by
    simp only [List.cons_append, entsW, entsW_snoc x r (j + 1) rs, List.append_assoc, List.length_cons]
    rw [show j + 1 + rs.length = j + (rs.length + 1) by lia]

theorem entsW_getD (x : ConLecheX86.Prove.F11.G4.P7.RkA) : ∀ (j : Nat) (rs : List (BitVec 64)) (k m : Nat), k < rs.length → m < 4 →
    (entsW x j rs).getD (4 * k + m) 0#64 = (entW x (j + k) (rs.getD k 0#64)).getD m 0#64
  | _, [], k, m, hk, _ => absurd hk (Nat.not_lt_zero _)
  | j, r :: rs, 0, m, _, hm => by
    simp only [entsW, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getD_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [entW]; lia),
      ← List.getD_eq_getElem?_getD]
  | j, r :: rs, k + 1, m, hk, hm => by
    simp only [entsW]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [entW]; lia),
      ← List.getD_eq_getElem?_getD]
    have e : 4 * (k + 1) + m - (entW x j r).length = 4 * k + m := by simp [entW]; lia
    rw [e, entsW_getD x (j + 1) rs k m (by simp at hk; lia) hm, List.getD_cons_succ,
      show j + 1 + k = j + (k + 1) by lia]

theorem outOK_of (x : ConLecheX86.Prove.F11.G4.P7.RkA) (v : List (CValH × TargetMajor × List Handle)) (ras : List (BitVec 64))
    (hv : v.length = ras.length) (hn : v.length < 2 ^ 64) :
    ConLecheX86.Prove.F11.G4.P7.OutOK x.q.gw x.cvw x.q.rd.recCls v (BitVec.ofNat 64 v.length :: entsW x 0 ras) := by
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · simp only [List.length_cons, entsW_length]; lia
  · simp only [OutN, List.getD_cons_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  · have hj' : j < ras.length := by lia
    have e1 := entsW_getD x 0 ras j 0 hj' (by decide)
    have e2 := entsW_getD x 0 ras j 1 hj' (by decide)
    have e3 := entsW_getD x 0 ras j 2 hj' (by decide)
    simp only [entW, Nat.zero_add, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [show 1 + 4 * j = 4 * j + 1 by lia, List.getD_cons_succ, e1]
    · rw [show 2 + 4 * j = (4 * j + 1) + 1 by lia, List.getD_cons_succ, e2]
    · rw [show 3 + 4 * j = (4 * j + 2) + 1 by lia, List.getD_cons_succ, e3]

/-- The OUT word `4 + 4 j` is the rules' address of recursor `j`. -/
theorem out_rhs (x : ConLecheX86.Prove.F11.G4.P7.RkA) (n : Nat) (ras : List (BitVec 64)) (k : Nat) (hk : k < ras.length) :
    (BitVec.ofNat 64 n :: entsW x 0 ras).getD (4 + 4 * (0 + k)) 0#64 = ras.getD k 0#64 := by
  have e := entsW_getD x 0 ras k 3 hk (by decide)
  simp only [entW, Nat.zero_add, List.getD_cons_succ, List.getD_cons_zero] at e
  rw [Nat.zero_add, show 4 + 4 * k = (4 * k + 3) + 1 by lia, List.getD_cons_succ, e]

section
variable [XHost]

def segsP : List (BitVec 64) → List (List Handle) → BitVec 64 → BitVec 64 → SepProp
  | r0 :: rs, h :: hs, r, r' => ∃∗ q : BitVec 64, ⌜r.toNat ≤ q.toNat⌝ ∗
      RoomWith r q r0 (round8 (4 * h.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg r0 h) ∗ segsP rs hs q r'
  | _, _, r, r' => ⌜r = r'⌝

theorem segsP_nil (hs : List (List Handle)) (r r' : BitVec 64) : segsP [] hs r r' = ⌜r = r'⌝ := by
  cases hs <;> rfl

/-- **One more room** (what an `ib_class_rules_of` call hands out) at the end of the rooms. -/
theorem segsP_snoc (r0 : BitVec 64) (h : List Handle) (q' : BitVec 64) :
    ∀ (ras : List (BitVec 64)) (hs : List (List Handle)) (r q : BitVec 64), ras.length = hs.length →
      segsP ras hs r q ∗ RoomWith q q' r0 (round8 (4 * h.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg r0 h) ⊢
        segsP (ras ++ [r0]) (hs ++ [h]) r q'
  | [], [], r, q, _ => by
    show (⌜r = q⌝ ∗ _) ⊢ ∃∗ q0 : BitVec 64, ⌜r.toNat ≤ q0.toNat⌝ ∗
      RoomWith r q0 r0 (round8 (4 * h.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg r0 h) ∗ ⌜q0 = q'⌝
    refine pure_elim (fun e => ?_)
    subst e
    refine entails_trans ?_ (sepExists_intro q')
    rw [pure_of_true (rfl : q' = q'), sepConj_emp]
    intro hh hx
    have hx' := hx
    unfold RoomWith at hx'
    rw [pure_sepConj] at hx'
    obtain ⟨hp, -⟩ := hx'
    rw [pure_sepConj_of_true (by lia : r.toNat ≤ q'.toNat)]
    exact hx
  | [], _ :: _, _, _, hl => absurd hl (by simp)
  | _ :: _, [], _, _, hl => absurd hl (by simp)
  | r1 :: rs, h1 :: hs, r, q, hl => by
    show (∃∗ q1 : BitVec 64, ⌜r.toNat ≤ q1.toNat⌝ ∗ RoomWith r q1 r1 (round8 (4 * h1.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg r1 h1) ∗
        segsP rs hs q1 q) ∗ _ ⊢ ∃∗ q1 : BitVec 64, ⌜r.toNat ≤ q1.toNat⌝ ∗
      RoomWith r q1 r1 (round8 (4 * h1.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg r1 h1) ∗ segsP (rs ++ [r0]) (hs ++ [h]) q1 q'
    rw [sepExists_sepConj]
    refine sepExists_elim (fun q1 => entails_trans ?_ (sepExists_intro q1))
    rw [sepConj_assoc, sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (segsP_snoc r0 h q' rs hs q1 q (by simpa using hl)))

/-- **The rooms are `rulesOkSig.out`'s `rhsSegs`**, the rules' addresses read from the OUT words. -/
theorem segsP_rhs (ws : List (BitVec 64)) : ∀ (gs : List (CValH × TargetMajor × List Handle))
    (ras : List (BitVec 64)) (j : Nat) (r r' : BitVec 64), ras.length = gs.length →
    (∀ k, k < gs.length → ws.getD (4 + 4 * (j + k)) 0#64 = ras.getD k 0#64) →
    segsP ras (gs.map (·.2.2)) r r' ⊢ ConLecheX86.Prove.F11.G4.P7.rhsSegs ws gs j r r'
  | [], [], j, r, r', _, _ => by
    show (⌜r = r'⌝ : SepProp) ⊢ ⌜r.toNat ≤ r'.toNat⌝ ∗ memRegion r (r'.toNat - r.toNat)
    rw [← sepConj_emp ⌜r = r'⌝]
    refine pure_elim (fun e => ?_)
    subst e
    rw [Nat.sub_self, memRegion_zero, sepConj_emp, pure_of_true (Nat.le_refl _)]
    exact entails_refl _
  | [], _ :: _, _, _, _, hl, _ => absurd hl (by simp)
  | _ :: _, [], _, _, _, hl, _ => absurd hl (by simp)
  | g :: gs, r0 :: ras, j, r, r', hl, hw => by
    show (∃∗ q : BitVec 64, ⌜r.toNat ≤ q.toNat⌝ ∗ RoomWith r q r0 (round8 (4 * g.2.2.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg r0 g.2.2) ∗
        segsP ras (gs.map (·.2.2)) q r') ⊢ ∃∗ q : BitVec 64, ⌜r.toNat ≤ q.toNat⌝ ∗
      RoomWith r q (ws.getD (4 + 4 * j) 0#64) (round8 (4 * g.2.2.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg (ws.getD (4 + 4 * j) 0#64) g.2.2) ∗
        ConLecheX86.Prove.F11.G4.P7.rhsSegs ws gs (j + 1) q r'
    have e0 : ws.getD (4 + 4 * j) 0#64 = r0 := by
      have := hw 0 (by simp)
      simpa using this
    rw [e0]
    refine sepExists_elim (fun q => entails_trans ?_ (sepExists_intro q))
    refine sepConj_mono_right (sepConj_mono_right (segsP_rhs ws gs ras (j + 1) q r' (by simpa using hl)
      (fun k hk => ?_)))
    have := hw (k + 1) (by simp; lia)
    rw [show j + 1 + k = j + (k + 1) by lia, this, List.getD_cons_succ]

end

/-- **The answer's store facts survive the store's growth.** -/
theorem genRes_ext {st st' : Store} (hx : st.Ext st') {v : List (CValH × TargetMajor × List Handle)}
    (h : Dgen.GenRes st v) : Dgen.GenRes st' v :=
  fun g hg => ⟨G2.Ctors.CVLiveN.ext hx (h g hg).1,
    ⟨F7.LiveE.ext hx (h g hg).2.1.1, fun e he => F7.LiveE.ext hx ((h g hg).2.1.2 e he)⟩,
    TmLiveG.ext hx (h g hg).2.2⟩

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The recursor count `nR`. -/
abbrev nR (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) : Nat := a.a.cvGs.length
/-- The room's top after the OUT record. -/
abbrev top1 (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 + 32 * nR T a)
/-- The pushed names. -/
abbrev pushedOf (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) : List Handle := a.a.cvGs.map (·.name)

/-- The function's read-only cells (its `xcells`). -/
abbrev xcOf (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) : SepProp :=
  GRO a.a.G a.a.g a.a.q ∗ (a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗ (a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ ROCells a.a.R ∗
    HsRO a.a.nA (pushedOf T a) ∗ HsRO a.a.q.RC a.a.q.rd.recCls

structure GL where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  v : List (CValH × TargetMajor × List Handle)
  ras : List (BitVec 64)

inductive Cut (T : TierI) | entry | loop (g : GL T)

/-- The frame at `rsp = r`: the return address, the four saved registers, the unused slot, OUT, the pushed names,
CVG, G. -/
def frameMem (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 32#64) 8 ∗
    ((r + 24#64) ↦₆₄ a.rt) ∗ ((r + 16#64) ↦₆₄ a.a.nA) ∗ ((r + 8#64) ↦₆₄ a.a.cA) ∗ (r ↦₆₄ a.a.G)

def LoopRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (t s : MachineData) (g : GL T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 g.i ∧
    s.regs.rbp.toBitVec = a.rt + BitVec.ofNat 64 (8 + 32 * g.i) ∧
    s.regs.r12.toBitVec = a.a.q.RC + BitVec.ofNat 64 (4 * g.i) ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 (nR T a) ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (rulesOkC T mode nd).args a s0 ∧ (rulesOkC T mode nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ GFacts a.a.G a.a.g a.a.q ∧ nR T a < 2 ^ 32 ∧
    a.rt.toNat + (8 + 32 * nR T a) ≤ a.rl.toNat ∧
    g.i ≤ nR T a ∧ g.v.length = g.i ∧ g.ras.length = g.i ∧
    MDone T.I mode a.fe (pushedOf T a) a.a.g a.a.q.rd.recCls a.a.cvGs a.σ g.i g.σ g.v ∧
    Dgen.GenRes g.σ.store g.v ∧ (∀ e ∈ g.v, e.2.2.length = e.2.1.ctors.length) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (top1 T a).toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

def loopMem (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (g : GL T) : SepProp :=
  frameMem T a ra t r ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    xcOf T a ∗ (a.rt ↦₆₄ BitVec.ofNat 64 (nR T a)) ∗ ((a.rt + 8#64) ↦₆₄* entsW a.a 0 g.ras) ∗
    memRegion (a.rt + BitVec.ofNat 64 (8 + 32 * g.i)) (32 * (nR T a - g.i)) ∗
    segsP g.ras (g.v.map (·.2.2)) (top1 T a) g.rt ∗ memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

def cuts (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab
    | .entry => "ib_class_rules_ok"
    | .loop _ => "ib_class_rules_ok__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rulesOkC T mode nd).args a s ∧ (rulesOkC T mode nd).acc a s
    | .loop g => fun s => LoopRegs T mode nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((rulesOkC T mode nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s.regs.rsp.toBitVec g)
  meas
    | .entry => fun _ => 2 ^ 65
    | .loop g => fun _ => nR T a - g.i

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
