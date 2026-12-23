import ConLecheX86.F2.Prove.F11.DgenREdP0
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.DgenREdOR
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.F2.Prove.F11.Dgen.REd
open ConLecheX86.F2.Prove.F11.DgenREdP0

/-! ## Heap helpers -/

section Heap

theorem oh_l {P Q : SepProp} {h} (hh : (P ∗ Q).holds h) : ∃ h', P.holds h' := by
  obtain ⟨h1, _, _, _, hp, _⟩ := hh
  exact ⟨h1, hp⟩

theorem oh_r {P Q : SepProp} {h} (hh : (P ∗ Q).holds h) : ∃ h', Q.holds h' := by
  obtain ⟨_, h2, _, _, _, hq⟩ := hh
  exact ⟨h2, hq⟩

theorem oh_pure {φ : Prop} {P : SepProp} {h} (hh : (⌜φ⌝ ∗ P).holds h) : φ ∧ P.holds h := by
  rw [pure_sepConj] at hh
  exact hh

/-- A fact every heap of `P` gives may be used to prove `P ⊢ Q`. -/
theorem oh_fact {φ : Prop} {P Q : SepProp} (hf : ∀ h, P.holds h → φ) (h : φ → P ⊢ Q) : P ⊢ Q :=
  fun m hm => h (hf m hm) m hm

theorem oh_pure_l {φ : Prop} {P Q R : SepProp} (h : φ → P ∗ Q ⊢ R) : (⌜φ⌝ ∗ P) ∗ Q ⊢ R := by
  rw [sepConj_assoc]
  exact pure_elim h

theorem oh_pure_r {φ : Prop} {P Q R : SepProp} (h : φ → P ∗ Q ⊢ R) : P ∗ (⌜φ⌝ ∗ Q) ⊢ R := by
  rw [sepConj_pure_left_comm]
  exact pure_elim h

theorem oh_pure_rr {φ : Prop} {P Q R S : SepProp} (h : φ → P ∗ Q ∗ R ⊢ S) : P ∗ Q ∗ (⌜φ⌝ ∗ R) ⊢ S := by
  rw [sepConj_pure_left_comm, sepConj_pure_left_comm]
  exact pure_elim h

theorem oh_ex_l {α : Sort _} {P : α → SepProp} {Q R : SepProp} (h : ∀ x, P x ∗ Q ⊢ R) : (∃∗ x, P x) ∗ Q ⊢ R := by
  rw [sepExists_sepConj]
  exact sepExists_elim h

theorem oh_ex_rr {α : Sort _} {P Q S : SepProp} {R : α → SepProp} (h : ∀ x, P ∗ Q ∗ R x ⊢ S) :
    P ∗ Q ∗ (∃∗ x, R x) ⊢ S := by
  rw [sepConj_sepExists, sepConj_sepExists]
  exact sepExists_elim h

theorem oh_join (a b c : BitVec 64) (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  have hb : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [memRegion_split' a (b.toNat - a.toNat) (c.toNat - b.toNat) (c.toNat - a.toNat) (by omega) (by omega), hb]
  exact entails_refl _

/-- Two adjacent regions given by a length. -/
theorem oh_split (a : BitVec 64) (i j n : Nat) (h : i + j = n) (hn : n ≤ 2 ^ 64) :
    memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j ⊢ memRegion a n := by
  rw [memRegion_split' a i j n h hn]
  exact entails_refl _

theorem oh_toNat_add_le (x : BitVec 64) (k : Nat) : (x + BitVec.ofNat 64 k).toNat ≤ x.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)

theorem oh_toNat_add (x : BitVec 64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem oh_cell32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem oh_words32_region (A : BitVec 64) (vs : List (BitVec 32)) (hb : 4 * vs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 A vs ⊢ memRegion A (4 * vs.length) := by
  induction vs generalizing A with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    exact sepConj_mono (oh_cell32_region _ _) (ih _ (by simp only [List.length_cons] at hb; omega))

end Heap

/-! ## Chunks -/

section Chunks

theorem oh_ownCells_cons (A : BitVec 64) (ws : List (BitVec 64)) (R : RO) :
    ownCells ((A, ws) :: R) = (A ↦₆₄* ws) ∗ ownCells R := rfl

theorem oh_ownCells_append : ∀ (R1 R2 : RO), ownCells (R1 ++ R2) = ownCells R1 ∗ ownCells R2
  | [], R2 => by
    show ownCells R2 = emp ∗ ownCells R2
    rw [emp_sepConj]
  | c :: R1, R2 => by
    show (c.1 ↦₆₄* c.2) ∗ ownCells (R1 ++ R2) = ((c.1 ↦₆₄* c.2) ∗ ownCells R1) ∗ ownCells R2
    rw [oh_ownCells_append R1 R2, sepConj_assoc]

theorem oh_inRO_mono {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {a : BitVec 64} {rec : List (BitVec 64)}
    (h : InRO R a rec) : InRO R' a rec := by
  obtain ⟨c, hc, o, he, hl, hr⟩ := h
  exact ⟨c, hR c hc, o, he, hl, hr⟩

theorem oh_lpsIn_mono {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {L : BitVec 64} {lps : List Handle}
    (h : LpsIn R L lps) : LpsIn R' L lps := by
  obtain ⟨lw, hIn, hAt⟩ := h
  exact ⟨lw, oh_inRO_mono hR hIn, hAt⟩

theorem oh_inRO_whole {R : RO} {A : BitVec 64} {ws : List (BitVec 64)} (hc : (A, ws) ∈ R) : InRO R A ws :=
  ⟨(A, ws), hc, 0, by simp, by simp, by simp⟩

theorem oh_inRO_chunk {R : RO} {A : BitVec 64} {ws : List (BitVec 64)} (hc : (A, ws) ∈ R) (o n : Nat)
    (h : o + n ≤ ws.length) : InRO R (A + BitVec.ofNat 64 (8 * o)) ((ws.drop o).take n) := by
  have hl : ((ws.drop o).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
  refine ⟨(A, ws), hc, o, rfl, ?_, ?_⟩
  · rw [hl]; exact h
  · rw [hl]

theorem oh_getD_take_drop {α : Type} (l : List α) (o n i : Nat) (d : α) (hi : i < n) :
    ((l.drop o).take n).getD i d = l.getD (o + i) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp only [hi, ↓reduceIte]

theorem oh_getD_lt {α : Type} (l : List α) (n : Nat) (d : α) (h : n < l.length) : l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

variable [XHost]

theorem oh_roAcc_append : ∀ (R1 R2 : RO), ROAcc R1 → ROAcc R2 → ROAcc (R1 ++ R2)
  | [], _, _, h2 => h2
  | c :: R1, R2, h1, h2 => by
    show RdOK c.1 (8 * c.2.length) ∧ ROAcc (R1 ++ R2)
    exact ⟨h1.1, oh_roAcc_append R1 R2 h1.2 h2⟩

end Chunks

/-! ## The MS' TMAJ words as owned chunks -/

section Tm

def tmC : BitVec 64 → List TargetMajor → List (List (BitVec 64)) → RO
  | _, [], _ => []
  | A, _ :: ms, z => (A, tmOf (z.headD [])) :: tmC (A + 64#64) ms z.tail

theorem oh_getD_zero (z : List (List (BitVec 64))) : z.getD 0 [] = z.headD [] := by
  cases z <;> rfl

theorem oh_getD_succ (z : List (List (BitVec 64))) (c : Nat) : z.getD (c + 1) [] = z.tail.getD c [] := by
  cases z <;> simp

theorem tmC_mem : ∀ (A : BitVec 64) (ms : List TargetMajor) (z : List (List (BitVec 64))) (c : Nat),
    c < ms.length → (A + BitVec.ofNat 64 (64 * c), tmOf (z.getD c [])) ∈ tmC A ms z
  | _, [], _, _, hc => by simp at hc
  | A, _ :: ms, z, 0, _ => by
    have e1 : A + BitVec.ofNat 64 (64 * 0) = A := by simp
    rw [e1, oh_getD_zero]
    exact List.mem_cons_self
  | A, _ :: ms, z, c + 1, hc => by
    have e1 : A + BitVec.ofNat 64 (64 * (c + 1)) = A + 64#64 + BitVec.ofNat 64 (64 * c) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e1, oh_getD_succ]
    exact List.mem_cons_of_mem _ (tmC_mem (A + 64#64) ms z.tail c (by simp at hc; omega))

theorem tmC_region : ∀ (A : BitVec 64) (ms : List TargetMajor) (z : List (List (BitVec 64))),
    (∀ c, c < ms.length → (tmOf (z.getD c [])).length = 8) → A.toNat + 64 * ms.length ≤ 2 ^ 64 →
    ownCells (tmC A ms z) ⊢ memRegion A (64 * ms.length)
  | A, [], _, _, _ => by
    show (emp : SepProp) ⊢ memRegion A (64 * 0)
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | A, M :: ms, z, hl, hb => by
    show (A ↦₆₄* tmOf (z.headD [])) ∗ ownCells (tmC (A + 64#64) ms z.tail) ⊢
      memRegion A (64 * (ms.length + 1))
    simp only [List.length_cons] at hb hl
    have h0 : (tmOf (z.headD [])).length = 8 := by
      have := hl 0 (by omega)
      rw [oh_getD_zero] at this
      exact this
    rw [show 64 * (ms.length + 1) = 64 + 64 * ms.length by omega, memRegion_split A 64 (64 * ms.length) (by omega)]
    refine sepConj_mono ?_ ?_
    · have := words64_region A (tmOf (z.headD [])) (by rw [h0]; decide)
      rw [h0] at this
      exact this
    · have hA := oh_toNat_add_le A 64
      exact tmC_region (A + 64#64) ms z.tail (fun c hc => by
        have := hl (c + 1) (by omega)
        rw [oh_getD_succ] at this
        exact this) (by
        have e : (A + 64#64).toNat = (A + BitVec.ofNat 64 64).toNat := rfl
        omega)

variable [XHost]

theorem tmC_acc : ∀ (A : BitVec 64) (ms : List TargetMajor) (z : List (List (BitVec 64))) (n : Nat),
    WrOK A n → 64 * ms.length ≤ n → (∀ c, c < ms.length → (tmOf (z.getD c [])).length = 8) →
      ROAcc (tmC A ms z)
  | _, [], _, _, _, _, _ => by show True; trivial
  | A, M :: ms, z, n, hw, hn, hl => by
    simp only [List.length_cons] at hn hl
    have h0 : (tmOf (z.headD [])).length = 8 := by
      have := hl 0 (by omega)
      rw [oh_getD_zero] at this
      exact this
    show RdOK A (8 * (tmOf (z.headD [])).length) ∧ ROAcc (tmC (A + 64#64) ms z.tail)
    refine ⟨?_, tmC_acc (A + 64#64) ms z.tail (n - 64) (hw.sub 64 (n - 64) (by omega)) (by omega) ?_⟩
    · rw [h0]
      have := (RdOK.of_wr hw).sub 0 64 (by omega)
      simpa using this
    · intro c hc
      have := hl (c + 1) (by omega)
      rw [oh_getD_succ] at this
      exact this

end Tm

/-! ## The model: `classRecsRulesOk` keeps the recursors and their classes -/

/-- **The rules' answer, entry by entry**: as long as the shorter walked list; entry `j` is the `j`-th
recursor with the class `targetMajorAt` reads at its class index. -/
theorem edO_rro_spec (I : IndCtx RState) (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle)
    (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) :
    ∀ (cvs : List CValH) (cs : List Nat) (σ σ' : RState) (out : List (CValH × TargetMajor × List Handle)),
      @classRecsRulesOkF2 RState I mode feR pushed g recCls cvGs cvs cs σ = .ok (out, σ') →
        out.length = min cvs.length cs.length ∧
        ∀ j (hj : j < out.length) (h1 : j < cvs.length) (h2 : j < cs.length),
          (out[j]).1 = cvs[j] ∧ ∀ M, g.cls[cs[j]]? = some M → (out[j]).2.1 = M
  | [], cs, σ, σ', out, h => by
    have h' : (Except.ok ([], σ) : Except Stop (List (CValH × TargetMajor × List Handle) × RState)) =
        .ok (out, σ') := by
      rw [← h]; cases cs <;> rfl
    cases h'
    exact ⟨by simp, fun j hj => by simp at hj⟩
  | cvF2 :: cvs, [], σ, σ', out, h => by
    have h' : (Except.ok ([], σ) : Except Stop (List (CValH × TargetMajor × List Handle) × RState)) =
        .ok (out, σ') := by
      rw [← h]; rfl
    cases h'
    exact ⟨by simp, fun j hj => by simp at hj⟩
  | cvF2 :: cvs, c :: cs, σ, σ', out, h => by
    have e : @classRecsRulesOkF2 RState I mode feR pushed g recCls cvGs (cvF2 :: cvs) (c :: cs) = (do
        let rhss ← @classRulesOkMkF2 RState I mode feR pushed g recCls cvGs cvF2 c (g.ctors.getD c [])
        let m ← @targetMajorAtF2 RState I g.cls c
        let rest ← @classRecsRulesOkF2 RState I mode feR pushed g recCls cvGs cvs cs
        pure ((cvF2, m, rhss) :: rest)) := rfl
    rw [e] at h
    cases h1 : @classRulesOkMkF2 RState I mode feR pushed g recCls cvGs cvF2 c (g.ctors.getD c []) σ with
    | error e => rw [RM.bind_err h1] at h; cases h
    | ok q =>
      obtain ⟨rhss, σ1⟩ := q
      rw [RM.bind_ok h1] at h
      cases h2 : @targetMajorAtF2 RState I g.cls c σ1 with
      | error e => rw [RM.bind_err h2] at h; cases h
      | ok q2 =>
        obtain ⟨m, σ2⟩ := q2
        rw [RM.bind_ok h2] at h
        cases h3 : @classRecsRulesOkF2 RState I mode feR pushed g recCls cvGs cvs cs σ2 with
        | error e => rw [RM.bind_err h3] at h; cases h
        | ok q3 =>
          obtain ⟨rest, σ3⟩ := q3
          rw [RM.bind_ok h3] at h
          have h' : (Except.ok ((cvF2, m, rhss) :: rest, σ3) :
              Except Stop (List (CValH × TargetMajor × List Handle) × RState)) = .ok (out, σ') := h
          obtain ⟨ihl, ih⟩ := edO_rro_spec I mode feR pushed g recCls cvGs cvs cs σ2 σ3 rest h3
          cases h'
          refine ⟨by simp only [List.length_cons, ihl]; omega, ?_⟩
          intro j hj hj1 hj2
          match j with
          | 0 =>
            refine ⟨rfl, fun M hM => ?_⟩
            simp only [List.getElem_cons_zero] at hM ⊢
            simp only [targetMajorAtF2, hM] at h2
            have h2' : (Except.ok (M, σ1) : Except Stop (TargetMajor × RState)) = .ok (m, σ2) := h2
            cases h2'
            rfl
          | n + 1 =>
            simp only [List.getElem_cons_succ]
            exact ih n (by simpa using hj) (by simpa using hj1) (by simpa using hj2)

/-! ## The three laws and the field -/

section Laws

variable [XHost] (T : TierI)

def MORoom (a : IArgs T GA) (MO : G T → List (List (BitVec 64)) → SepProp) : Prop :=
  ∀ (g : G T) (z : List (List (BitVec 64))), EdG T a g →
    MO g z ⊢ ∃∗ K : SepProp,
      ⌜a.rt.toNat ≤ g.rt.toNat ∧
        (∀ c (hc : c < g.ms2.length), TmOK (g.ms2[c]) (tmOf (z.getD c []))) ∧
        ROAcc (tmC (slotW T g 5) g.ms2 z) ∧
        (ownCells (tmC (slotW T g 5) g.ms2 z) ∗ K ⊢ memRegion a.rt (g.rt.toNat - a.rt.toNat))⌝ ∗
      (ownCells (tmC (slotW T g 5) g.ms2 z) ∗ K)

def NfsTm (a : IArgs T GA) (MO : G T → List (List (BitVec 64)) → SepProp) : Prop :=
  ∀ (g : G T) (z : List (List (BitVec 64))), EdG T a g → ∀ h, (MO g z).holds h →
    ∀ c (hc : c < g.ms2.length), U32In a.a.R32 (tmDs (tmOf (z.getD c []))) (g.ms2[c]).ds ∧
      ∃ cw, InRO a.a.R (tmCtors (tmOf (z.getD c []))) cw ∧ CsAt (g.ms2[c]).ctors cw

/-- **`ib_class_rules_ok`'s `out`, strong**: the OUT words `ws` at `rax = rO`, the
rules' list of entry `j` at OUT word `4 + 4 j` a record of owned chunks `Rr` (one u32 handle per constructor), the
OUT record and `Rr` readable, and a remainder `K` making `[rO, rt')` with them. -/
def OutRhs (ndr : Nat) : Prop :=
  ∀ (yR : G4.P7.RkA) (out : List (CValH × TargetMajor × List Handle)) (s : MachineData) (rO rt' : BitVec 64),
    (G4.P7.rulesOkSig ndr).out yR out s rO rt' ⊢
      ∃∗ ws : List (BitVec 64), ∃∗ Rr : RO, ∃∗ K : SepProp,
        ⌜s.regs.rax.toBitVec = rO ∧ rO.toNat ≤ rt'.toNat ∧ G4.P7.OutOK yR.q.gw yR.cvw yR.q.rd.recCls out ws ∧
          ROAcc ((rO, ws) :: Rr) ∧
          (∀ j (hj : j < out.length), (out[j]).2.2.length = (out[j]).2.1.ctors.length ∧
            ∃ rw, InRO Rr (ws.getD (4 + 4 * j) 0#64) rw ∧ U32sAt (out[j]).2.2 rw) ∧
          ((rO ↦₆₄* ws) ∗ ownCells Rr ∗ K ⊢ memRegion rO (rt'.toNat - rO.toNat))⌝ ∗
        ((rO ↦₆₄* ws) ∗ ownCells Rr ∗ K)

/-- **The field `LawsEd.out_ret`** at `P = P0C T nd`, the SHAPE's records `rs` and
the owned part `MO`. -/
def OutRetF (nd : Nat) (nds : Nds) (a : IArgs T GA) (rs : List (BitVec 64))
    (MO : G T → List (List (BitVec 64)) → SepProp) : Prop :=
  ∀ (g : G T) (z : List (List (BitVec 64))) (pre : List Handle) (σ4 : RState) (cvGs : List CValH) (σ5 : RState)
    (out : List (CValH × TargetMajor × List Handle)) (σ6 : RState) (yR : G4.P7.RkA) (s : MachineData)
    (rO rt' : BitVec 64), EdG T a g →
    @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (some pre, σ4) →
    @classRecTysOkF2 RState T.I a.a.mode a.fe (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.p.k a.a.p.recs
      (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 = .ok (cvGs, σ5) →
    @classRecsRulesOkF2 RState T.I a.a.mode (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1 (cvGs.map (·.name))
      (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.rd.recCls cvGs cvGs a.a.rd.recCls (pushBumped T a cvGs σ5)
      = .ok (out, σ6) →
    yR.g = gOf a.a g.ms2 g.ctors g.ftc g.elim pre → yR.q.rd = a.a.rd → gMS yR.q.gw = g.w.getD 5 0#64 →
    yR.cvGs = cvGs → G4.P5.CvgRep cvGs rs yR.cvw → g.rt.toNat ≤ rO.toNat →
    MO g z ∗ memRegion g.rt (rO.toNat - g.rt.toNat) ∗ (G4.P7.rulesOkSig nds.ru).out yR out s rO rt' ⊢
      (P0C T nd).sig.out a.a (a.fe, out) s a.rt rt'

omit [XHost] in
theorem oh_tmMemberS {M : TargetMajor} {tm : List (BitVec 64)} (h : TmMember M tm) : TmMemberS M tm := by
  unfold TmMember at h
  unfold TmMemberS
  cases hm : M.member with
  | none => simp only [hm] at h ⊢; exact h
  | some i =>
    simp only [hm] at h ⊢
    obtain ⟨hne, hi⟩ := h
    refine ⟨hi, ?_⟩
    have hlt : (lo32 tm 2).toNat < 4294967296 := (lo32 tm 2).isLt
    have hne' : (lo32 tm 2).toNat ≠ 4294967295 := fun e => hne (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    omega

/-- **`out_ret` from the three laws**, for any owned part `MO`. -/
theorem edO_out_ret (nd : Nat) (nds : Nds) (a : IArgs T GA) (rs : List (BitVec 64))
    (MO : G T → List (List (BitVec 64)) → SepProp)
    (hc1 : ∀ c ∈ a.a.rd.recCls, c < nCls T a)
    (hc3 : a.a.rd.recCls.length = a.a.p.recs.length)
    (hrs : ∀ j (hj : j < a.a.p.recs.length),
      LpsIn a.a.R (rs.getD (6 * j + 3) 0#64) (a.a.p.recs[j]).cvR.lps)
    (hMO : MORoom T a MO) (hNfs : NfsTm T a MO) (hOut : OutRhs nds.ru) :
    OutRetF T nd nds a rs MO := by
  intro g z pre σ4 cvGs σ5 out σ6 yR s rO rt' hg _ hrto hrro _ hyrd hygw _ hcvg hrO
  obtain ⟨hlen, hout⟩ := edO_rro_spec T.I a.a.mode _ _ (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.rd.recCls
    cvGs cvGs a.a.rd.recCls _ σ6 out hrro
  have hlps := rto_lps_of T.I a.a.mode a.fe (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.p.k a.a.p.recs
    (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 σ5 cvGs hrto
  refine oh_fact (fun h hh => by
      obtain ⟨h1, hh1⟩ := oh_l hh
      exact hNfs g z hg h1 hh1) fun hNT => ?_
  refine entails_trans (sepConj_mono (hMO g z hg) (sepConj_mono_right (hOut yR out s rO rt'))) ?_
  refine oh_ex_l fun K => oh_pure_l fun ⟨hart, hTm, hCacc, hKreg⟩ => ?_
  refine oh_ex_rr fun ws => oh_ex_rr fun Rr => oh_ex_rr fun K' =>
    oh_pure_rr fun ⟨hrax, hrt', hOK, hacc, hrhs, hreg⟩ => ?_
  have memO : (rO, ws) ∈ ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ++ a.a.R :=
    List.mem_append_left _ List.mem_cons_self
  have subC : ∀ c ∈ tmC (slotW T g 5) g.ms2 z, c ∈ ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ++ a.a.R :=
    fun c hc => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
  have subRr : ∀ c ∈ Rr, c ∈ ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ++ a.a.R :=
    fun c hc => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
  have subR : ∀ c ∈ a.a.R, c ∈ ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ++ a.a.R :=
    fun c hc => List.mem_append_right _ hc
  have hwl : ws.length = 1 + 4 * out.length := hOK.1
  have hGOut : GOut (((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ++ a.a.R) a.a.R32 a.a.b
      s.regs.rax.toBitVec out := by
    rw [hrax]
    refine ⟨ws, oh_inRO_whole memO, hOK.1, hOK.2.1, fun j hj => ?_⟩
    obtain ⟨hw1, hw2, hw3⟩ := hOK.2.2 j hj
    have hj1 : j < cvGs.length := by omega
    have hj2 : j < a.a.rd.recCls.length := by omega
    have hjr : j < a.a.p.recs.length := by omega
    obtain ⟨hcv, hM⟩ := hout j hj hj1 hj2
    have hcN : a.a.rd.recCls[j] < g.ms2.length := by
      rw [hg.2.1]; exact hc1 _ (List.getElem_mem hj2)
    have hMj : (out[j]).2.1 = g.ms2[a.a.rd.recCls[j]] := hM _ (List.getElem?_eq_getElem hcN)
    have heIn := oh_inRO_chunk memO (1 + 4 * j) 4 (by omega)
    rw [show 8 * (1 + 4 * j) = 8 + 32 * j by omega] at heIn
    have hel : ((ws.drop (1 + 4 * j)).take 4).length = 4 := by
      simp only [List.length_take, List.length_drop]; omega
    have hE : ∀ i, i < 4 → ((ws.drop (1 + 4 * j)).take 4).getD i 0#64 = ws.getD (1 + 4 * j + i) 0#64 :=
      fun i hi => oh_getD_take_drop ws _ _ i _ hi
    have he0 : ((ws.drop (1 + 4 * j)).take 4).getD 0 0#64 = yR.cvw.getD (2 * j) 0#64 := by
      rw [hE 0 (by omega), Nat.add_zero]; exact hw1
    have he1 : oeLps ((ws.drop (1 + 4 * j)).take 4) = rs.getD (6 * j + 3) 0#64 := by
      show ((ws.drop (1 + 4 * j)).take 4).getD 1 0#64 = _
      rw [hE 1 (by omega), show 1 + 4 * j + 1 = 2 + 4 * j by omega, hw2]
      exact (hcvg.2 j hj1).2.2
    have he2 : oeTmaj ((ws.drop (1 + 4 * j)).take 4) =
        slotW T g 5 + BitVec.ofNat 64 (64 * a.a.rd.recCls[j]) := by
      show ((ws.drop (1 + 4 * j)).take 4).getD 2 0#64 = _
      rw [hE 2 (by omega), show 1 + 4 * j + 2 = 3 + 4 * j by omega, hw3, hygw, hyrd, oh_getD_lt _ _ _ hj2]
    have he3 : oeRhss ((ws.drop (1 + 4 * j)).take 4) = ws.getD (4 + 4 * j) 0#64 := by
      show ((ws.drop (1 + 4 * j)).take 4).getD 3 0#64 = _
      rw [hE 3 (by omega), show 1 + 4 * j + 3 = 4 + 4 * j by omega]
    obtain ⟨hrl, rw, hrwIn, hrwAt⟩ := hrhs j hj
    obtain ⟨hU, cw, hcwIn, hcwAt⟩ := hNT _ hcN
    have hT := hTm _ hcN
    have hzIn : InRO (((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ++ a.a.R)
        (slotW T g 5 + BitVec.ofNat 64 (64 * a.a.rd.recCls[j])) (tmOf (z.getD (a.a.rd.recCls[j]) [])) :=
      oh_inRO_whole (subC _ (tmC_mem _ _ z _ hcN))
    refine ⟨⟨(ws.drop (1 + 4 * j)).take 4, rw, heIn, hel, ?_, ?_, ?_, ?_, hrwAt, hrl⟩,
      (ws.drop (1 + 4 * j)).take 4, heIn, hel, ?_, tmOf (z.getD (a.a.rd.recCls[j]) []), ?_, ?_, ?_⟩
    · show (BitVec.setWidth 32 (((ws.drop (1 + 4 * j)).take 4).getD 0 0#64 >>> 32)).toNat = (out[j]).1.type
      rw [he0, hcv]
      exact (hcvg.2 j hj1).2.1
    · rw [he1]
      show LpsIn _ _ (out[j]).1.lps
      rw [hcv, hlps j hj1 hjr]
      exact oh_lpsIn_mono subR (hrs j hjr)
    · rw [he2, hMj]
      exact ⟨tmOf (z.getD (a.a.rd.recCls[j]) []), cw, hzIn, by rw [hT.len]; rfl,
        oh_tmMemberS hT.member, hT.nctors,
        oh_inRO_mono subR hcwIn, hcwAt⟩
    · rw [he3]
      exact oh_inRO_mono subRr hrwIn
    · show (BitVec.setWidth 32 (((ws.drop (1 + 4 * j)).take 4).getD 0 0#64)).toNat = (out[j]).1.name
      rw [he0, hcv]
      exact (hcvg.2 j hj1).1
    · rw [he2]
      exact hzIn
    · rw [hMj]
      exact hT
    · rw [hMj]
      exact hU
  have hRoAcc : ROAcc ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) := by
    show RdOK rO (8 * ws.length) ∧ ROAcc (tmC (slotW T g 5) g.ms2 z ++ Rr)
    exact ⟨hacc.1, oh_roAcc_append _ _ hCacc hacc.2⟩
  have hJ : ownCells ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ∗
      (K ∗ memRegion g.rt (rO.toNat - g.rt.toNat) ∗ K') ⊢ memRegion a.rt (rt'.toNat - a.rt.toNat) := by
    rw [oh_ownCells_cons, oh_ownCells_append]
    refine entails_trans (Entails.of_eq (by ac_rfl))
      (entails_trans (sepConj_mono hKreg
        (sepConj_mono_right (P := memRegion g.rt (rO.toNat - g.rt.toNat)) hreg)) ?_)
    exact entails_trans (sepConj_mono_right (oh_join g.rt rO rt' hrO hrt'))
      (oh_join a.rt g.rt rt' hart (by omega))
  show _ ⊢ ∃∗ Ro : RO, ⌜GOut (Ro ++ a.a.R) a.a.R32 a.a.b s.regs.rax.toBitVec out ∧ ROAcc Ro⌝ ∗
    (ownCells Ro ∗ RoomRest Ro a.rt rt')
  refine entails_trans ?_ (sepExists_intro (P := fun Ro : RO =>
    ⌜GOut (Ro ++ a.a.R) a.a.R32 a.a.b s.regs.rax.toBitVec out ∧ ROAcc Ro⌝ ∗
      (ownCells Ro ∗ RoomRest Ro a.rt rt'))
    ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)))
  refine Entails.pure_right ⟨hGOut, hRoAcc⟩ ?_
  refine entails_trans ?_ (sepConj_mono_right (sepExists_intro (P := fun J : SepProp =>
    ⌜(ownCells ((rO, ws) :: (tmC (slotW T g 5) g.ms2 z ++ Rr)) ∗ J) ⊢ memRegion a.rt (rt'.toNat - a.rt.toNat)⌝ ∗ J)
    (K ∗ memRegion g.rt (rO.toNat - g.rt.toNat) ∗ K')))
  refine entails_trans ?_ (sepConj_mono_right (Entails.pure_right hJ (entails_refl _)))
  rw [oh_ownCells_cons, oh_ownCells_append]
  exact Entails.of_eq (by ac_rfl)

end Laws

/-! ## `MORoom` at `madeC`: the owned parts tile the room, the NFS words given as owned bytes -/

section Made

variable [XHost] (T : TierI)

omit [XHost] in
theorem oh_nfsV3_body (q T' : BitVec 64) (n : Nat) (es : List NestCtorNf) (as' : List (BitVec 64))
    (hT : T'.toNat = q.toNat + 8 * (n - es.length)) (hl : as'.length = es.length) (hn : es.length ≤ n)
    (hb : q.toNat + 8 * n ≤ 2 ^ 64) :
    memRegion q (8 * (n - es.length)) ∗ (T' ↦₆₄* as') ⊢ memRegion q (8 * n) := by
  have hT' := T'.isLt
  have hw := words64_region T' as' (by omega)
  rw [hl] at hw
  have hq : q + BitVec.ofNat 64 (8 * (n - es.length)) = T' := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (n - es.length) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show q.toNat + 8 * (n - es.length) < 2 ^ 64 by omega)]
    omega
  refine entails_trans (sepConj_mono_right hw) ?_
  rw [← hq]
  exact oh_split q (8 * (n - es.length)) (8 * es.length) (8 * n) (by omega) (by omega)

/-- The MS' NFS words made, class by class (`msOwned` without the TMAJ words). -/
def msNfs : BitVec 64 → Nat → List TargetMajor → List (List (BitVec 64)) → SepProp
  | _, _, [], _ => emp
  | q, n, M :: ms, z =>
    (⌜(tmNfs (tmOf (z.headD []))).toNat = q.toNat + 8 * (n - M.nfs.length) ∧
      (asOf (z.headD [])).length = M.nfs.length⌝ ∗
      memRegion q (8 * (n - M.nfs.length)) ∗
        ((tmNfs (tmOf (z.headD []))) ↦₆₄* asOf (z.headD []))) ∗
      msNfs (q + BitVec.ofNat 64 (8 * n)) n ms z.tail

/-- `msPartOwned` without the TMAJ words. -/
def msNfsPart (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  ⌜msEnd T a g < 2 ^ 64 ∧ WrOK (slotW T g 5) (msEnd T a g - (slotW T g 5).toNat) ∧
    ∀ M ∈ g.ms2, M.nfs.length ≤ a.a.tbl.length⌝ ∗
    msNfs (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length g.ms2 z

/-- **The remainder `K` of `MORoom` at `madeC`**: `edOwned` without the TMAJ words. -/
def edRest (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  ccMade T a g (fun as => ftPart T a g (kM T a) (slotW T g 5) ∗ msNfsPart T a g z ∗
    ctRest T a g (slotW T g 7) as) ∗ fcPart T a g (nCls T a)

theorem oh_msOwned_split : ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor)
    (msw z : List (List (BitVec 64))),
    msOwned A q n ms msw z ⊢ ownCells (tmC A ms z) ∗ msNfs q n ms z
  | A, q, n, [], msw, z => by
    show (emp : SepProp) ⊢ emp ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  | A, q, n, _ :: ms, [], z => by
    show (⌜False⌝ : SepProp) ⊢ _
    exact fun _ hh => absurd hh.2 not_false
  | A, q, n, M :: ms, tm0 :: msw, z => by
    show (⌜TmOK M (tmOf (z.headD [])) ∧ G4.P3.TmKept tm0 (tmOf (z.headD [])) ∧
          (tmNfs (tmOf (z.headD []))).toNat = q.toNat + 8 * (n - M.nfs.length) ∧
          (asOf (z.headD [])).length = M.nfs.length⌝ ∗
        (A ↦₆₄* tmOf (z.headD [])) ∗ memRegion q (8 * (n - M.nfs.length)) ∗
          ((tmNfs (tmOf (z.headD []))) ↦₆₄* asOf (z.headD []))) ∗
        msOwned (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw z.tail ⊢
      ((A ↦₆₄* tmOf (z.headD [])) ∗ ownCells (tmC (A + 64#64) ms z.tail)) ∗
        ((⌜(tmNfs (tmOf (z.headD []))).toNat = q.toNat + 8 * (n - M.nfs.length) ∧
            (asOf (z.headD [])).length = M.nfs.length⌝ ∗
          memRegion q (8 * (n - M.nfs.length)) ∗
            ((tmNfs (tmOf (z.headD []))) ↦₆₄* asOf (z.headD []))) ∗
          msNfs (q + BitVec.ofNat 64 (8 * n)) n ms z.tail)
    refine oh_pure_l fun hp => ?_
    refine entails_trans (sepConj_mono_right (oh_msOwned_split _ _ _ ms msw z.tail)) ?_
    refine entails_trans (pure_intro
      (φ := (tmNfs (tmOf (z.headD []))).toNat = q.toNat + 8 * (n - M.nfs.length) ∧
        (asOf (z.headD [])).length = M.nfs.length) ⟨hp.2.2.1, hp.2.2.2⟩) ?_
    exact Entails.of_eq (by ac_rfl)

theorem oh_msOwned_tmok : ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor)
    (msw z : List (List (BitVec 64))) h,
    (msOwned A q n ms msw z).holds h → ∀ c (hc : c < ms.length), TmOK (ms[c]) (tmOf (z.getD c []))
  | _, _, _, [], _, _, _, _, c, hc => by simp at hc
  | _, _, _, _ :: _, [], _, _, hh, _, _ => absurd hh.2 not_false
  | A, q, n, M :: ms, tm0 :: msw, z, h, hh, c, hc => by
    obtain ⟨_, h2, -, -, hh1, hh2⟩ := hh
    match c, hc with
    | 0, _ =>
      rw [oh_getD_zero]
      exact (oh_pure hh1).1.1
    | c + 1, hc =>
      rw [oh_getD_succ]
      exact oh_msOwned_tmok _ _ _ ms msw z.tail h2 hh2 c (by simp at hc; omega)

theorem oh_msNfs_region : ∀ (q : BitVec 64) (n : Nat) (ms : List TargetMajor)
    (z : List (List (BitVec 64))), (∀ M ∈ ms, M.nfs.length ≤ n) → q.toNat + 8 * n * ms.length ≤ 2 ^ 64 →
    msNfs q n ms z ⊢ memRegion q (8 * n * ms.length)
  | q, n, [], _, _, _ => by
    show (emp : SepProp) ⊢ memRegion q (8 * n * 0)
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | q, n, M :: ms, z, hM, hb => by
    show (⌜(tmNfs (tmOf (z.headD []))).toNat = q.toNat + 8 * (n - M.nfs.length) ∧
          (asOf (z.headD [])).length = M.nfs.length⌝ ∗
        memRegion q (8 * (n - M.nfs.length)) ∗
          ((tmNfs (tmOf (z.headD []))) ↦₆₄* asOf (z.headD []))) ∗
        msNfs (q + BitVec.ofNat 64 (8 * n)) n ms z.tail ⊢
      memRegion q (8 * n * (ms.length + 1))
    refine oh_pure_l fun hq0 => ?_
    have e : 8 * n * (ms.length + 1) = 8 * n + 8 * n * ms.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    simp only [List.length_cons] at hb
    rw [e] at hb ⊢
    rw [memRegion_split q (8 * n) (8 * n * ms.length) (by omega)]
    have hq := oh_toNat_add_le q (8 * n)
    exact sepConj_mono
      (oh_nfsV3_body q (tmNfs (tmOf (z.headD []))) n M.nfs (asOf (z.headD [])) hq0.1 hq0.2
        (hM M List.mem_cons_self) (by omega))
      (oh_msNfs_region _ n ms z.tail (fun M' hM' => hM M' (List.mem_cons_of_mem _ hM')) (by omega))

theorem oh_msPart_split (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) :
    msPartOwned T a g z ⊢ ownCells (tmC (slotW T g 5) g.ms2 z) ∗ msNfsPart T a g z := by
  unfold msPartOwned msNfsPart
  refine pure_elim fun hp => ?_
  refine Entails.sepExists_elim fun msw => ?_
  refine Entails.pure_left fun _ => ?_
  refine entails_trans (oh_msOwned_split _ _ _ _ msw z) ?_
  exact sepConj_mono_right (Entails.pure_right hp (entails_refl _))

/-- A part independent of the CTORS addresses floats out of `ccMade`. -/
theorem oh_ccMade_float (a : IArgs T GA) (g : G T) (C : SepProp) (Q Q' : List (BitVec 64) → SepProp)
    (h : ∀ as, Q as ⊢ C ∗ Q' as) : ccMade T a g Q ⊢ C ∗ ccMade T a g Q' := by
  unfold ccMade
  refine sepExists_elim fun as => pure_elim fun hp => ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (h as))) ?_
  refine entails_trans ?_ (sepConj_mono_right (sepExists_intro (P := fun y : List (BitVec 64) =>
    ⌜y.length = g.ctors.length ∧ RdOK (slotW T g 6) (8 * y.length) ∧ ∀ c ∈ y, RdOK c 8⌝ ∗
      ((slotW T g 6) ↦₆₄* y) ∗ RMcCc.cctlNs y g.ctors ∗ Q' y) as))
  refine entails_trans ?_ (sepConj_mono_right (Entails.pure_right hp (entails_refl _)))
  exact Entails.of_eq (by ac_rfl)

theorem oh_ccMade_elim (a : IArgs T GA) (g : G T) (Q : List (BitVec 64) → SepProp) (F R : SepProp)
    (h : ∀ as, ((slotW T g 6) ↦₆₄* as) ∗ RMcCc.cctlNs as g.ctors ∗ Q as ∗ F ⊢ R) : ccMade T a g Q ∗ F ⊢ R := by
  unfold ccMade
  refine oh_ex_l fun as => oh_pure_l fun _ => ?_
  exact entails_trans (Entails.of_eq (by ac_rfl)) (h as)

/-- **`edOwned` is the TMAJ words beside `edRest`.** -/
theorem oh_edOwned_split (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) :
    edOwned T a g z ⊢ ownCells (tmC (slotW T g 5) g.ms2 z) ∗ edRest T a g z := by
  unfold edOwned edRest
  refine entails_trans (sepConj_mono_left (oh_ccMade_float T a g (ownCells (tmC (slotW T g 5) g.ms2 z))
    (fun as => callsPartOwned T a g (slotW T g 7) as z)
    (fun as => ftPart T a g (kM T a) (slotW T g 5) ∗ msNfsPart T a g z ∗ ctRest T a g (slotW T g 7) as)
    fun as => ?_)) (Entails.of_eq (sepConj_assoc _ _ _))
  show ftPart T a g (kM T a) (slotW T g 5) ∗ msPartOwned T a g z ∗ ctRest T a g (slotW T g 7) as ⊢
    ownCells (tmC (slotW T g 5) g.ms2 z) ∗
      (ftPart T a g (kM T a) (slotW T g 5) ∗ msNfsPart T a g z ∗ ctRest T a g (slotW T g 7) as)
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (oh_msPart_split T a g z))) ?_
  exact Entails.of_eq (by ac_rfl)

/-- **`madeC .ed`'s own layout facts**, read off the owned part. -/
theorem oh_edOwned_facts (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) (h)
    (hh : (edOwned T a g z).holds h) :
    a.rt.toNat ≤ (slotW T g 4).toNat ∧ (slotW T g 4).toNat + 4 * kM T a ≤ (slotW T g 5).toNat ∧
    msEnd T a g < 2 ^ 64 ∧ WrOK (slotW T g 5) (msEnd T a g - (slotW T g 5).toNat) ∧
    (∀ c (hc : c < g.ms2.length), TmOK (g.ms2[c]) (tmOf (z.getD c []))) ∧
    msEnd T a g ≤ (slotW T g 7).toNat ∧ (slotW T g 7).toNat + round8 (4 * nCls T a) ≤ g.rt.toNat := by
  obtain ⟨_, _, -, -, hcc, hfc⟩ := hh
  obtain ⟨as, hcc⟩ := hcc
  obtain ⟨-, hcc⟩ := oh_pure hcc
  obtain ⟨_, hcc⟩ := oh_r hcc
  obtain ⟨_, hcp⟩ := oh_r hcc
  obtain ⟨_, hft⟩ := oh_l hcp
  obtain ⟨_, hrest⟩ := oh_r hcp
  obtain ⟨_, hms⟩ := oh_l hrest
  obtain ⟨_, hct⟩ := oh_r hrest
  obtain ⟨vs, hft⟩ := hft
  obtain ⟨⟨-, -, -, f1, f2, -⟩, -⟩ := oh_pure hft
  obtain ⟨⟨f3, f4, -⟩, hmo⟩ := oh_pure hms
  obtain ⟨rs, J, hct⟩ := hct
  obtain ⟨⟨f5, -, -, -⟩, -⟩ := oh_pure hct
  obtain ⟨us, hfc⟩ := hfc
  obtain ⟨⟨-, -, -, -, f6, -⟩, -⟩ := oh_pure hfc
  obtain ⟨msw, hmo⟩ := hmo
  obtain ⟨-, hmo⟩ := oh_pure hmo
  exact ⟨f1, f2, f3, f4, oh_msOwned_tmok _ _ _ _ msw z _ hmo, f5, f6⟩

theorem oh_ft_region (a : IArgs T GA) (g : G T) :
    ftPart T a g (kM T a) (slotW T g 5) ⊢ memRegion a.rt ((slotW T g 5).toNat - a.rt.toNat) := by
  unfold ftPart
  refine sepExists_elim fun vs => pure_elim fun ⟨hl, _, _, h1, h2, _⟩ => ?_
  have h5 := (slotW T g 5).isLt
  have hw := oh_words32_region (slotW T g 4) vs (by omega)
  rw [hl] at hw
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hw)) ?_
  refine entails_trans (sepConj_mono_right (oh_split (slotW T g 4) (4 * kM T a)
    ((slotW T g 5).toNat - ((slotW T g 4).toNat + 4 * kM T a)) ((slotW T g 5).toNat - (slotW T g 4).toNat)
    (by omega) (by omega))) ?_
  exact oh_join a.rt (slotW T g 4) (slotW T g 5) h1 (by omega)

omit [XHost] in
theorem oh_roomRecs_region : ∀ (a b : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64))),
    G4T.ClassesCtors.RoomRecs a b rs ⊢ memRegion a (b.toNat - a.toNat)
  | _, _, [] => entails_refl _
  | a, b, r :: rs => by
    show (⌜a.toNat ≤ r.1.toNat ∧ r.1.toNat + 8 * r.2.length ≤ b.toNat⌝ ∗ memRegion a (r.1.toNat - a.toNat) ∗
      (r.1 ↦₆₄* r.2) ∗ G4T.ClassesCtors.RoomRecs (r.1 + BitVec.ofNat 64 (8 * r.2.length)) b rs) ⊢ _
    refine pure_elim fun ⟨h1, h2⟩ => ?_
    have hb := b.isLt
    have hn := oh_toNat_add r.1 (8 * r.2.length) (by omega)
    refine entails_trans (sepConj_mono_right (sepConj_mono (words64_region r.1 r.2 (by omega))
      (oh_roomRecs_region _ b rs))) ?_
    rw [hn]
    refine entails_trans (sepConj_mono_right (oh_split r.1 (8 * r.2.length)
      (b.toNat - (r.1.toNat + 8 * r.2.length)) (b.toNat - r.1.toNat) (by omega) (by omega))) ?_
    exact oh_join a r.1 b h1 (by omega)

theorem oh_ct_region (a : IArgs T GA) (g : G T) (as : List (BitVec 64)) :
    ((slotW T g 6) ↦₆₄* as) ∗ RMcCc.cctlNs as g.ctors ∗ ctRest T a g (slotW T g 7) as ⊢
      memRegion (BitVec.ofNat 64 (msEnd T a g))
        ((slotW T g 7).toNat - (BitVec.ofNat 64 (msEnd T a g)).toNat) := by
  unfold ctRest
  refine oh_ex_rr fun rs => oh_ex_rr fun J => oh_pure_rr fun ⟨_, _, _, hent⟩ => ?_
  exact entails_trans hent.2 (oh_roomRecs_region _ _ rs)

theorem oh_fc_region (a : IArgs T GA) (g : G T) :
    fcPart T a g (nCls T a) ⊢ memRegion (slotW T g 7) (g.rt.toNat - (slotW T g 7).toNat) := by
  unfold fcPart
  refine sepExists_elim fun us => pure_elim fun ⟨hl, _, _, _, h1, _⟩ => ?_
  have hr := g.rt.isLt
  have h8 : 4 * nCls T a ≤ round8 (4 * nCls T a) := by unfold round8; omega
  have hw := oh_words32_region (slotW T g 7) us (by omega)
  rw [hl] at hw
  refine entails_trans (sepConj_mono_left hw) ?_
  refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
  refine entails_trans (sepConj_mono_left (oh_split (slotW T g 7) (4 * nCls T a)
    (round8 (4 * nCls T a) - 4 * nCls T a) (round8 (4 * nCls T a)) (by omega) (by omega))) ?_
  exact oh_split (slotW T g 7) (round8 (4 * nCls T a))
    (g.rt.toNat - ((slotW T g 7).toNat + round8 (4 * nCls T a))) (g.rt.toNat - (slotW T g 7).toNat)
    (by omega) (by omega)

theorem oh_ms_region (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64)))
    (hg : g.ms2.length = nCls T a)
    (hTm : ∀ c (hc : c < g.ms2.length), TmOK (g.ms2[c]) (tmOf (z.getD c []))) :
    ownCells (tmC (slotW T g 5) g.ms2 z) ∗ msNfsPart T a g z ⊢
      memRegion (slotW T g 5) ((BitVec.ofNat 64 (msEnd T a g)).toNat - (slotW T g 5).toNat) := by
  unfold msNfsPart
  refine oh_pure_r fun ⟨hme, _, hnfs⟩ => ?_
  have hme' : msEnd T a g = (slotW T g 5).toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hme]
  have hq := oh_toNat_add (slotW T g 5) (64 * nCls T a) (by omega)
  have hl : ∀ c, c < g.ms2.length → (tmOf (z.getD c [])).length = 8 := fun c hc => (hTm c hc).len
  refine entails_trans (sepConj_mono (tmC_region _ _ z hl (by rw [hg]; omega))
    (oh_msNfs_region _ _ _ z hnfs (by rw [hq, hg]; omega))) ?_
  rw [hg]
  exact oh_split (slotW T g 5) (64 * nCls T a) (8 * a.a.tbl.length * nCls T a)
    (msEnd T a g - (slotW T g 5).toNat) (by omega) (by omega)

/-- **The TMAJ words and `edRest` are the room `[a.rt, g.rt)`.** -/
theorem oh_edRest_region (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64)))
    (hg : EdG T a g) (hTm : ∀ c (hc : c < g.ms2.length), TmOK (g.ms2[c]) (tmOf (z.getD c [])))
    (f1 : a.rt.toNat ≤ (slotW T g 4).toNat) (f2 : (slotW T g 4).toNat + 4 * kM T a ≤ (slotW T g 5).toNat)
    (f3 : msEnd T a g < 2 ^ 64) (f5 : msEnd T a g ≤ (slotW T g 7).toNat)
    (f6 : (slotW T g 7).toNat + round8 (4 * nCls T a) ≤ g.rt.toNat) :
    ownCells (tmC (slotW T g 5) g.ms2 z) ∗ edRest T a g z ⊢ memRegion a.rt (g.rt.toNat - a.rt.toNat) := by
  have hme' : msEnd T a g = (slotW T g 5).toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := rfl
  have hM : (BitVec.ofNat 64 (msEnd T a g)).toNat = msEnd T a g := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f3]
  unfold edRest
  refine entails_trans (Entails.of_eq (by ac_rfl)) (oh_ccMade_elim T a g
    (fun as => ftPart T a g (kM T a) (slotW T g 5) ∗ msNfsPart T a g z ∗ ctRest T a g (slotW T g 7) as)
    (ownCells (tmC (slotW T g 5) g.ms2 z) ∗ fcPart T a g (nCls T a))
    (memRegion a.rt (g.rt.toNat - a.rt.toNat)) fun as => ?_)
  show ((slotW T g 6) ↦₆₄* as) ∗ RMcCc.cctlNs as g.ctors ∗
      (ftPart T a g (kM T a) (slotW T g 5) ∗ msNfsPart T a g z ∗ ctRest T a g (slotW T g 7) as) ∗
      (ownCells (tmC (slotW T g 5) g.ms2 z) ∗ fcPart T a g (nCls T a)) ⊢ _
  refine entails_trans (Entails.of_eq (by ac_rfl)) (entails_trans (sepConj_mono (oh_ft_region T a g)
    (sepConj_mono (oh_ms_region T a g z hg.2.1 hTm)
      (sepConj_mono (oh_ct_region T a g as) (oh_fc_region T a g)))) ?_)
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (oh_join (BitVec.ofNat 64 (msEnd T a g))
    (slotW T g 7) g.rt (by omega) (by omega)))) ?_
  refine entails_trans (sepConj_mono_right (oh_join (slotW T g 5) (BitVec.ofNat 64 (msEnd T a g)) g.rt
    (by omega) (by omega))) ?_
  exact oh_join a.rt (slotW T g 5) g.rt (by omega) (by omega)

theorem moRoom_C (a : IArgs T GA) : MORoom T a (edOwned T a) := by
  intro g z hg
  refine oh_fact (fun h hh => oh_edOwned_facts T a g z h hh) fun ⟨f1, f2, f3, f4, hTm, f5, f6⟩ => ?_
  have hme' : msEnd T a g = (slotW T g 5).toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := rfl
  have hN' : g.ms2.length = nCls T a := hg.2.1
  have hl : ∀ c, c < g.ms2.length → (tmOf (z.getD c [])).length = 8 := fun c hc => (hTm c hc).len
  refine entails_trans (oh_edOwned_split T a g z) ?_
  refine entails_trans ?_ (sepExists_intro (P := fun K : SepProp =>
    ⌜a.rt.toNat ≤ g.rt.toNat ∧
      (∀ c (hc : c < g.ms2.length), TmOK (g.ms2[c]) (tmOf (z.getD c []))) ∧
      ROAcc (tmC (slotW T g 5) g.ms2 z) ∧
      (ownCells (tmC (slotW T g 5) g.ms2 z) ∗ K ⊢ memRegion a.rt (g.rt.toNat - a.rt.toNat))⌝ ∗
    (ownCells (tmC (slotW T g 5) g.ms2 z) ∗ K)) (edRest T a g z))
  exact Entails.pure_right ⟨by omega, hTm, tmC_acc _ _ z _ f4 (by rw [hN']; omega) hl,
    oh_edRest_region T a g z hg hTm f1 f2 f3 f5 f6⟩ (entails_refl _)

/-- `CsRep` gives `CsAt`: `csName cw j` IS `lo32 cw (3 * j)` and the field-count word is the same conjunct, so
the only thing `CsAt` asks that `CsRep` does not mention is nothing at all. -/
theorem oh_csAt_of_csRep {cs : List (CValH × Nat)} {cw : List (BitVec 64)} (h : CsRep cs cw) : CsAt cs cw :=
  ⟨h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.2⟩⟩

/-- **Every class's MADE words keep the INPUT's** (`G4.P3.TmKept`, the second conjunct of `tmajOwned`'s pure
block): words 3 (ds), 4 (CS) and 6 (pfvs) among them. -/
theorem oh_msOwned_kept : ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor)
    (msw z : List (List (BitVec 64))) h,
    (msOwned A q n ms msw z).holds h →
      ∀ c (hc : c < ms.length), G4.P3.TmKept (msw.getD c []) (tmOf (z.getD c []))
  | _, _, _, [], _, _, _, _, c, hc => by simp at hc
  | _, _, _, _ :: _, [], _, _, hh, _, _ => absurd hh.2 not_false
  | A, q, n, M :: ms, tm0 :: msw, z, h, hh, c, hc => by
    obtain ⟨_, h2, -, -, hh1, hh2⟩ := hh
    match c, hc with
    | 0, _ =>
      rw [oh_getD_zero, oh_getD_zero]
      exact (oh_pure hh1).1.2.1
    | c + 1, hc =>
      rw [oh_getD_succ, oh_getD_succ]
      exact oh_msOwned_kept _ _ _ ms msw z.tail h2 hh2 c (by simp at hc; omega)

/-- **`NfsTm` at `madeC`, with no hypothesis.** The made TMAJ's ds list and CS array sit at the INPUT's
addresses - `TmKept` keeps words 3 and 4 - and `msPart`'s `MsLink` pins exactly those
addresses into the chunks: the ds list in the u32 chunks `a.a.R32`, the CS array in `a.a.R` with its `CsRep`.
So the pin transfers from the input words to the made ones and nothing of the call has to be re-read. -/
theorem nfsTm_C (a : IArgs T GA) : NfsTm T a (edOwned T a) := by
  intro g z hg h hh c hc
  obtain ⟨_, _, -, -, hcc, -⟩ := hh
  obtain ⟨as, hcc⟩ := hcc
  obtain ⟨-, hcc⟩ := oh_pure hcc
  obtain ⟨_, hcc⟩ := oh_r hcc
  obtain ⟨_, hcp⟩ := oh_r hcc
  obtain ⟨_, hrest⟩ := oh_r hcp
  obtain ⟨_, hms⟩ := oh_l hrest
  obtain ⟨-, hmo⟩ := oh_pure hms
  obtain ⟨msw, hmo⟩ := hmo
  obtain ⟨hlk, hmo⟩ := oh_pure hmo
  have hkept := oh_msOwned_kept _ _ _ _ msw z _ hmo c hc
  have hc' : c < nCls T a := by rw [← hg.2.1]; exact hc
  obtain ⟨-, -, hpin⟩ := hlk.2 c hc'
  obtain ⟨hds, -, cw, hcw, hrep⟩ := hpin hc
  refine ⟨?_, cw, ?_, oh_csAt_of_csRep hrep⟩
  · rw [show tmDs (tmOf (z.getD c [])) = tmDs (msw.getD c []) from hkept.1 3 (by decide) (by decide)]
    exact hds
  · rw [show tmCtors (tmOf (z.getD c [])) = tmCtors (msw.getD c []) from hkept.1 4 (by decide) (by decide)]
    exact hcw

theorem edO_out_ret_C (nd : Nat) (nds : Nds) (a : IArgs T GA) (rs : List (BitVec 64))
    (hc1 : ∀ c ∈ a.a.rd.recCls, c < nCls T a)
    (hc3 : a.a.rd.recCls.length = a.a.p.recs.length)
    (hrs : ∀ j (hj : j < a.a.p.recs.length),
      LpsIn a.a.R (rs.getD (6 * j + 3) 0#64) (a.a.p.recs[j]).cvR.lps)
    (hNfs : NfsTm T a (edOwned T a)) (hOut : OutRhs nds.ru) :
    OutRetF T nd nds a rs (edOwned T a) :=
  edO_out_ret T nd nds a rs (edOwned T a) hc1 hc3 hrs (moRoom_C T a) hNfs hOut

end Made

section Rhs

/-! ### Owned u32 cells as 64-bit words -/

theorem oh_bytesW32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem oh_region_four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := oh_bytesW32_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

theorem oh_ex_r {α : Sort _} {P S : SepProp} {R : α → SepProp} (h : ∀ x, P ∗ R x ⊢ S) :
    P ∗ (∃∗ x, R x) ⊢ S := by
  rw [sepConj_sepExists]
  exact sepExists_elim h

/-- Two existentials on the right, given both witnesses. -/
theorem oh_intro2 {α β : Sort _} {P : SepProp} {R : α → β → SepProp} (x : α) (y : β) (h : P ⊢ R x y) :
    P ⊢ ∃∗ a, ∃∗ b, R a b :=
  entails_trans h (entails_trans (sepExists_intro (P := R x) y)
    (sepExists_intro (P := fun a => ∃∗ b, R a b) x))

/-- Three existentials on the right, given the witnesses. -/
theorem oh_intro3 {α β γ : Sort _} {P : SepProp} {R : α → β → γ → SepProp} (x : α) (y : β) (z : γ)
    (h : P ⊢ R x y z) : P ⊢ ∃∗ a, ∃∗ b, ∃∗ c, R a b c :=
  entails_trans h (entails_trans (sepExists_intro (P := R x y) z)
    (entails_trans (sepExists_intro (P := fun b => ∃∗ c, R x b c) y)
      (sepExists_intro (P := fun a => ∃∗ b, ∃∗ c, R a b c) x)))

/-- The cell that fills the odd tail of a u32 list (none when the count is even). -/
def padOdd (n : Nat) (p : BitVec 32) : List (BitVec 32) := if n % 2 = 0 then [] else [p]

theorem oh_padOdd_length (n : Nat) (p : BitVec 32) : (padOdd n p).length = n % 2 := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  unfold padOdd
  rcases h with h | h
  · simp [h]
  · simp [show ¬(n % 2 = 0) from by omega, h]

theorem oh_round8_pad (n : Nat) : round8 (4 * n) - 4 * n = 4 * (n % 2) := by
  unfold round8; omega

theorem oh_round8_words (n : Nat) : 8 * ((n + 1) / 2) = round8 (4 * n) := by
  unfold round8; omega

open ConLecheX86.Prove.Env.Halves (join32 halves_join length_join32 u32At_join32 words_halves)

/-- The u32 cells `vs` (an even count) are the words `join32 vs`. -/
theorem oh_words32_join (a : BitVec 64) (vs : List (BitVec 32)) (h : vs.length % 2 = 0) :
    X86WP.Heap.pointsToWords32 a vs = (a ↦₆₄* join32 vs) := by
  rw [words_halves a (join32 vs), halves_join vs h]

theorem oh_extract_lo (w : BitVec 64) : w.extractLsb' 0 32 = BitVec.setWidth 32 w := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

theorem oh_extract_hi (w : BitVec 64) : w.extractLsb' 32 32 = BitVec.setWidth 32 (w >>> 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The u32 number `i` of `join32 vs` as `KCallees.u32At` reads it is `vs[i]`. -/
theorem oh_u32At_join (vs : List (BitVec 32)) (h : vs.length % 2 = 0) (i : Nat) (hi : i < vs.length) :
    u32At (join32 vs) i = vs.getD i 0 := by
  rw [← u32At_join32 vs h i hi]
  have h2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
  unfold u32At
  rcases h2 with h2 | h2
  · rw [if_pos h2, h2, Nat.mul_zero, oh_extract_lo]
    rfl
  · rw [if_neg (by omega), h2, Nat.mul_one, oh_extract_hi]
    rfl

/-- **The words a handle list was packed into hold it** (`U32sAt`, the form `GOut` reads the rules in). -/
theorem oh_u32sAt_join (hs : List Handle) (vs : List (BitVec 32)) (p : BitVec 32)
    (hv : vs.map BitVec.toNat = hs) : U32sAt hs (join32 (vs ++ padOdd vs.length p)) := by
  subst hv
  have hlen : (vs ++ padOdd vs.length p).length % 2 = 0 := by
    rw [List.length_append, oh_padOdd_length]; omega
  have hvs : vs.length = (vs.map BitVec.toNat).length := by rw [List.length_map]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [length_join32 _ hlen, List.length_append, oh_padOdd_length]; omega
  · have hjv : j < vs.length := by rw [List.length_map] at hj; omega
    have hj' : j < (vs ++ padOdd vs.length p).length := by rw [List.length_append]; omega
    rw [oh_u32At_join _ hlen j hj']
    have hg : (vs ++ padOdd vs.length p).getD j 0 = vs.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjv]
    have hgv : vs.getD j (0 : BitVec 32) = vs[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjv]
    rw [hg, hgv, List.getElem_map]

/-- **A packed handle list is an owned chunk**: the cells plus their padding are `(A, rw)` with `U32sAt`. -/
theorem oh_chunk_of_cells (A : BitVec 64) (hs : List Handle) (vs : List (BitVec 32)) (p : BitVec 32)
    (hv : vs.map BitVec.toNat = hs) :
    X86WP.Heap.pointsToWords32 A (vs ++ padOdd vs.length p) ⊢
      ∃∗ rw : List (BitVec 64), ⌜U32sAt hs rw ∧ 8 * rw.length = round8 (4 * hs.length)⌝ ∗ (A ↦₆₄* rw) := by
  have hlen : (vs ++ padOdd vs.length p).length % 2 = 0 := by
    rw [List.length_append, oh_padOdd_length]; omega
  have hvs : vs.length = hs.length := by rw [← hv, List.length_map]
  rw [oh_words32_join A _ hlen]
  refine entails_trans ?_ (sepExists_intro (P := fun rw : List (BitVec 64) =>
    ⌜U32sAt hs rw ∧ 8 * rw.length = round8 (4 * hs.length)⌝ ∗ (A ↦₆₄* rw))
    (join32 (vs ++ padOdd vs.length p)))
  refine Entails.pure_right ⟨oh_u32sAt_join hs vs p hv, ?_⟩ (entails_refl _)
  rw [length_join32 _ hlen, List.length_append, oh_padOdd_length, hvs, ← oh_round8_words]
  omega

theorem oh_join4 (r A q r' : BitVec 64) (n : Nat) (h1 : r.toNat ≤ A.toNat) (h2 : A.toNat + n ≤ q.toNat)
    (h3 : q.toNat ≤ r'.toNat) (hA : (A + BitVec.ofNat 64 n).toNat = A.toNat + n) {P Q : SepProp}
    (hP : P ⊢ memRegion A n) (hQ : Q ⊢ memRegion q (r'.toNat - q.toNat)) :
    memRegion r (A.toNat - r.toNat) ∗
        (P ∗ (memRegion (A + BitVec.ofNat 64 n) (q.toNat - (A.toNat + n)) ∗ Q))
      ⊢ memRegion r (r'.toNat - r.toNat) := by
  refine entails_trans (sepConj_mono_right (sepConj_mono hP (sepConj_mono_right hQ))) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (entails_trans (Entails.of_eq (show
      memRegion (A + BitVec.ofNat 64 n) (q.toNat - (A.toNat + n)) ∗ memRegion q (r'.toNat - q.toNat)
    = memRegion (A + BitVec.ofNat 64 n) (q.toNat - (A + BitVec.ofNat 64 n).toNat) ∗
        memRegion q (r'.toNat - q.toNat) from by rw [hA]))
    (oh_join (A + BitVec.ofNat 64 n) q r' (by omega) h3)))) ?_
  refine entails_trans (sepConj_mono_right (entails_trans (Entails.of_eq (show
      memRegion A n ∗ memRegion (A + BitVec.ofNat 64 n) (r'.toNat - (A + BitVec.ofNat 64 n).toNat)
    = memRegion A ((A + BitVec.ofNat 64 n).toNat - A.toNat) ∗
        memRegion (A + BitVec.ofNat 64 n) (r'.toNat - (A + BitVec.ofNat 64 n).toNat)
    from by rw [hA]; congr 2; omega))
    (oh_join A (A + BitVec.ofNat 64 n) r' (by omega) (by omega)))) ?_
  exact oh_join r A r' h1 (by omega)

variable [XHost]

/-- **A segment is an owned, readable chunk** with the list in it. -/
theorem oh_hsSeg_chunk (A : BitVec 64) (hs : List Handle) :
    G4.P7.HsSeg A hs ⊢ ∃∗ rw : List (BitVec 64),
      ⌜U32sAt hs rw ∧ 8 * rw.length = round8 (4 * hs.length) ∧ RdOK A (8 * rw.length)⌝ ∗ (A ↦₆₄* rw) := by
  unfold G4.P7.HsSeg
  refine pure_elim fun hrd => ?_
  unfold G4.P1.HsOut
  refine oh_ex_l fun vs => ?_
  refine oh_pure_l fun hv => ?_
  have hvs : vs.length = hs.length := by rw [← hv.1, List.length_map]
  have hcells : X86WP.Heap.pointsToWords32 A vs ∗
      memRegion (A + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length) ⊢
      ∃∗ rw : List (BitVec 64), ⌜U32sAt hs rw ∧ 8 * rw.length = round8 (4 * hs.length)⌝ ∗ (A ↦₆₄* rw) := by
    have hpar : hs.length % 2 = 0 ∨ hs.length % 2 = 1 := by omega
    rcases hpar with hp | hp
    · have hpad : round8 (4 * hs.length) - 4 * hs.length = 0 := by rw [oh_round8_pad, hp]
      have hp0 : padOdd vs.length (0#32) = [] := by
        unfold padOdd; simp [show vs.length % 2 = 0 from by omega]
      rw [hpad, memRegion_zero, sepConj_emp]
      refine entails_trans (Entails.of_eq (show X86WP.Heap.pointsToWords32 A vs
          = X86WP.Heap.pointsToWords32 A (vs ++ padOdd vs.length (0#32)) from by
            rw [hp0, List.append_nil])) ?_
      exact oh_chunk_of_cells A hs vs 0#32 hv.1
    · have hpad : round8 (4 * hs.length) - 4 * hs.length = 4 := by rw [oh_round8_pad, hp]
      rw [hpad]
      refine entails_trans (sepConj_mono_right (oh_region_four _)) ?_
      refine oh_ex_r fun p => ?_
      have hp1 : padOdd vs.length p = [p] := by
        unfold padOdd; simp [show ¬(vs.length % 2 = 0) from by omega]
      refine entails_trans (Entails.of_eq (show
          X86WP.Heap.pointsToWords32 A vs ∗ ((A + BitVec.ofNat 64 (4 * hs.length)) ↦₃₂ p)
            = X86WP.Heap.pointsToWords32 A (vs ++ padOdd vs.length p) from ?_))
        (oh_chunk_of_cells A hs vs p hv.1)
      rw [hp1, X86WP.Heap.WordList.words32_append, hvs, X86WP.Heap.pointsToWords32_cons,
        X86WP.Heap.pointsToWords32_nil, sepConj_emp]
  refine entails_trans hcells ?_
  refine sepExists_elim fun rw => ?_
  refine pure_elim fun hr => ?_
  refine entails_trans ?_ (sepExists_intro (P := fun rw : List (BitVec 64) =>
    ⌜U32sAt hs rw ∧ 8 * rw.length = round8 (4 * hs.length) ∧ RdOK A (8 * rw.length)⌝ ∗ (A ↦₆₄* rw)) rw)
  exact Entails.pure_right ⟨hr.1, hr.2, by rw [hr.2]; exact hrd⟩ (entails_refl _)

/-- **The segments as owned chunks**: entry `i` at OUT word `4 + 4 (j + i)`, the chunks readable, and a
remainder `K` which with them is the bytes `[r, r')`. -/
theorem oh_rhsSegs_chunks (ws : List (BitVec 64)) : ∀ (gs : List (CValH × TargetMajor × List Handle))
    (j : Nat) (r r' : BitVec 64), G4.P7.rhsSegs ws gs j r r' ⊢
      ∃∗ Rr : RO, ∃∗ K : SepProp,
        ⌜r.toNat ≤ r'.toNat ∧ ROAcc Rr ∧
          (∀ i (hi : i < gs.length), ∃ rw, InRO Rr (ws.getD (4 + 4 * (j + i)) 0#64) rw ∧
            U32sAt (gs[i]).2.2 rw) ∧
          (ownCells Rr ∗ K ⊢ memRegion r (r'.toNat - r.toNat))⌝ ∗ (ownCells Rr ∗ K)
  | [], j, r, r' => by
    show ⌜r.toNat ≤ r'.toNat⌝ ∗ memRegion r (r'.toNat - r.toNat) ⊢ _
    refine pure_elim fun hle => ?_
    refine oh_intro2 ([] : RO) (memRegion r (r'.toNat - r.toNat)) ?_
    refine Entails.pure_right ⟨hle, trivial, fun i hi => absurd hi (by simp), ?_⟩ ?_
    · show (emp : SepProp) ∗ memRegion r (r'.toNat - r.toNat) ⊢ memRegion r (r'.toNat - r.toNat)
      rw [emp_sepConj]
      exact entails_refl _
    · show memRegion r (r'.toNat - r.toNat) ⊢ (emp : SepProp) ∗ memRegion r (r'.toNat - r.toNat)
      rw [emp_sepConj]
      exact entails_refl _
  | g :: gs, j, r, r' => by
    show (∃∗ q : BitVec 64, ⌜r.toNat ≤ q.toNat⌝ ∗
        RoomWith r q (ws.getD (4 + 4 * j) 0#64) (round8 (4 * g.2.2.length))
          (G4.P7.HsSeg (ws.getD (4 + 4 * j) 0#64) g.2.2) ∗ G4.P7.rhsSegs ws gs (j + 1) q r') ⊢ _
    refine sepExists_elim fun q => ?_
    refine pure_elim fun hrq => ?_
    rw [RoomWith]
    refine oh_pure_l fun hbd => ?_
    refine entails_trans (Entails.of_eq (show
        (memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
          G4.P7.HsSeg (ws.getD (4 + 4 * j) 0#64) g.2.2 ∗
          memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
            (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length))))
            ∗ G4.P7.rhsSegs ws gs (j + 1) q r'
        = G4.P7.HsSeg (ws.getD (4 + 4 * j) 0#64) g.2.2 ∗
          (memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
            memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
              (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length))) ∗
            G4.P7.rhsSegs ws gs (j + 1) q r') from by ac_rfl)) ?_
    refine entails_trans (sepConj_mono_left (oh_hsSeg_chunk (ws.getD (4 + 4 * j) 0#64) g.2.2)) ?_
    refine oh_ex_l fun rw => ?_
    refine oh_pure_l fun hrw => ?_
    refine entails_trans (Entails.of_eq (show
        ((ws.getD (4 + 4 * j) 0#64) ↦₆₄* rw) ∗
          (memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
            memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
              (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length))) ∗
            G4.P7.rhsSegs ws gs (j + 1) q r')
        = G4.P7.rhsSegs ws gs (j + 1) q r' ∗
          (((ws.getD (4 + 4 * j) 0#64) ↦₆₄* rw) ∗
            memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
            memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
              (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length))))
        from by ac_rfl)) ?_
    refine entails_trans (sepConj_mono_left (oh_rhsSegs_chunks ws gs (j + 1) q r')) ?_
    refine oh_ex_l fun Rr => ?_
    refine oh_ex_l fun K => ?_
    refine oh_pure_l fun hIH => ?_
    refine oh_intro2 ((ws.getD (4 + 4 * j) 0#64, rw) :: Rr)
      (K ∗ memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
        memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
          (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length)))) ?_
    have hrwlen : 8 * rw.length = round8 (4 * g.2.2.length) := hrw.2.1
    have hA : (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length))).toNat
        = (ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length) :=
      oh_toNat_add _ _ (by have := q.isLt; omega)
    refine Entails.pure_right ⟨by omega, ⟨hrw.2.2, hIH.2.1⟩, ?_, ?_⟩ ?_
    · intro i hi
      match i, hi with
      | 0, _ =>
        exact ⟨rw, oh_inRO_whole List.mem_cons_self, hrw.1⟩
      | i + 1, hi =>
        obtain ⟨rw', hIn, hAt⟩ := hIH.2.2.1 i (by simp only [List.length_cons] at hi; omega)
        refine ⟨rw', oh_inRO_mono (fun c hc => List.mem_cons_of_mem _ hc) ?_, hAt⟩
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact hIn
    · rw [oh_ownCells_cons]
      refine entails_trans (Entails.of_eq (show
          (((ws.getD (4 + 4 * j) 0#64) ↦₆₄* rw) ∗ ownCells Rr) ∗
            (K ∗ memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
              memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
                (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length))))
          = memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
            (((ws.getD (4 + 4 * j) 0#64) ↦₆₄* rw) ∗
              (memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
                (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length))) ∗
                (ownCells Rr ∗ K))) from by ac_rfl)) ?_
      exact oh_join4 r (ws.getD (4 + 4 * j) 0#64) q r' (round8 (4 * g.2.2.length)) hbd.1 hbd.2 hIH.1 hA
        (entails_trans (words64_region _ rw (by omega))
          (Entails.of_eq (show memRegion (ws.getD (4 + 4 * j) 0#64) (8 * rw.length)
            = memRegion (ws.getD (4 + 4 * j) 0#64) (round8 (4 * g.2.2.length))
            from by rw [hrwlen]))) hIH.2.2.2
    · rw [oh_ownCells_cons]
      exact Entails.of_eq (show
        ((ownCells Rr ∗ K) ∗ (((ws.getD (4 + 4 * j) 0#64) ↦₆₄* rw) ∗
          memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
          memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
            (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length)))))
        = (((ws.getD (4 + 4 * j) 0#64) ↦₆₄* rw) ∗ ownCells Rr) ∗
          (K ∗ memRegion r ((ws.getD (4 + 4 * j) 0#64).toNat - r.toNat) ∗
            memRegion (ws.getD (4 + 4 * j) 0#64 + BitVec.ofNat 64 (round8 (4 * g.2.2.length)))
              (q.toNat - ((ws.getD (4 + 4 * j) 0#64).toNat + round8 (4 * g.2.2.length))))
        from by ac_rfl)

theorem oh_outRhs_of_segsR (yR : G4.P7.RkA) (out : List (CValH × TargetMajor × List Handle))
    (s : MachineData) (rO rt' : BitVec 64) :
    ⌜s.regs.rax.toBitVec = rO⌝ ∗ (∃∗ ws : List (BitVec 64),
        ⌜G4.P7.OutOK yR.q.gw yR.cvw yR.q.rd.recCls out ws ∧
          (∀ j (hj : j < out.length), (out[j]).2.2.length = (out[j]).2.1.ctors.length) ∧
          rO.toNat + (8 + 32 * out.length) ≤ rt'.toNat ∧ RdOK rO (8 + 32 * out.length)⌝ ∗
        ((rO ↦₆₄* ws) ∗ G4.P7.rhsSegs ws out 0 (rO + BitVec.ofNat 64 (8 + 32 * out.length)) rt')) ⊢
      ∃∗ ws : List (BitVec 64), ∃∗ Rr : RO, ∃∗ K : SepProp,
        ⌜s.regs.rax.toBitVec = rO ∧ rO.toNat ≤ rt'.toNat ∧
          G4.P7.OutOK yR.q.gw yR.cvw yR.q.rd.recCls out ws ∧ ROAcc ((rO, ws) :: Rr) ∧
          (∀ j (hj : j < out.length), (out[j]).2.2.length = (out[j]).2.1.ctors.length ∧
            ∃ rw, InRO Rr (ws.getD (4 + 4 * j) 0#64) rw ∧ U32sAt (out[j]).2.2 rw) ∧
          ((rO ↦₆₄* ws) ∗ ownCells Rr ∗ K ⊢ memRegion rO (rt'.toNat - rO.toNat))⌝ ∗
        ((rO ↦₆₄* ws) ∗ ownCells Rr ∗ K) := by
  refine pure_elim fun hrax => ?_
  refine sepExists_elim fun ws => ?_
  refine pure_elim fun hp => ?_
  obtain ⟨hOK, hlen, hle, hrd⟩ := hp
  have hbig := rt'.isLt
  have hwl : ws.length = 1 + 4 * out.length := hOK.1
  have hbase : (rO + BitVec.ofNat 64 (8 + 32 * out.length)).toNat = rO.toNat + (8 + 32 * out.length) :=
    oh_toNat_add _ _ (by omega)
  refine entails_trans (sepConj_mono_right (oh_rhsSegs_chunks ws out 0
    (rO + BitVec.ofNat 64 (8 + 32 * out.length)) rt')) ?_
  refine oh_ex_r fun Rr => ?_
  refine oh_ex_r fun K => ?_
  refine oh_pure_r fun hC => ?_
  refine oh_intro3 ws Rr K ?_
  refine Entails.pure_right ⟨hrax, by omega, hOK, ⟨?_, hC.2.1⟩, ?_, ?_⟩ (entails_refl _)
  · show RdOK rO (8 * ws.length)
    rw [hwl, show 8 * (1 + 4 * out.length) = 8 + 32 * out.length from by omega]
    exact hrd
  · refine fun j hj => ⟨hlen j hj, ?_⟩
    have h := hC.2.2.1 j hj
    rwa [Nat.zero_add] at h
  · refine entails_trans (sepConj_mono
      (entails_trans (words64_region _ ws (by omega))
        (Entails.of_eq (show memRegion rO (8 * ws.length)
          = memRegion rO ((rO + BitVec.ofNat 64 (8 + 32 * out.length)).toNat - rO.toNat)
          from by rw [hbase, hwl]; congr 1; omega)))
      hC.2.2.2) ?_
    exact oh_join rO _ rt' (by omega) (by omega)

theorem oh_outRhs (ndr : Nat) : OutRhs ndr := fun yR out s rO rt' =>
  oh_outRhs_of_segsR yR out s rO rt'

end Rhs

end ConLecheX86.F2.Prove.F11.DgenREdOR
