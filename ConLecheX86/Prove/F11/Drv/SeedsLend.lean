import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.TierLend
import X86WP.Heap.LendContract

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11

/-! ## Lending under an existential, a pure part and a contradiction -/

/-- A pure part in front of the owned assertion is a hypothesis of the lending. -/
theorem lends_pure_front {φ : Prop} {B L : SepProp} (h : φ → Lends B L) : Lends (⌜φ⌝ ∗ B) L := by
  rw [pure_sepConj]
  intro hh hb
  exact h hb.1 hh hb.2

/-- An existential in front of the owned assertion is a variable of the lending. -/
theorem lends_ex_front {α : Sort _} {O : α → SepProp} {L : SepProp} (h : ∀ v, Lends (O v) L) :
    Lends (SepProp.sepExists O) L := by
  intro hh hO
  obtain ⟨v, hv⟩ := hO
  exact h v hh hv

/-- A pure fact the owned assertion implies is a hypothesis of the lending. -/
theorem lends_of_pure {O L : SepProp} {φ : Prop} (hp : ∀ h, O.holds h → φ) (h : φ → Lends O L) :
    Lends O L := fun hh hO => h (hp hh hO) hh hO

/-! ## One reshaping of six parts -/

/-- The permutation the MS lending needs: the first TMAJ's words with its lists, the rest of the out array with the
rest of the segments, the owned copy and the family bytes kept. -/
theorem perm6 (A B C D E F : SepProp) :
    ((A ∗ B) ∗ (C ∗ (D ∗ (E ∗ F)))) = (((A ∗ D) ∗ (B ∗ F)) ∗ (C ∗ E)) := by
  simp only [sepConj_assoc]
  rw [sepConj_left_comm C D (E ∗ F), sepConj_left_comm B D (C ∗ (E ∗ F)), sepConj_comm E F,
    sepConj_left_comm C F E]

/-- **One step of the MS lending**: `A ∗ D` lends the TMAJ's view, `B ∗ F` the rest of the MS; `C` and `E` are
kept. -/
theorem lends_shape6 {A B C D E F Lt Lm : SepProp} (h1 : Lends (A ∗ D) Lt) (h2 : Lends (B ∗ F) Lm) :
    Lends ((A ∗ B) ∗ (C ∗ (D ∗ (E ∗ F)))) (Lt ∗ Lm) := by
  rw [perm6 A B C D E F]
  refine Lends.mono (Lends.sepConj (Lends.sepConj h1 h2) (Lends.keep (C ∗ E))) ?_
  rw [sepConj_emp]
  exact entails_refl _

theorem addr64_succ (a : BitVec 64) (k : Nat) :
    a + 64#64 + BitVec.ofNat 64 (64 * k) = a + BitVec.ofNat 64 (64 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 64 + BitVec.ofNat 64 (64 * k) = BitVec.ofNat 64 (64 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

variable [XHost]

/-! ## Two facts read off the caller's assertion -/

theorem ctsOut_le {Loc rt rt' c cs} {h : Heap} (hh : (Nest.CtsOut Loc rt rt' c cs).holds h) :
    c.toNat ≤ rt'.toNat := by
  obtain ⟨cw, hcw⟩ := hh
  obtain ⟨ha, hb, hd, he, hpure, hrest⟩ := hcw
  obtain ⟨hemp, hcs, hloc, hrtc, hle⟩ := hpure
  omega

/-- **The segments of `majSegs` end above where they begin.** -/
theorem majSegs_le (y : G4.P4.MjA) : ∀ (ms : List TargetMajor) (tms : List (List (BitVec 64)))
    (r r' : BitVec 64) (h : Heap), (G4.P4.majSegs y ms tms r r').holds h → r.toNat ≤ r'.toNat
  | [], [], r, r', h, hh => by
    obtain ⟨hemp, he⟩ := hh
    subst he
    exact Nat.le_refl _
  | [], _ :: _, r, r', h, hh => by
    exact hh.2.elim
  | _ :: _, [], r, r', h, hh => by
    exact hh.2.elim
  | M :: ms, tm :: tms, r, r', h, hh => by
    obtain ⟨q, q2, hh⟩ := hh
    obtain ⟨ha, hb, hd, he, hpure, hrest⟩ := hh
    obtain ⟨hemp, htm, hpf, hnf, hvp, hvn, hrq, hqq⟩ := hpure
    obtain ⟨ha1, hb1, hd1, he1, hw1, hrest⟩ := hrest
    obtain ⟨ha2, hb2, hd2, he2, hw2, hrest⟩ := hrest
    obtain ⟨ha3, hb3, hd3, he3, hw3, hseg⟩ := hrest
    have ih := majSegs_le y ms tms q2 r' _ hseg
    omega

/-! ## One `ds` list lends the read-only handle list -/

/-- **A `ds` list lends `HsRO`**: the owned u32 cells at `a` lend the read-only view of the first `n` handles; the
rest of the list is kept. -/
theorem lends_hsRO (a : BitVec 64) (avs : List (BitVec 32)) (n : Nat)
    (hrd : RdOK a (4 * (avs.take n).length)) :
    Lends (IbList a avs) (HsRO a ((avs.map BitVec.toNat).take n)) := by
  have hsp : IbList a avs = (X86WP.Heap.pointsToWords32 a (avs.take n) ∗
      X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * (avs.take n).length))
        (avs.drop n)) := by
    rw [show IbList a avs = X86WP.Heap.pointsToWords32 a (avs.take n ++ avs.drop n) by
      rw [List.take_append_drop]]
    rw [X86WP.Heap.WordList.words32_append]
  rw [hsp]
  refine Lends.mono (Lends.sepConj (lends_words32 a (avs.take n)) (Lends.keep _)) ?_
  rw [sepConj_emp]
  refine entails_trans ?_ (sepExists_intro (avs.take n))
  exact pure_intro ⟨by rw [List.map_take], hrd⟩

/-! ## The out array's access from one bound -/

/-! ## The MS lends `msSeedRO` -/

/-- **`cbcOut`'s MS parts lend `ib_class_seeds`' read-only MS view.** The TMAJ copies at `O` lend the 8 words of
each TMAJ; the room's segments lend an outside class's `ds` list. -/
theorem lends_msSeed (y : G4.P4.MjA) :
    ∀ (O : BitVec 64) (ms : List TargetMajor) (tms : List (List (BitVec 64))) (r r' : BitVec 64),
    (∀ i, i < ms.length → RdOK (O + BitVec.ofNat 64 (64 * i)) 64) →
    (∀ (a : BitVec 64) (n : Nat), r.toNat ≤ a.toNat → a.toNat + n ≤ r'.toNat → RdOK a n) →
    Lends (X86WP.Heap.pointsToWords64 O tms.flatten ∗ G4.P4.majSegs y ms tms r r')
      (G4.P3.ClassSeeds.msSeedRO O ms)
  | O, [], tms, r, r', _, _ => by
    exact Lends.keep _
  | O, M :: ms, [], r, r', _, _ => by
    intro hh hO
    obtain ⟨ha, hb, hd, he, hw, hf⟩ := hO
    exact hf.2.elim
  | O, M :: ms, tm :: tms, r, r', h1, h2 => by
    show Lends (X86WP.Heap.pointsToWords64 O (tm :: tms).flatten ∗
        G4.P4.majSegs y (M :: ms) (tm :: tms) r r')
      (G4.P3.ClassSeeds.TmajSeedRO O M ∗ G4.P3.ClassSeeds.msSeedRO (O + 64#64) ms)
    rw [G4.P4.majSegs, List.flatten_cons]
    rw [sepConj_sepExists]
    refine lends_ex_front fun q => ?_
    rw [sepConj_sepExists]
    refine lends_ex_front fun q2 => ?_
    rw [sepConj_left_comm]
    refine lends_pure_front fun hp => ?_
    obtain ⟨htm, hpf, hnf, hvp, hvn, hrq, hqq⟩ := hp
    refine lends_of_pure (φ := q2.toNat ≤ r'.toNat) ?_ fun hq2r => ?_
    · intro hh hO
      obtain ⟨a1, b1, d1, e1, w1, hO⟩ := hO
      obtain ⟨a2, b2, d2, e2, w2, hO⟩ := hO
      obtain ⟨a3, b3, d3, e3, w3, hO⟩ := hO
      obtain ⟨a4, b4, d4, e4, w4, hO⟩ := hO
      exact majSegs_le y ms tms q2 r' _ hO
    have hO0 : RdOK O 64 := by
      have h := h1 0 (by simp)
      rwa [show O + BitVec.ofNat 64 (64 * 0) = O by simp] at h
    have h1' : ∀ i, i < ms.length → RdOK (O + 64#64 + BitVec.ofNat 64 (64 * i)) 64 := by
      intro i hi
      rw [addr64_succ]
      exact h1 (i + 1) (by simp only [List.length_cons]; omega)
    have h2' : ∀ (a : BitVec 64) (n : Nat), q2.toNat ≤ a.toNat → a.toNat + n ≤ r'.toNat → RdOK a n :=
      fun a n ha hn => h2 a n (by omega) hn
    have hr64 : (r + 64#64).toNat = r.toNat + 64 := by
      have hlt : r.toNat + 64 < 2 ^ 64 := by have := q.isLt; omega
      rw [BitVec.toNat_add, show ((64#64 : BitVec 64)).toNat = 64 from rfl, Nat.mod_eq_of_lt hlt]
    rw [ConLecheX86.WordArrays.pointsToWords64_append, htm.len,
      show 8 * ConLecheX86.Prove.F11.tmWords = 64 from rfl]
    cases hmem : M.member with
    | none =>
      first
        | simp only [G4T.IbTargetMajorOf.MajRest, G4.P3.ClassSeeds.TmajSeedRO, hmem]
        | simp only [G4T.IbTargetMajorOf.MajRest.eq_def, G4.P3.ClassSeeds.TmajSeedRO.eq_def, hmem]
      refine lends_shape6 ?_ (lends_msSeed y (O + 64#64) ms tms q2 r' h1' h2')
      rw [sepConj_sepExists]
      refine lends_ex_front fun avs => ?_
      rw [sepConj_sepExists]
      refine lends_ex_front fun c => ?_
      rw [sepConj_left_comm]
      refine lends_pure_front fun hQ => ?_
      obtain ⟨hds, htmds, hct, hac⟩ := hQ
      refine lends_of_pure (φ := c.toNat ≤ q.toNat) ?_ fun hcq => ?_
      · intro hh hO
        obtain ⟨a1, b1, d1, e1, w1, hO⟩ := hO
        obtain ⟨a2, b2, d2, e2, w2, hO⟩ := hO
        exact ctsOut_le hO
      have hlen : (avs.take M.nPc).length ≤ avs.length := by simp only [List.length_take]; omega
      have hrd : RdOK (r + 64#64) (4 * (avs.take M.nPc).length) := by
        refine h2 _ _ (by omega) ?_
        omega
      refine Lends.mono (Lends.sepConj (Lends.pointsToWords64 O tm)
        (Lends.sepConj (lends_hsRO (r + 64#64) avs M.nPc hrd) (Lends.keep _))) ?_
      rw [sepConj_emp]
      refine entails_trans ?_ (sepExists_intro tm)
      rw [htmds, hds]
      exact pure_intro ⟨htm, hO0⟩
    | some t =>
      first
        | simp only [G4T.IbTargetMajorOf.MajRest, G4.P3.ClassSeeds.TmajSeedRO, hmem]
        | simp only [G4T.IbTargetMajorOf.MajRest.eq_def, G4.P3.ClassSeeds.TmajSeedRO.eq_def, hmem]
      refine lends_shape6 ?_ (lends_msSeed y (O + 64#64) ms tms q2 r' h1' h2')
      refine Lends.mono (Lends.sepConj (Lends.pointsToWords64 O tm) (Lends.keep _)) ?_
      rw [sepConj_emp]
      refine entails_trans ?_ (sepExists_intro tm)
      rw [sepConj_emp]
      exact pure_intro ⟨htm, hO0⟩

end ConLecheX86.Prove.F11.Drv.Pass
