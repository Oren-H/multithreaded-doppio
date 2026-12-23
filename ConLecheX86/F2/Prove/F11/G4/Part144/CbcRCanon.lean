import ConLecheX86.F2.Prove.F11.G4.Part144.CbcCuts
import ConLecheX86.Prove.F11.G4.Part144.CbcSlotAux
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Cbc

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4

namespace CanonAux

/-- Two entailments make an equality of assertions. -/
theorem eq_of_entails {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q := by
  ext h
  exact ⟨h1 h, h2 h⟩

/-! ## A u32 list at one index, and grown by one handle -/

/-- One u32 cell on: `a + 4 + 4 i = a + 4 (i + 1)`. -/
theorem addr4_succ (a : BitVec 64) (i : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * i) = a + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * (i + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

/-- **A u32 list taken apart at index `i`**: the handles before it, the cell at `a + 4 i`, those after. -/
theorem words32_split (a : BitVec 64) (vs : List (BitVec 32)) (i : Nat) (hi : i < vs.length) :
    X86WP.Heap.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a (vs.take i) ∗
      (((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ vs[i]) ∗
        X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * i) + 4#64) (vs.drop (i + 1))) := by
  induction i generalizing a vs with
  | zero =>
    match vs, hi with
    | v :: vs, _ =>
      simp [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil]
  | succ i ih =>
    match vs, hi with
    | v :: vs, hi =>
      simp only [List.length_cons] at hi
      have := ih (a + 4#64) vs (by omega)
      simp only [X86WP.Heap.pointsToWords32_cons, List.take_succ_cons, List.drop_succ_cons,
        List.getElem_cons_succ]
      rw [this, addr4_succ, sepConj_assoc]

/-- **A u32 list grown by one handle at its end.** -/
theorem words32_snoc : ∀ (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32),
    X86WP.Heap.pointsToWords32 a (vs ++ [v]) =
      X86WP.Heap.pointsToWords32 a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  intro a vs
  induction vs generalizing a with
  | nil =>
    intro v
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, X86WP.Heap.pointsToWords32_nil,
      emp_sepConj]
    rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    omega
  | cons v vs ih =>
    intro w
    have haddr : a + 4#64 + BitVec.ofNat 64 (4 * vs.length) = a + BitVec.ofNat 64 (4 * (vs.length + 1)) :=
      addr4_succ a vs.length
    simp only [List.cons_append, X86WP.Heap.pointsToWords32_cons, List.length_cons]
    rw [ih (a + 4#64) w, haddr, sepConj_assoc]

/-- An offset split in two. -/
theorem addr_add (A : BitVec 64) (i j : Nat) :
    A + BitVec.ofNat 64 (i + j) = A + BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := A.isLt
  omega

/-! ## The owned SLOT array around one slot -/

/-- One SLOT record on: `A + 24 + 24 j = A + 24 (j + 1)`. -/
theorem addr24_succ (A : BitVec 64) (j : Nat) :
    A + 24#64 + BitVec.ofNat 64 (24 * j) = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * j) = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

/-- **The owned SLOT array taken apart at slot `j`**: the slots before it, the slot's own cells at
`A + 24 j`, and the slots after it. -/
theorem slotArr_split_own (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (j : Nat)
    (hj : j < sls.length) (hP : Ps.length = sls.length) :
    Dread.slotArr A sls Ps =
      Dread.slotArr A (sls.take j) (Ps.take j) ∗
        (Dread.slotCells (A + BitVec.ofNat 64 (24 * j)) sls[j] (Ps.getD j 0#64) ∗
          Dread.slotArr (A + BitVec.ofNat 64 (24 * j) + 24#64) (sls.drop (j + 1)) (Ps.drop (j + 1))) := by
  induction j generalizing A sls Ps with
  | zero =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, _ =>
      simp [Dread.slotArr]
  | succ j ih =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP hj
      have := ih (A + 24#64) sls Ps (by omega) hP
      simp only [Dread.slotArr, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        List.getD_cons_succ]
      rw [this, addr24_succ, sepConj_assoc]

/-! ## The payload chunks taken apart at one slot -/

/-- **The payload chunks of a PREFIX of the slots**: `Dread.chunks`, with the bound `u ≤ w` at the empty end.
Every chunk carries `u ≤ P` and `P + payload ≤ m` in its own pure part, so the bound is needed only where the
slot list runs out; `chunks_split` cannot be put back together without it. -/
def chunksLe : List ClassSlot → List (BitVec 64) → BitVec 64 → BitVec 64 → SepProp
  | [], _, u, w => ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat)
  | _ :: _, [], u, w => ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat)
  | sl :: sls, P :: Ps, u, w => ∃∗ m : BitVec 64, Dread.chunk sl u m P ∗ chunksLe sls Ps m w

theorem chunksLe_nil (Ps : List (BitVec 64)) (u w : BitVec 64) :
    chunksLe [] Ps u w = ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat) := rfl

theorem chunksLe_cons (sl : ClassSlot) (sls : List ClassSlot) (P : BitVec 64) (Ps : List (BitVec 64))
    (u w : BitVec 64) :
    chunksLe (sl :: sls) (P :: Ps) u w =
      ∃∗ m : BitVec 64, Dread.chunk sl u m P ∗ chunksLe sls Ps m w := rfl

/-- Two free regions that meet join into one. -/
theorem region_join {u m P : BitVec 64} (h1 : u.toNat ≤ m.toNat) (h2 : m.toNat ≤ P.toNat) :
    memRegion u (m.toNat - u.toNat) ∗ memRegion m (P.toNat - m.toNat) = memRegion u (P.toNat - u.toNat) := by
  have hm := m.isLt
  have hP := P.isLt
  have he : u + BitVec.ofNat 64 (m.toNat - u.toNat) = m := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hs := memRegion_split u (m.toNat - u.toNat) (P.toNat - m.toNat) (by omega)
  rw [he, show m.toNat - u.toNat + (P.toNat - m.toNat) = P.toNat - u.toNat by omega] at hs
  exact hs.symm

/-- **The payload chunks taken apart at slot `j`**: the chunks of the slots before it up to a boundary `m1`
(with their bounds, `chunksLe`), the slot's own chunk from `m1` to `m2`, the chunks of the slots after it. -/
theorem chunks_split (j : Nat) (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64)
    (hj : j < sls.length) (hP : Ps.length = sls.length) :
    Dread.chunks sls Ps u w =
      ∃∗ m1 : BitVec 64, ∃∗ m2 : BitVec 64,
        (chunksLe (sls.take j) (Ps.take j) u m1 ∗
          (Dread.chunk sls[j] m1 m2 (Ps.getD j 0#64) ∗
            Dread.chunks (sls.drop (j + 1)) (Ps.drop (j + 1)) m2 w)) := by
  induction j generalizing sls Ps u w with
  | zero =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero,
        List.getD_cons_zero]
      refine eq_of_entails ?_ ?_
      · show Dread.chunks (sl :: sls) (P :: Ps) u w ⊢ _
        refine sepExists_elim fun m => ?_
        refine entails_trans ?_ (sepExists_intro u)
        refine entails_trans ?_ (sepExists_intro m)
        rw [chunksLe_nil, Nat.sub_self, memRegion_zero, sepConj_emp,
          pure_sepConj_of_true (Nat.le_refl u.toNat)]
        exact entails_refl _
      · refine sepExists_elim fun m1 => sepExists_elim fun m2 => ?_
        rw [chunksLe_nil, sepConj_assoc]
        refine pure_elim fun h1 => ?_
        show _ ⊢ Dread.chunks (sl :: sls) (P :: Ps) u w
        refine entails_trans ?_ (sepExists_intro m2)
        unfold Dread.chunk
        rw [show ∀ A B C D : SepProp, A ∗ ((B ∗ C) ∗ D) = B ∗ (A ∗ (C ∗ D)) from
          fun _ _ _ _ => by ac_rfl]
        refine pure_elim fun h2 => ?_
        refine entails_trans ?_ (sepConj_mono_left (pure_intro
          (show u.toNat ≤ P.toNat ∧ P.toNat + Dread.payloadBytes sl ≤ m2.toNat ∧
            G4T.MinorSlot.SlotFits sl from ⟨Nat.le_trans h1 h2.1, h2.2⟩)))
        rw [show ∀ A B C D E : SepProp, A ∗ ((B ∗ C ∗ D) ∗ E) = (A ∗ B) ∗ ((C ∗ D) ∗ E) from
          fun _ _ _ _ _ => by ac_rfl, region_join h1 h2.1]
        exact Entails.of_eq (by ac_rfl)
  | succ j ih =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP
      simp only [List.length_cons] at hj
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        List.getD_cons_succ]
      have e : ∀ m : BitVec 64, Dread.chunks sls Ps m w =
          ∃∗ m1 : BitVec 64, ∃∗ m2 : BitVec 64,
            (chunksLe (sls.take j) (Ps.take j) m m1 ∗
              (Dread.chunk sls[j] m1 m2 (Ps.getD j 0#64) ∗
                Dread.chunks (sls.drop (j + 1)) (Ps.drop (j + 1)) m2 w)) :=
        fun m => ih sls Ps m w (by omega) hP
      refine eq_of_entails ?_ ?_
      · show Dread.chunks (sl :: sls) (P :: Ps) u w ⊢ _
        refine sepExists_elim fun m => ?_
        rw [e m, sepExists_sepConj_right]
        refine sepExists_elim fun m1 => ?_
        rw [sepExists_sepConj_right]
        refine sepExists_elim fun m2 => ?_
        refine entails_trans ?_ (sepExists_intro m1)
        refine entails_trans ?_ (sepExists_intro m2)
        rw [chunksLe_cons]
        refine entails_trans ?_ (sepConj_mono_left (sepExists_intro m))
        exact Entails.of_eq (by ac_rfl)
      · refine sepExists_elim fun m1 => sepExists_elim fun m2 => ?_
        rw [chunksLe_cons, sepExists_sepConj_left]
        refine sepExists_elim fun m => ?_
        show _ ⊢ Dread.chunks (sl :: sls) (P :: Ps) u w
        refine entails_trans ?_ (sepExists_intro m)
        rw [e m]
        refine entails_trans ?_ (sepConj_mono_right (sepExists_intro m1))
        refine entails_trans ?_ (sepConj_mono_right (sepExists_intro m2))
        exact Entails.of_eq (by ac_rfl)

/-- The five cells of a motive slot's SLOT record, by field: `CSL_KIND` 0, `CSL_M` 4 (the count of ds),
`CSL_A` 8 (the ind name), `CSL_B` 12 (the levels), `CSL_P` 16 (the ds list's address). -/
theorem slotCells_motive (o : BitVec 64) (k : ClassKey) (P : BitVec 64) :
    Dread.slotCells o (.motive k) P =
      ((o ↦₃₂ 0#32) ∗ ((o + 4#64) ↦₃₂ BitVec.ofNat 32 k.ds.length) ∗
        ((o + 8#64) ↦₃₂ BitVec.ofNat 32 k.ind) ∗ ((o + 12#64) ↦₃₂ BitVec.ofNat 32 k.lvls) ∗
        ((o + 16#64) ↦₆₄ P)) := rfl

/-- **A motive at the cursor is one more class than the prefix before it.** -/
theorem classes_take_lt (sls : List ClassSlot) (j : Nat) (hj : j < sls.length) (k : ClassKey)
    (hk : sls[j] = ClassSlot.motive k) :
    (ClassRead.classes (sls.take j)).length + 1 ≤ (ClassRead.classes sls).length := by
  have hsplit : sls.take j ++ sls.drop j = sls := List.take_append_drop j sls
  have h : ClassRead.classes sls
      = ClassRead.classes (sls.take j) ++ ClassRead.classes (sls.drop j) := by
    unfold ClassRead.classes; rw [← List.filterMap_append, hsplit]
  have hd : sls.drop j = sls[j] :: sls.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [h, hd, hk, List.length_append,
    show ClassRead.classes (ClassSlot.motive k :: sls.drop (j + 1))
      = k :: ClassRead.classes (sls.drop (j + 1)) from rfl, List.length_cons]
  omega

/-- **The payload chunks before the cursor end where the cursor's chunk begins**: the leaf of `chunksLe`
carries that bound, so the whole prefix does. -/
theorem chunksLe_le : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64) (h : Heap),
    (chunksLe sls Ps u w).holds h → u.toNat ≤ w.toNat := by
  intro sls
  induction sls with
  | nil =>
    intro Ps u w h hh
    match Ps with
    | [] => exact SlotAux.pure_of_holds hh
    | _ :: _ => exact SlotAux.pure_of_holds hh
  | cons sl sls ih =>
    intro Ps u w h hh
    match Ps with
    | [] => exact SlotAux.pure_of_holds hh
    | P :: Ps =>
      rw [chunksLe_cons] at hh
      obtain ⟨mm, hh⟩ := hh
      have h1 := SlotAux.pure_of_holds (SlotAux.holds_left hh).choose_spec
      obtain ⟨_, h2⟩ := SlotAux.holds_right hh
      exact Nat.le_trans (Nat.le_trans h1.1 (Nat.le_trans (Nat.le_add_right _ _) h1.2.1))
        (ih Ps mm w _ h2)

/-- One more handle at the end of a W_IB list, in the view's own form (`rw` keys on the head symbol,
so the `pointsToWords32` form does not match a goal that says `IbList`). -/
theorem ibList_snoc (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    IbList a (vs ++ [v]) = IbList a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) :=
  words32_snoc a vs v

theorem chunks_le : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64) (h : Heap),
    (Dread.chunks sls Ps u w).holds h → u.toNat ≤ w.toNat := by
  intro sls
  induction sls with
  | nil =>
    intro Ps u w h hh
    match Ps with
    | [] => exact SlotAux.pure_of_holds hh
    | _ :: _ => exact SlotAux.pure_of_holds hh
  | cons sl sls ih =>
    intro Ps u w h hh
    match Ps with
    | [] => exact SlotAux.pure_of_holds hh
    | P :: Ps =>
      rw [show Dread.chunks (sl :: sls) (P :: Ps) u w
          = ∃∗ m : BitVec 64, Dread.chunk sl u m P ∗ Dread.chunks sls Ps m w from rfl] at hh
      obtain ⟨mm, hh⟩ := hh
      have h1 := SlotAux.pure_of_holds (SlotAux.holds_left hh).choose_spec
      obtain ⟨_, h2⟩ := SlotAux.holds_right hh
      exact Nat.le_trans (Nat.le_trans h1.1 (Nat.le_trans (Nat.le_add_right _ _) h1.2.1))
        (ih Ps mm w _ h2)

theorem payload_rd [XHost] (rt rl u w P : BitVec 64) (n j : Nat) (hj : j < n)
    (hwr : WrOK rt (rl.toNat - rt.toNat)) (hrtu : rt.toNat ≤ u.toNat) (huP : u.toNat ≤ P.toNat)
    (hPw : P.toNat + 4 * n ≤ w.toNat) (hwrl : w.toNat ≤ rl.toNat) :
    RdOK (P + BitVec.ofNat 64 (4 * j)) 4 := by
  have hlt := rl.isLt
  have hPN : (P + BitVec.ofNat 64 (4 * j)).toNat = P.toNat + 4 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine RdOK.within_wr hwr ?_
  have hsub : (P + BitVec.ofNat 64 (4 * j) - rt).toNat
      = (P + BitVec.ofNat 64 (4 * j)).toNat - rt.toNat := by
    rw [BitVec.toNat_sub]
    omega
  rw [hsub, hPN]
  omega

theorem roPlain_HsRO [XHost] (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) := by
  unfold HsRO
  exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

/-- **A key's handles stay live when the store only grows** (`Store.Ext`): the row carries `KeyLive`
for the key it is working on and for the keys it has made, and no callee's post gives it back. -/
theorem keyLive_ext {k : ClassKey} {σ σ' : RState} (hx : σ.store.Ext σ'.store) (h : KeyLive k σ) :
    KeyLive k σ' := by
  refine ⟨?_, ?_, fun d hd => (h.2.2 d hd).ext hx⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h.1
    rw [ConLecheX86.Link.decodeN_ext hx hy]; rfl
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h.2.1
    rw [ConLecheX86.Link.decodeLs_ext hx hy]; rfl

/-- **A give-up's memory**: whatever the assertion holds, the exit asks only for `anyHeap ∗ R`. -/
theorem end_anyC [XHost] {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) :
    m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem wpS_fact [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : Prop} (hf : ∀ h, P.holds h → φ)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hp, hh⟩ := SlotAux.holds_of_sat hm
  exact h (hf hp hh) m hm

end CanonAux

/-! ## The region -/

open CanonAux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem r_canon_gen (T : TierI) [XHost] {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (nd : Nat)
    (hrep : (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : KGh T)
    (P : Cut T → MachineData → Prop)
    (hdown : ∀ s, P (.canon g) s → (cuts T L nd a R ra t).pre (.canon g) s)
    (hup_canon : ∀ g' s, (cuts T L nd a R ra t).pre (.canon g') s → P (.canon g') s)
    (hup_closed : ∀ g' s, (cuts T L nd a R ra t).pre (.closed g') s → P (.closed g') s)
    (post : MachineState → Prop)
    (hend_of : ∀ {t' st : MachineData} {pc : Int64}, ConLecheX86.Prove.Exit.GiveUpAt t' pc st →
      t'.regs.r14 = t.regs.r14 → t'.regs.r15 = t.regs.r15 → Kept t t' →
      st.dmem ⊨ anyHeap ∗ R → post ⟨st, pc⟩) :
    ({ cuts T L nd a R ra t with pre := P }).Region post (.canon g) := by
  xenter hk
  replace hpre := hdown _ hpre
  obtain ⟨⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrepK, hgeo, hka, hext,
      hφ, hext_pk, hrt, hroom⟩, hslt, hmot, houtlen, hkwlen, hkeysok, hrbp, h12, h13, hjle, hread, hmdone,
      hqA, hAend, hrtRD, hrtq1, hq1K, hKq, hds32, hkall, hkout, hkey, hdsl, hRDrt, hRDq1, hRDSA,
      hkshape⟩, hrbx, hdslen, hcanon⟩ := hpre
  have hmot' : g.rd.slots[g.s]'hslt = ClassSlot.motive g.key := by
    rw [← hmot]; exact (getElem!_pos g.rd.slots g.s hslt).symm
  have hK0 : g.K + BitVec.ofNat 64 (8 * g.kw.length) = s.regs.r12.toBitVec := by
    rw [h12, hkwlen, show 8 * (3 * g.out.length) = 24 * g.out.length from by omega]
  have hK1 : g.K + BitVec.ofNat 64 (8 * g.kw.length + 8) = s.regs.r12.toBitVec + 8#64 := by
    rw [addr_add, hK0]
  have hK2 : g.K + BitVec.ofNat 64 (8 * g.kw.length + 16) = s.regs.r12.toBitVec + 16#64 := by
    rw [addr_add, hK0]
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
  have hrl : g.rt.toNat ≤ a.rl.toNat := hroom.le2
  have hrtK : a.rt.toNat ≤ g.K.toNat := Nat.le_trans hrtq1 hq1K
  have hout1 : g.out.length + 1 ≤ nCls g.rd := by
    rw [houtlen]; exact classes_take_lt g.rd.slots g.s hslt g.key hmot'
  have hr12N : s.regs.r12.toBitVec.toNat = g.K.toNat + 24 * g.out.length := by
    rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.rl.isLt
    omega
  have hrd12 : RdOK s.regs.r12.toBitVec 24 := by
    refine RdOK.within_wr hwr ?_
    have hsub : (s.regs.r12.toBitVec - a.rt).toNat = s.regs.r12.toBitVec.toNat - a.rt.toNat := by
      rw [BitVec.toNat_sub]
      have := a.rl.isLt
      omega
    rw [hsub]
    omega
  unfold CMem KMade keyArr
  rw [SlotAux.key_record_close, hK0, hK1, hK2]
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
  have hrl : g.rt.toNat ≤ a.rl.toNat := hroom.le2
  have hrtK : a.rt.toNat ≤ g.K.toNat := Nat.le_trans hrtq1 hq1K
  have hout1 : g.out.length + 1 ≤ nCls g.rd := by
    rw [houtlen]; exact classes_take_lt g.rd.slots g.s hslt g.key hmot'
  have hr12N : s.regs.r12.toBitVec.toNat = g.K.toNat + 24 * g.out.length := by
    rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.rl.isLt
    omega
  have hrd12 : RdOK s.regs.r12.toBitVec 24 := by
    refine RdOK.within_wr hwr ?_
    have hsub : (s.regs.r12.toBitVec - a.rt).toNat = s.regs.r12.toBitVec.toNat - a.rt.toNat := by
      rw [BitVec.toNat_sub]
      have := a.rl.isLt
      omega
    rw [hsub]
    omega
  refine wpS_fact (φ := ∀ sl ∈ g.rd.slots, G4T.MinorSlot.SlotFits sl) (fun h hh => ?_)
    fun hfits => ?_
  · obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_left hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_left hh
    obtain ⟨_, hh⟩ := SlotAux.holds_left hh
    unfold ReadMadeAt at hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_right hh
    obtain ⟨_, hh⟩ := SlotAux.holds_left hh
    exact SlotAux.slotsReg_fits hh
  xrun hk
  case ht =>
    rename_i hge haf
    have hfit : G4T.MinorSlot.SlotFits (ClassSlot.motive g.key) := by
      rw [← hmot']; exact hfits _ (List.getElem_mem hslt)
    have h32 : g.key.ds.length < 2 ^ 32 := hfit.2.2.1
    have hnds : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.key.ds.length))).toNat
        = g.key.ds.length := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hjeq : g.j = g.key.ds.length := by
      have h1 : ¬ (s.regs.r13.toBitVec.toNat
          < (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.key.ds.length))).toNat) := by
        simpa only [BitVec.ult, decide_eq_false_iff_not] using hge
      rw [hnds, h13] at h1
      omega
    have hmap : g.key.ds.mapM (@targetCanonParamsF2 RState T.I a.a.params) g.σ2 = .ok (g.ds, g.σ) :=
      CbcM.MDone.last (hjeq ▸ hcanon)
    xcut (.closed { g with j := 0, σ3 := g.σ })
    · refine hup_closed _ _ ?_
      refine ⟨⟨?hbase, hslt, hmot, houtlen, hkwlen, hkeysok, hrbp, h12, ?hr13, ?hjle, hread,
        hmdone, hqA, hAend, hrtRD, hrtq1, hq1K, hKq, hds32, hkall, hkout, hkey, hdsl, hRDrt,
        hRDq1, hRDSA, hkshape⟩, hrbx, ?hdslen, hmap, CbcM.ADone.zero _ _ _⟩
      case hbase =>
        unfold Base
        exact ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrepK, hgeo, hka,
          hext, hφ, hext_pk, hrt, hroom⟩
      case hr13 => show (0#64 : BitVec 64).toNat = 0; rfl
      case hjle => exact Nat.zero_le _
      case hdslen => show g.ds.length = g.key.ds.length; omega
    ·
      show m ⊨ _
      unfold CMem KMade keyArr
      rw [SlotAux.key_record_close, hK0, hK1, hK2]
      exact hm
    · show (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG + (g.key.ds.length - 0) + 1
        < (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG + (g.key.ds.length - g.j)
          + g.key.ds.length + 2
      omega
  case h.hf =>
    rename_i hlt0
    have hfit : G4T.MinorSlot.SlotFits (ClassSlot.motive g.key) := by
      rw [← hmot']; exact hfits _ (List.getElem_mem hslt)
    have h32 : g.key.ds.length < 2 ^ 32 := hfit.2.2.1
    have hnds : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.key.ds.length))).toNat
        = g.key.ds.length := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hjlt : g.j < g.key.ds.length := by
      have h1 : s.regs.r13.toBitVec.toNat
          < (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.key.ds.length))).toNat := by
        simpa only [BitVec.ult, decide_eq_true_eq] using hlt0
      rw [hnds, h13] at h1
      exact h1
    unfold ReadMadeAt Dread.SlotsReg
    simp (config := { maxSteps := 2000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine SlotAux.wpS_exists_front fun Ps => ?_
    refine wpS_fact (φ := ((g.RD + 32#64).toNat ≤ g.SA.toNat ∧
          g.RC.toNat + 4 * g.rd.recCls.length ≤ g.q1.toNat ∧
          (Dread.motPosOf g.rd.slots).length < 2 ^ 32 ∧ ∀ c ∈ g.rd.recCls, c < 2 ^ 32) ∧
        (Ps.length = g.rd.slots.length ∧ g.M.toNat = g.SA.toNat + 24 * g.rd.slots.length ∧
          g.M.toNat + round8 (4 * g.rd.slots.length) ≤ g.RC.toNat ∧ g.rd.slots.length < 2 ^ 32))
      (fun h hh => ?_) fun ⟨hrdfacts, hslfacts⟩ => ?_
    · obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_left hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_left hh
      obtain ⟨_, hh⟩ := SlotAux.holds_left hh
      have hrd := SlotAux.pure_of_holds hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hsr⟩ := SlotAux.holds_left hh
      exact ⟨hrd, SlotAux.pure_of_holds hsr⟩
    rw [SlotAux.slotArr_split g.SA g.rd.slots Ps g.s hslt hslfacts.1,
      chunks_split g.s g.rd.slots Ps (g.M + BitVec.ofNat 64 (round8 (4 * g.rd.slots.length))) g.RC
        hslt hslfacts.1, hmot', ← hrbx]
    simp only [slotCells_motive]
    simp (config := { maxSteps := 2000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine SlotAux.wpS_exists_front fun m1 => ?_
    refine SlotAux.wpS_exists_front fun m2 => ?_
    rw [pure_sepConj_of_true hrdfacts, pure_sepConj_of_true hslfacts]
    have hrtSA : a.rt.toNat ≤ g.SA.toNat := by rw [← hRDrt]; omega
    have hSAK : g.SA.toNat + 24 * g.rd.slots.length ≤ g.K.toNat := by
      have h1 := hslfacts.2.1
      have h2 := hslfacts.2.2.1
      have h3 := hrdfacts.2.1
      omega
    have hrbxN : s.regs.rbx.toBitVec.toNat = g.SA.toNat + 24 * g.s := by
      rw [hrbx, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.rl.isLt
      omega
    have hrdbx : RdOK s.regs.rbx.toBitVec 24 := by
      refine RdOK.within_wr hwr ?_
      have hsub : (s.regs.rbx.toBitVec - a.rt).toNat = s.regs.rbx.toBitVec.toNat - a.rt.toNat := by
        rw [BitVec.toNat_sub]
        have := a.rl.isLt
        omega
      rw [hsub]
      omega
    xrun hk
    simp only [Dread.chunk, Dread.payloadCells, Dread.payloadBytes]
    refine wpS_fact (φ := ((g.M + BitVec.ofNat 64 (round8 (4 * g.rd.slots.length))).toNat ≤ m1.toNat
          ∧ m2.toNat ≤ g.RC.toNat) ∧
        (m1.toNat ≤ (Ps.getD g.s 0#64).toNat ∧
          (Ps.getD g.s 0#64).toNat + 4 * g.key.ds.length ≤ m2.toNat ∧
          G4T.MinorSlot.SlotFits (ClassSlot.motive g.key))) (fun h hh => ?_)
      fun ⟨⟨hLe, hm2RC⟩, hch⟩ => ?_
    · obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_left hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_left hh
      obtain ⟨_, hh⟩ := SlotAux.holds_left hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_left hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨hA, hhA⟩ := SlotAux.holds_left hh
      obtain ⟨_, hh⟩ := SlotAux.holds_right hh
      obtain ⟨_, hhc⟩ := SlotAux.holds_left hh
      obtain ⟨_, hht⟩ := SlotAux.holds_right hh
      exact ⟨⟨chunksLe_le _ _ _ _ hA hhA, chunks_le _ _ _ _ _ hht⟩,
        SlotAux.pure_of_holds hhc⟩
    rw [pure_sepConj_of_true hch]
    have hr13mul : s.regs.r13.toBitVec * 4#64 = BitVec.ofNat 64 (4 * g.j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h13]
      omega
    rw [words32_split (Ps.getD g.s 0#64) (G4T.MinorSlot.u32s g.key.ds) g.j
      (by rw [G4T.MinorSlot.u32s]; simpa using hjlt), ← hr13mul]
    have hrdP : RdOK (Ps.getD g.s 0#64 + s.regs.r13.toBitVec * 4#64) 4 := by
      rw [hr13mul]
      refine payload_rd a.rt a.rl m1 m2 (Ps.getD g.s 0#64) g.key.ds.length g.j hjlt hwr ?_ hch.1
        hch.2.1 ?_
      · have h1 := hslfacts.2.1
        have h2 := hslfacts.2.2.1
        have h3 : (g.M + BitVec.ofNat 64 (round8 (4 * g.rd.slots.length))).toNat
            = g.M.toNat + round8 (4 * g.rd.slots.length) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have := a.rl.isLt
          omega
        rw [h3] at hLe
        rw [← hRDrt]
        omega
      · have h3 := hrdfacts.2.1
        omega
    xrun hk
    have hregsE : CbA.regs a.σ a.a s0 := hargs.1.2.2.1
    have hnP : a.a.params.length < 2 ^ 32 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hregsE
      exact h
    have hneedN : a.lo.toNat + (nd + 96 + 144) ≤ t.regs.rsp.toBitVec.toNat := by
      have h := hargs.1.2.2.2.2.2.2.1
      rw [hs0] at h
      exact h
    have htspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 136 := by
      have h : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hareaT : StackArea a.lo t.regs.rsp.toBitVec := by
      rw [← hs0]; exact hacc.2.2.2
    have hfvmeq : s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 88 := by
      rw [htsp]; bv_omega
    have hfvmrd : RdOK (s.regs.rsp.toBitVec + 48#64) 40 := by
      rw [hfvmeq]
      refine (hareaT.guard (slack := 88) (by omega)).1.within ?_
      rw [BitVec.sub_self, BitVec.toNat_zero]
      omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := hareaT.below (n := 144) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
        rw [htsp]; bv_omega] at h
    xcallIL (by exact fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) hrep with
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨s.regs.rsp.toBitVec + 48#64, fvmWords a.a, .canon a.a.params, g.key.ds[g.j]'hjlt⟩⟩ :
        IArgs T RfA)
      ((s.regs.rsp.toBitVec + 48#64) ↦₆₄* fvmWords a.a)
      (pointsToWords64RO (s.regs.rsp.toBitVec + 48#64) (fvmWords a.a))
      (HsRO a.a.L a.a.params) (frame := F1)
    case hl => exact Lends.pointsToWords64 _ _
    case hx =>
      show (pointsToWords64RO (s.regs.rsp.toBitVec + 48#64) (fvmWords a.a) ∗ HsRO a.a.L a.a.params)
        ⊢ FvmRO (s.regs.rsp.toBitVec + 48#64) (fvmWords a.a) (FvMap.canon a.a.params)
      unfold FvmRO
      dsimp only
      rw [pure_sepConj_of_true (show (fvmWords a.a).length = 5 ∧ (fvmWords a.a).getD 0 0#64 = 3#64 ∧
          ((fvmWords a.a).getD 2 0#64).toNat = a.a.params.length ∧
          RdOK (s.regs.rsp.toBitVec + 48#64) 40 from
        ⟨rfl, rfl, by
          show (BitVec.ofNat 64 a.a.params.length).toNat = a.a.params.length
          rw [BitVec.toNat_ofNat]
          omega, hfvmrd⟩)]
      show (pointsToWords64RO (s.regs.rsp.toBitVec + 48#64) (fvmWords a.a) ∗ HsRO a.a.L a.a.params)
        ⊢ (pointsToWords64RO (s.regs.rsp.toBitVec + 48#64) (fvmWords a.a) ∗
            HsRO ((fvmWords a.a).getD 1 0#64) a.a.params)
      exact entails_refl _
    case hdup => exact Lend.dup (roPlain_HsRO _ _)
    case hmem =>
      try simp only [Reg64s.get64]
      delta IAt CMem KMade keyArr FrameW fvmWords cbcSig
      dsimp only
      xent
    case h14 =>
      show s.regs.r14.toBitVec = a.S
      rw [h14]; exact hS
    case h15 =>
      show s.regs.r15.toBitVec = a.B
      rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, hkey.2.2 _ (List.getElem_mem hjlt), ?_⟩
      · first
        | rfl
        | · show _ = s.regs.rsp.toBitVec + 48#64
            bv_omega
      · have hlt32 := hfit.2.2.2 _ (List.getElem_mem hjlt)
        have hkey32 : ∀ (h : g.j < (G4T.MinorSlot.u32s g.key.ds).length) (n : Nat),
            (G4T.MinorSlot.u32s g.key.ds)[g.j]'h = BitVec.ofNat 32 n → n < 2 ^ 32 →
            (BitVec.setWidth 64 ((G4T.MinorSlot.u32s g.key.ds)[g.j]'h)).toNat = n := by
          intro h n he hn
          rw [he]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        refine hkey32 _ _ ?_ hlt32
        simp only [G4T.MinorSlot.u32s, List.getElem_map]
      ·
        show ∀ q ∈ a.a.params, (g.σ.store.decodeE q).isSome
        intro q hq
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpl, -⟩ := hregsE
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
          (show (g.σ.store.viewE? q).isSome = true from (hpl q hq).ext hext)
        exact ConLecheX86.Link.decodeE_isSome_of_view hrepK.1.wf hv
    case hrep => exact hrepK
    case htop => exact Nat.le_trans hφ hargs.1.2.2.2.2.1
    case hlo => exact hargs.1.2.2.2.2.2.1
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hacc.2.1.mono hrt hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (hend_of hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_anyC hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hrtN : g.rt.toNat ≤ rt1.toNat := hrt1
      have hφN : φ1 ≤ g.φ := hφ1
      have hrd12' : RdOK (s.regs.r12.toBitVec + 8#64) 8 := by
        refine hrd12.within ?_
        rw [show s.regs.r12.toBitVec + 8#64 - s.regs.r12.toBitVec = 8#64 from by bv_omega]
        decide
      delta IAt
      dsimp only
      xstep 1
      have hwrA : WrOK (g.A + s.regs.r13.toBitVec * 4#64) 4 := by
        rw [hr13mul]
        have hr8 := SlotAux.round8_ge (4 * g.key.ds.length)
        have hlt := a.rl.isLt
        refine hwr.within ?_
        have hA : (g.A + BitVec.ofNat 64 (4 * g.j) - a.rt).toNat
            = g.A.toNat + 4 * g.j - a.rt.toNat := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hA]
        omega
      rw [hdslen, ← hr13mul,
        SlotAux.region_peel (g.A + s.regs.r13.toBitVec * 4#64)
          (g.A + s.regs.r13.toBitVec * 4#64 + 4#64) 4 (4 * (g.key.ds.length - g.j))
          (by omega) (by omega) rfl]
      xstep 1
      have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      have hr13s : (s.regs.r13.toBitVec + 1#64).toNat = g.j + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h13]
        omega
      xstep 2
      xcut (.canon { g with ds := g.ds ++ [v], j := g.j + 1, σ := σ1, x := x1, φ := φ1, rt := rt1 })
      · refine hup_canon _ _ ?_
        refine ⟨⟨?hbase, hslt, hmot, houtlen, hkwlen, hkeysok, hrbp, h12, ?hr13, ?hjle, hread,
          hmdone, hqA, ?hAend, hrtRD, hrtq1, hq1K, hKq, ?hds32, ?hkall, ?hkout, ?hkey, ?hdsl,
          hRDrt, hRDq1, hRDSA, hkshape⟩, hrbx, ?hdslen, ?hstep⟩
        case hbase =>
          unfold Base
          exact ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep1,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
            Nat.le_trans hrt hrt1, hroom1⟩
        case hr13 => exact hr13s
        case hjle =>
          show g.j + 1 ≤ g.key.ds.length
          omega
        case hAend =>
          show g.A.toNat + round8 (4 * g.key.ds.length) ≤ rt1.toNat
          omega
        case hds32 =>
          intro d hd
          rcases List.mem_append.mp hd with h | h
          · exact hds32 d h
          · rw [List.mem_singleton.mp h]; exact hv32
        case hkall => exact fun ky hky => keyLive_ext hext1 (hkall ky hky)
        case hkout => exact fun ky hky => keyLive_ext hext1 (hkout ky hky)
        case hkey => exact keyLive_ext hext1 hkey
        case hdsl =>
          intro d hd
          rcases List.mem_append.mp hd with h | h
          · exact (hdsl d h).ext hext1
          · rw [List.mem_singleton.mp h]; exact hres1.2
        case hdslen =>
          show (g.ds ++ [v]).length = g.j + 1
          simp [hdslen]
        case hstep => exact CbcM.MDone.step hjlt hcanon hM1
      ·
        show m ⊨ _
        delta CMem KMade keyArr FrameW cbcSig
        dsimp only
        have hvax : BitVec.ofNat 32 v = BitVec.setWidth 32 s1.regs.rax.toBitVec := by
          apply BitVec.eq_of_toNat_eq
          have hr : s1.regs.rax.toBitVec.toNat = v := hres1.1
          rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hr]
        rw [SlotAux.key_record_close, hK0, hK1, hK2,
          show ((g.ds ++ [v]).map (BitVec.ofNat 32) : List (BitVec 32))
              = g.ds.map (BitVec.ofNat 32) ++ [BitVec.ofNat 32 v] from by simp,
          ibList_snoc, hvax, List.length_map, hdslen, ← hr13mul,
          show (g.ds ++ [v]).length = g.j + 1 from by simp [hdslen],
          show g.A + BitVec.ofNat 64 (4 * (g.j + 1))
              = g.A + s.regs.r13.toBitVec * 4#64 + 4#64 from by
            rw [hr13mul]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega,
          show 4 * (g.key.ds.length - (g.j + 1)) = 4 * (g.key.ds.length - g.j) - 4 from by omega]
        rw [show rt1.toNat - g.A.toNat - 4 * g.key.ds.length
              = rt1.toNat - (g.A + BitVec.ofNat 64 (4 * g.key.ds.length)).toNat from by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have h1 := SlotAux.round8_ge (4 * g.key.ds.length)
            have := a.rl.isLt
            omega,
          ← region_join (u := g.A + BitVec.ofNat 64 (4 * g.key.ds.length)) (m := g.rt) (P := rt1)
            (by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              have h1 := SlotAux.round8_ge (4 * g.key.ds.length)
              have := a.rl.isLt
              omega) hrt1,
          show g.rt.toNat - (g.A + BitVec.ofNat 64 (4 * g.key.ds.length)).toNat
              = g.rt.toNat - g.A.toNat - 4 * g.key.ds.length from by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have h1 := SlotAux.round8_ge (4 * g.key.ds.length)
            have := a.rl.isLt
            omega]
        unfold ReadMadeAt Dread.SlotsReg
        simp (config := { maxSteps := 2000000 }) only [sepExists_sepConj_left,
          sepExists_sepConj_right]
        refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (sepExists_intro Ps)) hm
        rw [SlotAux.slotArr_split g.SA g.rd.slots Ps g.s hslt hslfacts.1,
          chunks_split g.s g.rd.slots Ps (g.M + BitVec.ofNat 64 (round8 (4 * g.rd.slots.length)))
            g.RC hslt hslfacts.1, hmot', ← hrbx]
        simp only [slotCells_motive]
        simp (config := { maxSteps := 2000000 }) only [sepExists_sepConj_left,
          sepExists_sepConj_right]
        refine SepProp.entails_trans ?_ (sepExists_intro m1)
        refine SepProp.entails_trans ?_ (sepExists_intro m2)
        rw [pure_sepConj_of_true hrdfacts, pure_sepConj_of_true hslfacts]
        simp only [Dread.chunk, Dread.payloadCells, Dread.payloadBytes]
        rw [pure_sepConj_of_true hch, words32_split (Ps.getD g.s 0#64)
          (G4T.MinorSlot.u32s g.key.ds) g.j (by rw [G4T.MinorSlot.u32s]; simpa using hjlt),
          ← hr13mul]
        simp only [fvmWords]
        xent
      · show (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG
            + (g.key.ds.length - (g.j + 1)) + g.key.ds.length + 2
          < (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG
            + (g.key.ds.length - g.j) + g.key.ds.length + 2
        omega

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
