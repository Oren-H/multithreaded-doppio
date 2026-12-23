import ConLecheX86.F2.Prove.F11.DreadReadCuts
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread

/-! ## Opening existentials and pure facts -/

theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-! ## Rounding and lists in the room -/

theorem ibList_snoc (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    IbList a (vs ++ [v]) = IbList a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  simp only [IbList, X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_nil, sepConj_emp]

theorem round8_le {a m : Nat} (h : a ≤ m) (hm : m % 8 = 0) : round8 a ≤ m := by
  unfold round8; omega

theorem le_round8 (a : Nat) : a ≤ round8 a := by unfold round8; omega

theorem round8_mod (a : Nat) : round8 a % 8 = 0 := by unfold round8; omega

/-! ## The room's access facts at a later top -/

theorem aux_racc_wr [XHost] {S rt rl a : BitVec 64} {n : Nat} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ rl.toNat) : WrOK a n := by
  refine h.2.2.2.within ?_
  have := a.isLt; have := rt.isLt
  rw [BitVec.toNat_sub]; omega

theorem racc_mono [XHost] {S rt r rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ r.toNat)
    (h2 : r.toNat ≤ rl.toNat) : IbRoomAcc S r rl :=
  ⟨h.1, h.2.1, h.2.2.1, aux_racc_wr h h1 (by omega)⟩

theorem racc_wr [XHost] {S rt rl a : BitVec 64} {n : Nat} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ rl.toNat) : WrOK a n :=
  aux_racc_wr h h1 h2

theorem racc_rd [XHost] {S rt rl a : BitVec 64} {n : Nat} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ rl.toNat) : RdOK a n :=
  RdOK.of_wr (aux_racc_wr h h1 h2)

/-! ## The motive positions -/

theorem comv_lt {nP q c : Nat} {mp : List Nat} (h : classOfMotiveVar nP mp q = some c) : c < mp.length := by
  unfold classOfMotiveVar at h
  split at h
  · rw [List.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hc, -⟩ := h
    exact hc
  · cases h

theorem motPosOf_length_le (sls : List ClassSlot) : (motPosOf sls).length ≤ sls.length := by
  unfold motPosOf
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem motPosOf_lt {sls : List ClassSlot} {q : Nat} (h : q ∈ motPosOf sls) : q < sls.length := by
  unfold motPosOf at h
  exact List.mem_range.1 (List.mem_filter.1 h).1

theorem posOf_u32s {l : List Nat} (h : ∀ q ∈ l, q < 2 ^ 32) : ClassOfMotiveVar.posOf (u32s l) = l := by
  simp only [ClassOfMotiveVar.posOf, u32s, List.map_map]
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    have hq := h q (List.mem_cons_self ..)
    simp only [Function.comp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]

variable (T : TierI) [XHost]

theorem aux_SlotCells_region (o : BitVec 64) (k m a b : BitVec 32) (P : BitVec 64) :
    SlotCells o k m a b P ⊢ memRegion o 24 := by
  unfold SlotCells
  have e1 : memRegion o 24 = memRegion o 4 ∗ memRegion (o + 4#64) 4 ∗ memRegion (o + 8#64) 4 ∗
      memRegion (o + 12#64) 4 ∗ memRegion (o + 16#64) 8 := by
    rw [show (24 : Nat) = 4 + 20 from rfl, memRegion_split o 4 20 (by omega),
      show (20 : Nat) = 4 + 16 from rfl, memRegion_split _ 4 16 (by omega),
      show (16 : Nat) = 4 + 12 from rfl, memRegion_split _ 4 12 (by omega),
      show (12 : Nat) = 4 + 8 from rfl, memRegion_split _ 4 8 (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [e1]
  exact sepConj_mono (pts32_region _ _) (sepConj_mono (pts32_region _ _) (sepConj_mono (pts32_region _ _)
    (sepConj_mono (pts32_region _ _) (pointsTo64_memRegion _ _))))

theorem aux_slotCells_region (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) :
    slotCells o sl P ⊢ memRegion o 24 := by
  cases sl with
  | motive k => exact aux_SlotCells_region _ _ _ _ _ _
  | minor c cn ihs => exact aux_SlotCells_region _ _ _ _ _ _

theorem aux_slotArr_region : ∀ (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)),
    Ps.length = sls.length → 24 * sls.length ≤ 2 ^ 64 → slotArr A sls Ps ⊢ memRegion A (24 * sls.length)
  | A, [], Ps, _, _ => by
    show emp ⊢ _
    simp only [List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | A, sl :: sls, [], hl, _ => by simp at hl
  | A, sl :: sls, P :: Ps, hl, hb => by
    show slotCells A sl P ∗ slotArr (A + 24#64) sls Ps ⊢ _
    simp only [List.length_cons] at hl hb ⊢
    rw [show 24 * (sls.length + 1) = 24 + 24 * sls.length by omega, memRegion_split A 24 _ (by omega)]
    exact sepConj_mono (aux_slotCells_region _ _ _) (aux_slotArr_region (A + 24#64) sls Ps (by omega) (by omega))

theorem aux_ihWords_length : ∀ ihs : List (Nat × Nat), (ConLecheX86.Prove.F11.G4T.MinorSlot.ihWords ihs).length = 2 * ihs.length
  | [] => rfl
  | (f, t) :: r => by
    simp only [ConLecheX86.Prove.F11.G4T.MinorSlot.ihWords, List.length_cons, aux_ihWords_length r]; omega

theorem aux_payload_region (sl : ClassSlot) (P : BitVec 64) (h : payloadBytes sl ≤ 2 ^ 64) :
    payloadCells sl P ⊢ memRegion P (payloadBytes sl) := by
  cases sl with
  | motive k =>
    simp only [payloadCells, payloadBytes] at h ⊢
    have := words32_region P (u32s k.ds) (by simpa using h)
    simpa using this
  | minor c cn ihs =>
    simp only [payloadCells, payloadBytes, IhCells] at h ⊢
    have := words32_region P (ConLecheX86.Prove.F11.G4T.MinorSlot.ihWords ihs) (by rw [aux_ihWords_length]; omega)
    rw [aux_ihWords_length, show 4 * (2 * ihs.length) = 8 * ihs.length by omega] at this
    exact this

theorem aux_chunk_region (sl : ClassSlot) (u m P : BitVec 64) :
    chunk sl u m P ⊢ ⌜u.toNat ≤ m.toNat⌝ ∗ memRegion u (m.toNat - u.toNat) := by
  unfold chunk
  refine pure_elim fun ⟨h1, h2, h3⟩ => ?_
  have hm := m.isLt
  refine entails_trans ?_ (pure_intro (by omega))
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (aux_payload_region sl P (by omega)))) ?_
  have hP : (P + BitVec.ofNat 64 (payloadBytes sl)).toNat = P.toNat + payloadBytes sl := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine entails_trans (sepConj_mono_right (region_join P _ _ _ hP (by omega))) ?_
  refine entails_trans (region_join u P _ _ (by omega) (by omega)) ?_
  rw [show P.toNat - u.toNat + (payloadBytes sl + (m.toNat - P.toNat - payloadBytes sl)) = m.toNat - u.toNat by
    omega]
  exact entails_refl _

theorem aux_chunks_region : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64),
    chunks sls Ps u w ⊢ ∃∗ e : Nat, ⌜u.toNat + e ≤ 2 ^ 64 ∧ (u.toNat ≤ w.toNat → w.toNat ≤ u.toNat + e)⌝ ∗
      memRegion u e
  | [], Ps, u, w => by
    show ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat) ⊢ _
    refine pure_elim fun _ => ?_
    have := u.isLt; have := w.isLt
    exact Entails.sepExists_right (w.toNat - u.toNat) (pure_intro ⟨by omega, fun _ => by omega⟩)
  | sl :: sls, [], u, w => by
    show ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat) ⊢ _
    refine pure_elim fun _ => ?_
    have := u.isLt; have := w.isLt
    exact Entails.sepExists_right (w.toNat - u.toNat) (pure_intro ⟨by omega, fun _ => by omega⟩)
  | sl :: sls, P :: Ps, u, w => by
    show (∃∗ m : BitVec 64, chunk sl u m P ∗ chunks sls Ps m w) ⊢ _
    refine sepExists_elim fun m => ?_
    refine entails_trans (sepConj_mono (aux_chunk_region sl u m P) (aux_chunks_region sls Ps m w)) ?_
    rw [sepConj_assoc]
    refine pure_elim fun hum => ?_
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun e => ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun ⟨he1, he2⟩ => ?_
    refine Entails.sepExists_right (m.toNat - u.toNat + e) ?_
    have hw : u.toNat ≤ w.toNat → w.toNat ≤ u.toNat + (m.toNat - u.toNat + e) := by
      intro _
      by_cases hmw : m.toNat ≤ w.toNat
      · have := he2 hmw; omega
      · omega
    refine entails_trans ?_ (pure_intro ⟨by omega, hw⟩)
    exact region_join u m _ _ (by omega) (by omega)

/-- The shape of the arena's rewrite, over any parts. -/
theorem aux_comb {A1 A2 A3 A4 A5 A6 A7 A8 Z B C D E R1 R2 R3 R4 : SepProp} (e2 : A2 ⊢ B) (e34 : A3 ∗ A4 ⊢ C)
    (e5 : A5 ⊢ D ∗ anyHeap) (e678 : A6 ∗ A7 ∗ A8 ⊢ E) (j1 : A1 ∗ B ⊢ R1) (j2 : R1 ∗ C ⊢ R2) (j3 : R2 ∗ D ⊢ R3)
    (j4 : R3 ∗ E ⊢ R4) :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ Z ⊢ R4 ∗ Z ∗ anyHeap := by
  refine entails_trans (Q := A1 ∗ (A2 ∗ ((A3 ∗ A4) ∗ (A5 ∗ ((A6 ∗ A7 ∗ A8) ∗ Z))))) ?_ ?_
  · exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  refine entails_trans (sepConj_mono_right (sepConj_mono e2 (sepConj_mono e34 (sepConj_mono e5
    (sepConj_mono_left e678))))) ?_
  refine entails_trans (Q := ((((A1 ∗ B) ∗ C) ∗ D) ∗ E) ∗ (Z ∗ anyHeap)) ?_ ?_
  · exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  exact sepConj_mono_left (entails_trans (sepConj_mono_left (entails_trans (sepConj_mono_left
    (entails_trans (sepConj_mono_left j1) j2)) j3)) j4)

theorem aux_arena {rt SA M RC rtj : BitVec 64} {sls : List ClassSlot} {Ps : List (BitVec 64)} {cs : List Nat}
    {nR : Nat} (Z : SepProp) (hsa : rt.toNat ≤ SA.toNat) (hm : M.toNat = SA.toNat + 24 * sls.length)
    (hps : Ps.length = sls.length) (hmw : M.toNat + round8 (4 * sls.length) ≤ RC.toNat) (hcs : cs.length ≤ nR)
    (hrc : RC.toNat + 4 * nR ≤ rtj.toNat) :
    memRegion rt (SA.toNat - rt.toNat) ∗ slotArr SA sls Ps ∗ IbList M (u32s (motPosOf sls)) ∗
      memRegion (M + BitVec.ofNat 64 (4 * (motPosOf sls).length))
        (round8 (4 * sls.length) - 4 * (motPosOf sls).length) ∗
      chunks sls Ps (M + BitVec.ofNat 64 (round8 (4 * sls.length))) RC ∗ IbList RC (u32s cs) ∗
      memRegion (RC + BitVec.ofNat 64 (4 * cs.length)) (4 * nR - 4 * cs.length) ∗
      memRegion (RC + BitVec.ofNat 64 (4 * nR)) (rtj.toNat - RC.toNat - 4 * nR) ∗ Z ⊢
    memRegion rt (rtj.toNat - rt.toNat) ∗ Z ∗ anyHeap := by
  have hnm := motPosOf_length_le sls
  have hr8 := le_round8 (4 * sls.length)
  have hrtj := rtj.isLt
  have hM4 : (M + BitVec.ofNat 64 (4 * (motPosOf sls).length)).toNat = M.toNat + 4 * (motPosOf sls).length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hE0 : (M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat = M.toNat + round8 (4 * sls.length) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR4 : (RC + BitVec.ofNat 64 (4 * cs.length)).toNat = RC.toNat + 4 * cs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR4n : (RC + BitVec.ofNat 64 (4 * nR)).toNat = RC.toNat + 4 * nR := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine aux_comb (B := memRegion SA (24 * sls.length)) (C := memRegion M (round8 (4 * sls.length)))
    (D := memRegion (M + BitVec.ofNat 64 (round8 (4 * sls.length)))
      (RC.toNat - (M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat))
    (E := memRegion RC (rtj.toNat - RC.toNat))
    (R1 := memRegion rt (M.toNat - rt.toNat))
    (R2 := memRegion rt ((M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat - rt.toNat))
    (R3 := memRegion rt (RC.toNat - rt.toNat)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact aux_slotArr_region SA sls Ps hps (by omega)
  · refine entails_trans (sepConj_mono_left (words32_region M _ (by simp; omega))) ?_
    simp only [List.length_map]
    refine entails_trans (region_join M _ _ _ hM4 (by omega)) ?_
    rw [show 4 * (motPosOf sls).length + (round8 (4 * sls.length) - 4 * (motPosOf sls).length) =
      round8 (4 * sls.length) by omega]
    exact entails_refl _
  · refine entails_trans (aux_chunks_region sls Ps _ RC) ?_
    refine sepExists_elim fun e => pure_elim fun ⟨he1, he2⟩ => ?_
    have := he2 (by omega)
    exact region_shrink _ _ _ (by omega) he1
  · refine entails_trans (sepConj_mono_left (words32_region RC _ (by simp; omega))) ?_
    simp only [List.length_map]
    rw [← sepConj_assoc]
    refine entails_trans (sepConj_mono_left (region_join RC _ _ _ hR4 (by omega))) ?_
    refine entails_trans (region_join RC _ _ _ (by omega) (by omega)) ?_
    rw [show 4 * cs.length + (4 * nR - 4 * cs.length) + (rtj.toNat - RC.toNat - 4 * nR) =
      rtj.toNat - RC.toNat by omega]
    exact entails_refl _
  · refine entails_trans (region_join rt SA _ _ (by omega) (by omega)) ?_
    rw [show SA.toNat - rt.toNat + 24 * sls.length = M.toNat - rt.toNat by omega]
    exact entails_refl _
  · refine entails_trans (region_join rt M _ _ (by omega) (by omega)) ?_
    rw [show M.toNat - rt.toNat + round8 (4 * sls.length) =
      (M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat - rt.toNat by omega]
    exact entails_refl _
  · refine entails_trans (region_join rt _ _ _ (by omega) (by omega)) ?_
    rw [show (M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat - rt.toNat +
      (RC.toNat - (M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat) = RC.toNat - rt.toNat by omega]
    exact entails_refl _
  · refine entails_trans (region_join rt RC _ _ (by omega) (by omega)) ?_
    rw [show RC.toNat - rt.toNat + (rtj.toNat - RC.toNat) = rtj.toNat - rt.toNat by omega]
    exact entails_refl _

theorem loopMem_none (x : IArgs T ReadArgs) (t : MachineData) (ra : Int64) (R : SepProp) (L : Lp) (cs : List Nat)
    (xj : KImg T.V) (φj : Nat) (rtj b : BitVec 64) (hok : SlotsOK T x L) (hcs : cs.length ≤ x.a.p.recs.length)
    (hrc : L.RC.toNat + 4 * x.a.p.recs.length ≤ rtj.toNat) :
    LoopMem T x t ra R L cs xj φj rtj b ⊢ NoneMem T x t ra R xj φj rtj b := by
  unfold LoopMem NoneMem
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))))))))))
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (aux_arena _ hok.sa hok.m hok.ps hok.mw hcs hrc))))

end ConLecheX86.F2.Prove.F11.Dread.ReadProof
