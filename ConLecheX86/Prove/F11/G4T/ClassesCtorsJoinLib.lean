import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinDefs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits payloadCellsRO SlotCellsRO slotCellsRO slotArrRO RdCellsRO
  IhCellsRO SlotFits)

/-! ## Read-only views may be held twice -/

section RO

variable [XHost]

theorem ja_ro_HsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem ja_ro_CsRO (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem ja_ro_NfsRO (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (ja_ro_HsRO _ _))

theorem ja_ro_nfsCellsRO : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, e :: es => (ja_ro_NfsRO a e).sepConj (ja_ro_nfsCellsRO as es)

theorem ja_ro_NfsTblRO (T : BitVec 64) (es : List NestCtorNf) : ROPlain (NfsTblRO T es) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    (ja_ro_nfsCellsRO _ _))

theorem ja_ro_TmajROw (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64))
    (Loc : BitVec 64 → List Handle → Prop) : ROPlain (TmajROw a M tm Loc) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((ja_ro_HsRO _ _).sepConj
    ((ja_ro_HsRO _ _).sepConj ((ja_ro_CsRO _ _ _).sepConj (ja_ro_NfsTblRO _ _)))))

theorem ja_ro_TmajRO (a : BitVec 64) (M : TargetMajor) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (TmajRO a M Loc) :=
  ROPlain.sepExists fun _ => ja_ro_TmajROw _ _ _ _

theorem ja_ro_msRO (Loc : BitVec 64 → List Handle → Prop) :
    ∀ (a : BitVec 64) (ms : List TargetMajor), ROPlain (msRO a ms Loc)
  | _, [] => by simp only [msRO]; exact ROPlain.emp
  | a, M :: ms => by simp only [msRO]; exact (ja_ro_TmajRO a M Loc).sepConj (ja_ro_msRO Loc _ ms)

/-- `msROc` (each class's LPS lists placed by `LocOf E M`) may be held twice. -/
theorem ja_ro_msROc (E : ConLecheX86.Prove.Env.EnvImg) :
    ∀ (a : BitVec 64) (ms : List TargetMajor), ROPlain (msROc E a ms)
  | _, [] => by simp only [msROc]; exact ROPlain.emp
  | a, M :: ms => by simp only [msROc]; exact (ja_ro_TmajRO a M (LocOf E M)).sepConj (ja_ro_msROc E _ ms)

theorem ja_ro_ShapeRO (pA : BitVec 64) (hdr mw : List (BitVec 64)) : ROPlain (ShapeRO pA hdr mw) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))

theorem ja_ro_SlotCellsRO (o : BitVec 64) (kind m a b : BitVec 32) (P : BitVec 64) :
    ROPlain (SlotCellsRO o kind m a b P) :=
  (ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj
    ((ROPlain.pointsTo32RO _ _).sepConj (ROPlain.pointsTo64RO _ _))))

theorem ja_ro_slotCellsRO (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) : ROPlain (slotCellsRO o sl P) := by
  cases sl <;> exact ja_ro_SlotCellsRO _ _ _ _ _ _

theorem ja_ro_slotArrRO : ∀ (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)),
    ROPlain (slotArrRO A sls Ps)
  | _, [], _ => ROPlain.emp
  | _, _ :: _, [] => ROPlain.emp
  | A, sl :: sls, P :: Ps => (ja_ro_slotCellsRO A sl P).sepConj (ja_ro_slotArrRO _ sls Ps)

theorem ja_ro_RdRO (o : BitVec 64) (rd : ClassRead) (ncls : Nat) (SA RC : BitVec 64) (Ps : List (BitVec 64)) :
    ROPlain (RdRO o rd ncls SA RC Ps) :=
  ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
    (ROPlain.pointsTo64RO _ _)))).sepConj (ja_ro_slotArrRO _ _ _)

theorem ja_ro_payloadCellsRO (sl : ClassSlot) (P : BitVec 64) : ROPlain (payloadCellsRO sl P) := by
  cases sl <;> exact roPlain_words32RO _ _

theorem ja_ro_minorPayloadsRO : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)), ROPlain (minorPayloadsRO sls Ps)
  | [], _ => ROPlain.emp
  | .minor _ _ _ :: _, [] => ROPlain.emp
  | .motive _ :: _, [] => ROPlain.emp
  | .minor c C ihs :: sls, P :: Ps =>
      ((ROPlain.pure _).sepConj (ja_ro_payloadCellsRO (.minor c C ihs) P)).sepConj (ja_ro_minorPayloadsRO sls Ps)
  | .motive _ :: sls, _ :: Ps => ja_ro_minorPayloadsRO sls Ps

theorem ja_ro_IhRO (P : BitVec 64) (ihs : List (Nat × Nat)) : ROPlain (FieldsOf.IhRO P ihs) :=
  (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

/-- **`Cc.cells` with class `c`'s TMAJ opened may be held twice.** -/
theorem ja_ro_open (x : Cc) (c : Nat) (M : TargetMajor) (tm as : List (BitVec 64)) :
    ROPlain (CcCellsOpen x c M tm as) :=
  (ROPlain.pure _).sepConj ((ja_ro_ShapeRO _ _ _).sepConj ((ja_ro_HsRO _ _).sepConj ((ja_ro_RdRO _ _ _ _ _ _).sepConj
    ((ja_ro_minorPayloadsRO _ _).sepConj ((ja_ro_msROc _ _ _).sepConj
      (((ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((ja_ro_HsRO _ _).sepConj
        ((ja_ro_HsRO _ _).sepConj ((ja_ro_CsRO _ _ _).sepConj ((ROPlain.pure _).sepConj
          ((ROPlain.pointsToWords64RO _ _).sepConj (ja_ro_nfsCellsRO _ _)))))))).sepConj (ja_ro_msROc _ _ _)))))))

end RO

/-! ## Picking read copies out of a read-only view -/

section Pick

variable [XHost]

theorem ja_pick {P X F : SepProp} (h : P ⊢ X ∗ F) : P ⊢ X ∗ anyHeap :=
  entails_trans h (sepConj_mono_right (entails_anyHeap F))

/-- Two picks in a row. -/
theorem ja_pick2 {P Y X : SepProp} (h1 : P ⊢ Y ∗ anyHeap) (h2 : Y ⊢ X ∗ anyHeap) : P ⊢ X ∗ anyHeap := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

/-- The ih pairs of the minor slot `sl` out of the minor slots' payloads. -/
theorem ja_payload : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (sl : Nat) {c C : Nat}
    {ihs : List (Nat × Nat)} {P : BitVec 64}, sls[sl]? = some (.minor c C ihs) → Ps[sl]? = some P →
    minorPayloadsRO sls Ps ⊢ FieldsOf.IhRO P ihs ∗ anyHeap
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | .minor c0 C0 ihs0 :: sls, P0 :: Ps, 0, c, C, ihs, P, h1, h2 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, ClassSlot.minor.injEq] at h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := h1
      subst h2
      simp only [minorPayloadsRO]
      exact sepConj_mono_right (entails_anyHeap _)
  | .motive _ :: _, _ :: _, 0, _, _, _, _, h1, _ => by simp at h1
  | .minor c0 C0 ihs0 :: sls, P0 :: Ps, n + 1, c, C, ihs, P, h1, h2 => by
      simp only [List.getElem?_cons_succ] at h1 h2
      simp only [minorPayloadsRO]
      refine entails_trans (sepConj_mono_right (ja_payload sls Ps n h1 h2)) ?_
      rw [sepConj_left_comm]
      exact sepConj_mono_right (entails_anyHeap _)
  | .motive _ :: sls, _ :: Ps, n + 1, c, C, ihs, P, h1, h2 => by
      simp only [List.getElem?_cons_succ] at h1 h2
      simp only [minorPayloadsRO]
      exact ja_payload sls Ps n h1 h2

omit [XHost] in
theorem ja_esAddrs_cons (a : BitVec 64) (as : List (BitVec 64)) (e : NestCtorNf) (es : List NestCtorNf)
    (C : Handle) :
    esAddrs (a :: as) (e :: es) C = if (e.ctor == C) = true then a :: esAddrs as es C else esAddrs as es C := by
  simp only [esAddrs, List.zip_cons_cons, List.filter_cons]
  split <;> simp_all

/-- **The NFS cells of the filter's entries** out of the class's NFS cells. -/
theorem ja_nfs_filter (C : Handle) : ∀ (as : List (BitVec 64)) (nfs : List NestCtorNf), as.length = nfs.length →
    nfsCellsRO as nfs ⊢ nfsCellsRO (esAddrs as nfs C) (nfs.filter (·.ctor == C)) ∗ anyHeap
  | [], [], _ => by
      simp only [esAddrs, List.zip_nil_left, List.filter_nil, List.map_nil, nfsCellsRO]
      exact entails_trans (entails_anyHeap _) (by rw [emp_sepConj]; exact entails_refl _)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, e :: es, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [ja_esAddrs_cons, List.filter_cons]
      by_cases he : (e.ctor == C) = true
      · simp only [he, ite_true, nfsCellsRO]
        rw [sepConj_assoc]
        exact sepConj_mono_right (ja_nfs_filter C as es h)
      · simp only [he, ite_false, Bool.false_eq_true, nfsCellsRO]
        refine entails_trans (sepConj_mono_right (ja_nfs_filter C as es h)) ?_
        rw [sepConj_left_comm]
        exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
/-- The CS words split at entry `j`'s second word (`CS_NF`). -/
theorem ja_cs_split (C : BitVec 64) (cw : List (BitVec 64)) (j : Nat) (hj : 3 * j + 1 < cw.length) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ* cw.take (3 * j + 1)) ∗ (((C + BitVec.ofNat 64 (24 * j) + 8#64) ↦₆₄ᵣ
      cw.getD (3 * j + 1) 0#64) ∗ ((C + BitVec.ofNat 64 (24 * j) + 8#64 + 8#64) ↦₆₄ᵣ* cw.drop (3 * j + 2))) := by
  rw [wordsRO_split C cw (3 * j + 1), List.length_take, Nat.min_eq_left (by omega)]
  rw [List.drop_eq_getElem_cons (by omega), pointsToWords64RO_cons]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have e : C + BitVec.ofNat 64 (8 * (3 * j + 1)) = C + BitVec.ofNat 64 (24 * j) + 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e]

/-- **The CS word `CS_NF` of constructor `j`** (its low half is the field count) out of the CS array. -/
theorem ja_cs_cell (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) (j : Nat)
    (ct : CValH × Nat) (hj : cs[j]? = some ct) :
    CsRO C cs Loc ⊢ (∃∗ w : BitVec 64, ⌜(w.setWidth 32).toNat = ct.2 ∧
      RdOK (C + BitVec.ofNat 64 (24 * j) + 8#64) 8⌝ ∗ ((C + BitVec.ofNat 64 (24 * j) + 8#64) ↦₆₄ᵣ w)) ∗
      anyHeap := by
  unfold CsRO
  refine sepExists_elim fun cw => pure_elim fun hcw => ?_
  obtain ⟨hrep, -, hrd⟩ := hcw
  have hjl : j < cs.length := by
    rcases Nat.lt_or_ge j cs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have hct : cs[j] = ct := by rw [List.getElem?_eq_getElem hjl] at hj; exact Option.some.inj hj
  have hcl : 3 * j + 1 < cw.length := by rw [hrep.1]; omega
  have hw : ((cw.getD (3 * j + 1) 0#64).setWidth 32).toNat = ct.2 := by
    have := (hrep.2 j hjl).2.2
    rw [hct] at this
    exact this
  have hr : RdOK (C + BitVec.ofNat 64 (24 * j) + 8#64) 8 := by
    have := hrd.sub (24 * j + 8) 8 (by omega)
    rwa [show C + BitVec.ofNat 64 (24 * j + 8) = C + BitVec.ofNat 64 (24 * j) + 8#64 by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]] at this
  rw [ja_cs_split C cw j hcl]
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro (cw.getD (3 * j + 1) 0#64)))
  rw [pure_sepConj_of_true ⟨hw, hr⟩, sepConj_left_comm]
  exact sepConj_mono_right (entails_anyHeap _)

/-- A CS array's place fact forgotten. -/
theorem ja_csRO_forget (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    CsRO C cs Loc ⊢ CsRO C cs := by
  unfold CsRO
  refine sepExists_elim fun cw => pure_elim fun hcw => ?_
  exact entails_trans (pure_intro ⟨hcw.1, fun _ _ => trivial, hcw.2.2⟩) (sepExists_intro (P := fun cw =>
    ⌜CsRep cs cw ∧ CsLps (fun _ _ => True) cs cw ∧ RdOK C (8 * cw.length)⌝ ∗ (C ↦₆₄ᵣ* cw)) cw)

/-- A TMAJ's CS place fact forgotten. -/
theorem ja_tmajRO_forget (a : BitVec 64) (M : TargetMajor) (Loc : BitVec 64 → List Handle → Prop) :
    TmajRO a M Loc ⊢ TmajRO a M := by
  unfold TmajRO TmajROw
  refine sepExists_elim fun tm => ?_
  refine entails_trans ?_ (sepExists_intro tm)
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (ja_csRO_forget _ _ _)))))

/-- **`msROc`'s CS place facts forgotten** (the MS at the default place). -/
theorem ja_msROc_forget (E : ConLecheX86.Prove.Env.EnvImg) :
    ∀ (a : BitVec 64) (ms : List TargetMajor), msROc E a ms ⊢ msRO a ms
  | _, [] => by simp only [msROc, msRO]; exact entails_refl _
  | a, M :: ms => by
      simp only [msROc, msRO]
      exact sepConj_mono (ja_tmajRO_forget a M (LocOf E M)) (ja_msROc_forget E _ ms)

end Pick

/-! ## Memory facts at the level of `⊨` and `wpS` -/

section Sat

variable [XHost]

/-- Copy a read-only part `X` of a factor `P` in front (the first copy). -/
theorem ja_sat_copy0 {m : Mem 64} {P X R : SepProp} (hP : ROPlain P) (hX : P ⊢ X ∗ anyHeap) (h : m ⊨ P ∗ R) :
    m ⊨ X ∗ (P ∗ R) := by
  have h1 := Satisfies.mono (sepConj_mono_left (entails_trans (Lend.dup hP) (sepConj_mono_left hX))) h
  rw [show ((X ∗ anyHeap) ∗ P) ∗ R = anyHeap ∗ (X ∗ (P ∗ R)) by ac_rfl] at h1
  exact Satisfies.drop_left h1

/-- Copy a read-only part `X` of a factor `P` in front (after other copies `Y`). -/
theorem ja_sat_copy {m : Mem 64} {P X Y R : SepProp} (hP : ROPlain P) (hX : P ⊢ X ∗ anyHeap)
    (h : m ⊨ Y ∗ (P ∗ R)) : m ⊨ (X ∗ Y) ∗ (P ∗ R) := by
  have h1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left
    (entails_trans (Lend.dup hP) (sepConj_mono_left hX)))) h
  rw [show Y ∗ (((X ∗ anyHeap) ∗ P) ∗ R) = anyHeap ∗ ((X ∗ Y) ∗ (P ∗ R)) by ac_rfl] at h1
  exact Satisfies.drop_left h1

theorem ja_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem ja_sat_mono {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  fun m hm => h m (SepProp.Satisfies.mono he hm)

theorem ja_wpS_pack {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {Pm F : SepProp} {x : Cc} {c : Nat} {M : TargetMajor} {tm as : List (BitVec 64)} {j sl : Nat}
    {ct : CValH × Nat} {cn cl : Nat} {ihs : List (Nat × Nat)} {P : BitVec 64}
    (hPm : Pm ⊢ CcCellsOpen x c M tm as ∗ F) (hM : x.ms[c]? = some M) (hct : M.ctors[j]? = some ct)
    (hsl : x.rd.slots[sl]? = some (.minor cl cn ihs)) (hP : x.Ps[sl]? = some P) (has : as.length = M.nfs.length)
    (h : ∀ w : BitVec 64, (w.setWidth 32).toNat = ct.2 → RdOK (tmCtors tm + BitVec.ofNat 64 (24 * j) + 8#64) 8 →
      wpS p Q E s (SepProp.Satisfies (((tmCtors tm + BitVec.ofNat 64 (24 * j) + 8#64) ↦₆₄ᵣ w) ∗
        (ShapeRO x.pa x.hdr x.mws ∗ (FieldsOf.IhRO P ihs ∗ (HsRO x.ft x.formerTys ∗ (msROc x.E x.msa x.ms ∗
          (nfsCellsRO (esAddrs as M.nfs ct.1.name) (M.nfs.filter (·.ctor == ct.1.name)) ∗
            (CcCellsOpen x c M tm as ∗ F))))))))) :
    wpS p Q E s (SepProp.Satisfies Pm) := by
  intro m hm
  have hro := ja_ro_open x c M tm as
  have h0 := SepProp.Satisfies.mono hPm hm
  have h1 := ja_sat_copy0 hro (ja_pick2 (ja_pick (F := _) (by unfold CcCellsOpen; xent))
    (ja_nfs_filter ct.1.name as M.nfs has)) h0
  have hcells : CcCellsOpen x c M tm as ⊢ x.cells := cells_close hM
  have h2 := ja_sat_copy (X := msROc x.E x.msa x.ms) hro
    (entails_trans hcells (ja_pick (F := _) (by unfold Cc.cells; xent))) h1
  have h3 := ja_sat_copy (X := HsRO x.ft x.formerTys) hro (ja_pick (F := _) (by unfold CcCellsOpen; xent)) h2
  have h4 := ja_sat_copy (X := FieldsOf.IhRO P ihs) hro (ja_pick2 (ja_pick (F := _) (by unfold CcCellsOpen; xent))
    (ja_payload x.rd.slots x.Ps sl hsl hP)) h3
  have h5 := ja_sat_copy (X := ShapeRO x.pa x.hdr x.mws) hro (ja_pick (F := _) (by unfold CcCellsOpen; xent)) h4
  have h6 := ja_sat_copy hro (ja_pick2 (ja_pick (F := _) (by unfold CcCellsOpen; xent))
    (ja_cs_cell (tmCtors tm) M.ctors _ j ct hct)) h5
  rw [sepConj_assoc, sepExists_sepConj] at h6
  obtain ⟨hh, ⟨w, hw⟩, hk⟩ := h6
  have hw' : m ⊨ (⌜(w.setWidth 32).toNat = ct.2 ∧ RdOK (tmCtors tm + BitVec.ofNat 64 (24 * j) + 8#64) 8⌝ ∗
      ((tmCtors tm + BitVec.ofNat 64 (24 * j) + 8#64) ↦₆₄ᵣ w)) ∗ _ := ⟨hh, hw, hk⟩
  rw [sepConj_assoc] at hw'
  obtain ⟨hh', hw2, hk'⟩ := hw'
  rw [pure_sepConj] at hw2
  have hfin : m ⊨ ((tmCtors tm + BitVec.ofNat 64 (24 * j) + 8#64) ↦₆₄ᵣ w) ∗ _ := ⟨hh', hw2.2, hk'⟩
  have e : ∀ B C D E G H : SepProp, (B ∗ (C ∗ (D ∗ (E ∗ G)))) ∗ H = B ∗ (C ∗ (D ∗ (E ∗ (G ∗ H)))) := by
    intros; ac_rfl
  rw [e] at hfin
  exact h w hw2.1.1 hw2.1.2 m hfin

end Sat

/-! ## The model -/

section Model

theorem ja_bind_ok {σ ε α β : Type} {m : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s' : σ}
    {v : β} (h : (m >>= f) s = .ok (v, s')) : ∃ a s1, m s = .ok (a, s1) ∧ f a s1 = .ok (v, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p hp
    exact ⟨p.1, p.2, hp, h⟩

theorem ja_pure_ok {σ ε α : Type} {a b : α} {s s' : σ}
    (h : (Pure.pure a : StateT σ (Except ε) α) s = .ok (b, s')) : a = b ∧ s = s' := by
  cases h; exact ⟨rfl, rfl⟩

theorem ja_bind_of {σ ε α β : Type} {m : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s1 : σ}
    {a : α} (h : m s = .ok (a, s1)) : (m >>= f) s = f a s1 := by
  simp only [bind, StateT.bind, Except.bind, h]

/-- **`classFieldsOf` makes a recursive kind only of an ih pair's class.** -/
theorem ja_cfo_range {I : IndCtx RState} {p : BlockShape} {ihs : List (Nat × Nat)} {n : Nat}
    (hr : ∀ q ∈ ihs, q.2 < n) : ∀ (i : Nat) (fvs : List Handle) {σ σ' : RState} {ks : List ClassField},
    @classFieldsOf RState I p ihs i fvs σ = .ok (ks, σ') → ∀ t k, ClassField.recursive t k ∈ ks → t < n
  | _, [], σ, σ', ks, h, t, k, hk => by
      simp only [classFieldsOf] at h
      rw [← (ja_pure_ok h).1] at hk; cases hk
  | i, f :: fs, σ, σ', ks, h, t, k, hk => by
      unfold classFieldsOf at h
      obtain ⟨w, σ1, -, h⟩ := ja_bind_ok h
      obtain ⟨occ, σ2, -, h⟩ := ja_bind_ok h
      dsimp only at h
      split at h
      · obtain ⟨rest, σ3, hrest, h⟩ := ja_bind_ok h
        rw [← (ja_pure_ok h).1] at hk
        simp only [List.mem_cons, reduceCtorEq, false_or] at hk
        exact ja_cfo_range hr (i + 1) fs hrest t k hk
      · split at h
        · rename_i hne hone
          obtain ⟨bsx, σ3, -, h⟩ := ja_bind_ok h
          obtain ⟨rest, σ4, hrest, h⟩ := ja_bind_ok h
          rw [← (ja_pure_ok h).1] at hk
          simp only [List.mem_cons] at hk
          rcases hk with hk | hk
          · simp only [ClassField.recursive.injEq] at hk
            rw [hk.1]
            simp only [Bool.and_eq_true, beq_iff_eq] at hone
            have hl := hone.2
            have hmem : (List.filter (fun x => x.1 == i) ihs).getD 0 default ∈ ihs := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact (List.mem_filter.1 (List.getElem_mem _)).1
            exact hr _ hmem
          · exact ja_cfo_range hr (i + 1) fs hrest t k hk
        · simp [fail, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
          cases h

end Model

section Carry

variable (T : TierI)

theorem ja_node_ext {st st' : Store} (hx : st.Ext st') {h : Handle} {n : Node} (hn : st.node? h = some n) :
    st'.node? h = some n := by
  unfold Store.node? at hn ⊢
  cases e : st.nodes[h]? with
  | none => rw [e] at hn; cases hn
  | some ent => rw [e] at hn; rw [hx.nodes h ent e]; exact hn

theorem ja_paramLvlsAt_ext {st st' : Store} (hx : st.Ext st') {lps : List Handle} {lv : Handle}
    (h : ParamLvlsAt st lps lv) : ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hv⟩ := h
  exact ⟨us, hl, fun q hq' => ja_node_ext hx (hq q hq'), ja_node_ext hx hv⟩

theorem ja_allLiveH_ext {st st' : Store} (hx : st.Ext st') {hs : List Handle} (h : AllLiveH st hs) :
    AllLiveH st' hs := fun x hx' => (h x hx').ext hx

theorem ja_tmLive_ext {st st' : Store} (hx : st.Ext st') {M : TargetMajor} (h : FieldsAgree.TmLive st M) :
    FieldsAgree.TmLive st' M :=
  ⟨ConLecheX86.Link.isSome_decodeLs_ext hx h.1, ja_allLiveH_ext hx h.2.1, ja_allLiveH_ext hx h.2.2.1,
    ConLecheX86.Link.isSome_decodeN_ext hx h.2.2.2⟩

variable [XHost]

/-- The room's access facts at a higher top. -/
theorem ja_roomAcc_mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

/-- The room after an allocation of `n` bytes. -/
theorem ja_roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

end Carry

end ConLecheX86.Prove.F11.G4T.ClassesCtors
