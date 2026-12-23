import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.DreadSlotsRoom
import ConLecheX86.Prove.F11.RoomTile

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G4.CbcFill

/-! ## Owned spans between two addresses -/

/-- Two stretches of owned bytes that meet are one (no wrap). -/
theorem mseq {a b c : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by omega,
    memRegion_split a (b.toNat - a.toNat) (c.toNat - b.toNat) (by omega), add_sub_toNat_self hab]
  exact entails_refl _

/-- **Two spans that meet are one**, each with its order fact. -/
theorem sseq {P Q : SepProp} {a b c : BitVec 64}
    (hP : P ⊢ ⌜a.toNat ≤ b.toNat⌝ ∗ memRegion a (b.toNat - a.toNat))
    (hQ : Q ⊢ ⌜b.toNat ≤ c.toNat⌝ ∗ memRegion b (c.toNat - b.toNat)) :
    P ∗ Q ⊢ ⌜a.toNat ≤ c.toNat⌝ ∗ memRegion a (c.toNat - a.toNat) := by
  refine entails_trans (sepConj_mono hP hQ) ?_
  rw [sepConj_assoc]
  refine pure_elim fun h1 => ?_
  rw [sepConj_pure_left_comm]
  refine pure_elim fun h2 => ?_
  exact entails_trans (mseq h1 h2) (pure_intro (Nat.le_trans h1 h2))

/-- A piece of `n` owned bytes at `a`, ending at `b = a + n`, as a span. -/
theorem sone {P : SepProp} {a b : BitVec 64} {n : Nat} (hP : P ⊢ memRegion a n)
    (hb : b.toNat = a.toNat + n) :
    P ⊢ ⌜a.toNat ≤ b.toNat⌝ ∗ memRegion a (b.toNat - a.toNat) := by
  rw [show b.toNat - a.toNat = n by omega]
  exact entails_trans hP (pure_intro (by omega))

/-- Owned bytes between two ordered addresses, as a span. -/
theorem smem {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    memRegion a (b.toNat - a.toNat) ⊢ ⌜a.toNat ≤ b.toNat⌝ ∗ memRegion a (b.toNat - a.toNat) :=
  pure_intro h

/-- An owned span is a room span. -/
theorem fill_of {P : SepProp} {a b : BitVec 64}
    (h : P ⊢ ⌜a.toNat ≤ b.toNat⌝ ∗ memRegion a (b.toNat - a.toNat)) :
    P ⊢ RoomBytes a (b.toNat - a.toNat) :=
  entails_trans h (pure_elim fun _ => memRegion_entails_roomBytes _ _)

/-- `⌜False⌝` entails anything. -/
theorem false_ent {Q : SepProp} : ⌜False⌝ ⊢ Q := Entails.pure_left_only fun h => h.elim

/-- A pure fact out of the second factor. -/
theorem pull1 {A D : SepProp} {φ : Prop} : A ∗ (⌜φ⌝ ∗ D) ⊢ ⌜φ⌝ ∗ (A ∗ D) :=
  Entails.of_eq (sepConj_pure_left_comm A φ D)

/-- A pure fact out of the fourth factor. -/
theorem pull3 {A B C D : SepProp} {φ : Prop} : A ∗ (B ∗ (C ∗ (⌜φ⌝ ∗ D))) ⊢ ⌜φ⌝ ∗ (A ∗ (B ∗ (C ∗ D))) := by
  rw [sepConj_pure_left_comm C φ D, sepConj_pure_left_comm B φ, sepConj_pure_left_comm A φ]
  exact entails_refl _

/-- Two neighbours grouped. -/
theorem grp {R W X : SepProp} : R ∗ (W ∗ X) ⊢ (R ∗ W) ∗ X :=
  Entails.of_eq (sepConj_assoc R W X).symm

/-- The last two of three exchanged. -/
theorem rearr {A R W : SepProp} : (A ∗ R) ∗ W ⊢ (A ∗ W) ∗ R := by
  rw [sepConj_assoc A R W, sepConj_comm R W, ← sepConj_assoc A W R]
  exact entails_refl _

/-! ## Words and u32 lists -/

/-- An owned word list is the owned bytes it occupies. -/
theorem ws64_owned : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | w :: ws, a, h => by
    simp only [List.length_cons] at h ⊢
    rw [pointsToWords64_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length from by omega,
      memRegion_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion a w) (ws64_owned ws (a + BitVec.ofNat 64 8) (by omega))

/-- An owned u32 list is the owned bytes it occupies. -/
theorem ib_owned (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList a vs ⊢ memRegion a (4 * vs.length) :=
  Dread.SlotsProof.words32_region a vs h

/-! ## The CTS record and what `ib_target_major_of` left -/

/-- A CTS record (`Nest.CtsOut`) is the owned span `[rt, rt')`. -/
theorem ctsOut_span (Loc : BitVec 64 → List Handle → Prop) (rt rt' c : BitVec 64) (cs : List (CValH × Nat)) :
    Nest.CtsOut Loc rt rt' c cs ⊢ ⌜rt.toNat ≤ rt'.toNat⌝ ∗ memRegion rt (rt'.toNat - rt.toNat) := by
  unfold Nest.CtsOut
  refine sepExists_elim fun cw => pure_elim fun ⟨_, _, h1, h2⟩ => ?_
  have ht := rt'.isLt
  have he : (c + BitVec.ofNat 64 (8 + 8 * cw.length)).toNat = c.toNat + (8 + 8 * cw.length) :=
    Dread.SlotsProof.ofNat_toNat_add (by omega)
  have hl : (BitVec.ofNat 64 cs.length :: cw).length = cw.length + 1 := rfl
  exact sseq (smem h1) (sseq (sone (ws64_owned _ c (by omega))
      (b := c + BitVec.ofNat 64 (8 + 8 * cw.length)) (by omega))
    (sone (entails_refl _) (b := rt') (by omega)))

/-- What `ib_target_major_of` left after its TMAJ (`MajRest`) is the owned span `[r, rt')`. -/
theorem majRest_span (a : G4T.IbTargetMajorOf.Args) (v : TargetMajor) (tm : List (BitVec 64)) (r rt' : BitVec 64) :
    G4T.IbTargetMajorOf.MajRest a v tm r rt' ⊢ ⌜r.toNat ≤ rt'.toNat⌝ ∗ memRegion r (rt'.toNat - r.toNat) := by
  unfold G4T.IbTargetMajorOf.MajRest
  split
  · refine Entails.pure_left_only fun ⟨h, _⟩ => ?_
    subst h
    rw [Nat.sub_self, memRegion_zero]
    exact pure_intro (Nat.le_refl _)
  · refine sepExists_elim fun avs => sepExists_elim fun c => pure_elim fun ⟨_, _, _, hrc⟩ => ?_
    have hc := c.isLt
    have he : (r + BitVec.ofNat 64 (4 * avs.length)).toNat = r.toNat + 4 * avs.length :=
      Dread.SlotsProof.ofNat_toNat_add (by omega)
    exact sseq (sone (ib_owned r avs (by omega)) (b := r + BitVec.ofNat 64 (4 * avs.length)) he)
      (ctsOut_span _ _ _ _ _)

/-- `ib_class_majors`' segments are the owned span `[r, r')`, and their TMAJs are 8 words each. -/
theorem majSegs_span (x : G4.P4.MjA) : ∀ (vs : List TargetMajor) (tms : List (List (BitVec 64))) (r r' : BitVec 64),
    G4.P4.majSegs x vs tms r r' ⊢
      ⌜tms.flatten.length = 8 * tms.length⌝ ∗ (⌜r.toNat ≤ r'.toNat⌝ ∗ memRegion r (r'.toNat - r.toNat))
  | [], [], r, r' => by
    simp only [G4.P4.majSegs]
    refine Entails.pure_left_only fun h => ?_
    subst h
    rw [Nat.sub_self, memRegion_zero]
    exact entails_trans (pure_intro (Nat.le_refl _)) (pure_intro (by simp))
  | v :: vs, tm :: tms, r, r' => by
    simp only [G4.P4.majSegs]
    refine sepExists_elim fun q => sepExists_elim fun q2 => pure_elim fun ⟨hok, _, _, _, _, hrq, hqq⟩ => ?_
    have htm : tm.length = 8 := hok.len
    have hq := q.isLt
    have h64 : (r + 64#64).toNat = r.toNat + 64 := Dread.SlotsProof.ofNat_toNat_add (by omega)
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (majSegs_span x vs tms q2 r')))) ?_
    refine entails_trans pull3 ?_
    refine pure_elim fun hfl => ?_
    have hfl' : (tm :: tms).flatten.length = tm.length + tms.flatten.length := by
      simp only [List.flatten_cons, List.length_append]
    have hll : (tm :: tms).length = tms.length + 1 := rfl
    refine entails_trans ?_ (pure_intro (by omega))
    exact sseq (sone (ws64_owned tm r (by omega)) (b := r + 64#64) (by omega))
      (sseq (majRest_span _ v tm (r + 64#64) q) (sseq (smem hqq) (entails_refl _)))
  | [], _ :: _, _, _ => by simp only [G4.P4.majSegs]; exact false_ent
  | _ :: _, [], _, _ => by simp only [G4.P4.majSegs]; exact false_ent

/-- The TMAJ copies at `O` and the segments after them (`r = O + 64 |tms|`) are the owned span `[O, rt')`. -/
theorem tmajs_span (y : G4.P4.MjA) (vs : List TargetMajor) (tms : List (List (BitVec 64))) (O r rt' : BitVec 64)
    (hr : r.toNat = O.toNat + 64 * tms.length) :
    X86WP.Heap.pointsToWords64 O tms.flatten ∗ G4.P4.majSegs y vs tms r rt' ⊢
      ⌜O.toNat ≤ rt'.toNat⌝ ∗ memRegion O (rt'.toNat - O.toNat) := by
  refine entails_trans (sepConj_mono_right (majSegs_span y vs tms r rt')) ?_
  refine entails_trans pull1 ?_
  refine pure_elim fun hfl => ?_
  have hrl := r.isLt
  exact sseq (sone (ws64_owned tms.flatten O (by omega)) (b := r) (by omega)) (entails_refl _)

/-! ## The classes' ds lists -/

/-- The classes' ds lists (`keySegs`) are the owned span `[q, q')`. -/
theorem keySegs_span : ∀ (kw : List (BitVec 64)) (ks : List ClassKey) (q q' : BitVec 64),
    G4.P4.keySegs kw ks q q' ⊢ ⌜q.toNat ≤ q'.toNat⌝ ∗ memRegion q (q'.toNat - q.toNat)
  | [], [], q, q' => by
    simp only [G4.P4.keySegs]
    refine Entails.pure_left_only fun h => ?_
    subst h
    rw [Nat.sub_self, memRegion_zero]
    exact pure_intro (Nat.le_refl _)
  | _ :: a :: _ :: kw, k :: ks, q, q' => by
    simp only [G4.P4.keySegs]
    refine sepExists_elim fun q2 => pure_elim fun ⟨h1, h2, _⟩ => ?_
    have hq2 := q2.isLt
    have hr8 := Dread.SlotsProof.le_round8 (4 * k.ds.length)
    have he : (a + BitVec.ofNat 64 (4 * k.ds.length)).toNat = a.toNat + 4 * k.ds.length :=
      Dread.SlotsProof.ofNat_toNat_add (by omega)
    have hl : (k.ds.map (BitVec.ofNat 32)).length = k.ds.length := by simp
    exact sseq (smem h1) (sseq (sone (ib_owned a _ (by omega)) (b := a + BitVec.ofNat 64 (4 * k.ds.length))
        (by omega))
      (sseq (sone (entails_refl _) (b := q2) (by omega)) (keySegs_span kw ks q2 q')))
  | [], _ :: _, _, _ => by
    first
      | exact false_ent
      | (simp only [G4.P4.keySegs]; exact false_ent)
      | (simp [G4.P4.keySegs]; exact false_ent)
  | [_], [], _, _ => by
    first
      | exact false_ent
      | (simp only [G4.P4.keySegs]; exact false_ent)
      | (simp [G4.P4.keySegs]; exact false_ent)
  | [_], _ :: _, _, _ => by
    first
      | exact false_ent
      | (simp only [G4.P4.keySegs]; exact false_ent)
      | (simp [G4.P4.keySegs]; exact false_ent)
  | [_, _], [], _, _ => by
    first
      | exact false_ent
      | (simp only [G4.P4.keySegs]; exact false_ent)
      | (simp [G4.P4.keySegs]; exact false_ent)
  | [_, _], _ :: _, _, _ => by
    first
      | exact false_ent
      | (simp only [G4.P4.keySegs]; exact false_ent)
      | (simp [G4.P4.keySegs]; exact false_ent)
  | _ :: _ :: _ :: _, [], _, _ => by
    first
      | exact false_ent
      | (simp only [G4.P4.keySegs]; exact false_ent)
      | (simp [G4.P4.keySegs]; exact false_ent)

/-! ## What `ib_class_read` left -/

/-- The payload chunks (`Dread.chunks`) are the owned span `[u, w)`. -/
theorem chunks_span : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (u w : BitVec 64),
    Dread.chunks sls Ps u w ⊢ ⌜u.toNat ≤ w.toNat⌝ ∗ memRegion u (w.toNat - u.toNat)
  | sl :: sls, P :: Ps, u, w => by
    simp only [Dread.chunks]
    refine sepExists_elim fun m => ?_
    exact sseq (Dread.SlotsProof.chunk_region sl u m P) (chunks_span sls Ps m w)
  | [], _, u, w => by simp only [Dread.chunks]; exact entails_refl _
  | _ :: _, [], u, w => by simp only [Dread.chunks]; exact entails_refl _

/-- What `ib_class_read_slots` left (`Dread.SlotsReg`) is the owned span `[A, w)`. -/
theorem slotsReg_span (sls : List ClassSlot) (A M w : BitVec 64) :
    Dread.SlotsReg sls A M w ⊢ ⌜A.toNat ≤ w.toNat⌝ ∗ memRegion A (w.toNat - A.toNat) := by
  unfold Dread.SlotsReg
  refine sepExists_elim fun Ps => pure_elim fun ⟨hPs, hM, hMw, _⟩ => ?_
  have hw := w.isLt
  have hc := Dread.SlotsModel.motPosOf_length_le sls
  have hr8 := Dread.SlotsProof.le_round8 (4 * sls.length)
  have a2 : (M + BitVec.ofNat 64 (4 * (Dread.motPosOf sls).length)).toNat =
      M.toNat + 4 * (Dread.motPosOf sls).length := Dread.SlotsProof.ofNat_toNat_add (by omega)
  have a3 : (M + BitVec.ofNat 64 (round8 (4 * sls.length))).toNat = M.toNat + round8 (4 * sls.length) :=
    Dread.SlotsProof.ofNat_toNat_add (by omega)
  have hl : (G4T.MinorSlot.u32s (Dread.motPosOf sls)).length = (Dread.motPosOf sls).length := by
    simp [G4T.MinorSlot.u32s]
  exact sseq (sone (Dread.SlotsProof.slotArr_region A sls Ps hPs (by omega)) (b := M) (by omega))
    (sseq (sone (Dread.SlotsProof.words32_region M _ (by omega))
        (b := M + BitVec.ofNat 64 (4 * (Dread.motPosOf sls).length)) (by omega))
      (sseq (sone (entails_refl _) (b := M + BitVec.ofNat 64 (round8 (4 * sls.length))) (by omega))
        (chunks_span sls Ps _ w)))

/-- The room part of `readOut` (`some`): the bytes up to the SLOT array, the slots, the classes' u32 list and
the bytes after it are the owned span `[rt, rt')`. -/
theorem readRest_span (rt rt' SA M RC : BitVec 64) (cr : ClassRead)
    (h1 : rt.toNat ≤ SA.toNat) (h2 : RC.toNat + 4 * cr.recCls.length ≤ rt'.toNat) :
    memRegion rt (SA.toNat - rt.toNat) ∗ Dread.SlotsReg cr.slots SA M RC ∗
        IbList RC (G4T.MinorSlot.u32s cr.recCls) ∗
        memRegion (RC + BitVec.ofNat 64 (4 * cr.recCls.length)) (rt'.toNat - RC.toNat - 4 * cr.recCls.length) ⊢
      ⌜rt.toNat ≤ rt'.toNat⌝ ∗ memRegion rt (rt'.toNat - rt.toNat) := by
  have ht := rt'.isLt
  have he : (RC + BitVec.ofNat 64 (4 * cr.recCls.length)).toNat = RC.toNat + 4 * cr.recCls.length :=
    Dread.SlotsProof.ofNat_toNat_add (by omega)
  have hl : (G4T.MinorSlot.u32s cr.recCls).length = cr.recCls.length := by simp [G4T.MinorSlot.u32s]
  exact sseq (smem h1) (sseq (slotsReg_span cr.slots SA M RC)
    (sseq (sone (ib_owned RC _ (by omega)) (b := RC + BitVec.ofNat 64 (4 * cr.recCls.length)) (by omega))
      (sone (entails_refl _) (b := rt') (by omega))))

/-- The RD's first 24 bytes (`RdCells`) and its `RD_MS` word at `o + 24` are the owned span `[o, o + 32)`. -/
theorem rd32_span (o O : BitVec 64) (n m : Nat) (SA RC : BitVec 64) (h : o.toNat + 32 < 2 ^ 64) :
    Dread.RdCells o n m SA RC ∗ ((o + 24#64) ↦₆₄ O) ⊢
      ⌜o.toNat ≤ (o + 32#64).toNat⌝ ∗ memRegion o ((o + 32#64).toNat - o.toNat) := by
  have a4 : (o + 4#64).toNat = o.toNat + 4 := Dread.SlotsProof.ofNat_toNat_add (by omega)
  have a8 : (o + 8#64).toNat = o.toNat + 8 := Dread.SlotsProof.ofNat_toNat_add (by omega)
  have a16 : (o + 16#64).toNat = o.toNat + 16 := Dread.SlotsProof.ofNat_toNat_add (by omega)
  have a24 : (o + 24#64).toNat = o.toNat + 24 := Dread.SlotsProof.ofNat_toNat_add (by omega)
  have a32 : (o + 32#64).toNat = o.toNat + 32 := Dread.SlotsProof.ofNat_toNat_add (by omega)
  unfold Dread.RdCells
  simp only [sepConj_assoc]
  exact sseq (sone (Dread.SlotsProof.pts32_region _ _) (b := o + 4#64) (by omega))
    (sseq (sone (Dread.SlotsProof.pts32_region _ _) (b := o + 8#64) (by omega))
      (sseq (sone (Dread.SlotsProof.pts64_region _ _) (b := o + 16#64) (by omega))
        (sseq (sone (Dread.SlotsProof.pts64_region _ _) (b := o + 24#64) (by omega))
          (sone (Dread.SlotsProof.pts64_region _ _) (b := o + 32#64) (by omega)))))

/-- In `cbcOut`'s use (`readOut RD (some rd) (RD + 32) q1` and the `RD_MS` word): the owned span `[RD, q1)`. -/
theorem readOutRD_span (RD O q1 : BitVec 64) (cr : ClassRead) (h : RD.toNat + 32 ≤ q1.toNat) :
    Dread.readOut RD (some cr) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O) ⊢
      ⌜RD.toNat ≤ q1.toNat⌝ ∗ memRegion RD (q1.toNat - RD.toNat) := by
  have hq := q1.isLt
  simp only [Dread.readOut]
  rw [sepExists_sepConj]
  refine sepExists_elim fun SA => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun M => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun RC => ?_
  rw [sepConj_assoc]
  refine pure_elim fun ⟨h1, h2, _, _⟩ => ?_
  refine entails_trans rearr ?_
  exact sseq (rd32_span RD O _ _ SA RC (by omega)) (readRest_span (RD + 32#64) q1 SA M RC cr h1 h2)

/-! ## The classes' out -/

/-- **The classes' out (`G4.P4.cbcOut`) is the owned span `[rt, rt')`.** -/
theorem cbcOut_span (x : G4.P4.CbA) (v : ClassRead × List TargetMajor) (s : MachineData) (rt rt' : BitVec 64) :
    G4.P4.cbcOut x v s rt rt' ⊢ ⌜rt.toNat ≤ rt'.toNat⌝ ∗ memRegion rt (rt'.toNat - rt.toNat) := by
  unfold G4.P4.cbcOut
  refine sepExists_elim fun RD => sepExists_elim fun q1 => sepExists_elim fun K => sepExists_elim fun q2 =>
    sepExists_elim fun O => sepExists_elim fun keys => sepExists_elim fun kw => sepExists_elim fun tms =>
    sepExists_elim fun E => pure_elim fun ⟨_, _, h1, h2, h3, h4, h5, _, _, _, hk, htl, _, h6⟩ => ?_
  obtain ⟨hkl, _⟩ := hk
  have hrt := rt'.isLt
  have hq2 := q2.isLt
  have hK : (K + BitVec.ofNat 64 (24 * keys.length)).toNat = K.toNat + 24 * keys.length :=
    Dread.SlotsProof.ofNat_toNat_add (by omega)
  have hO : (O + BitVec.ofNat 64 (64 * keys.length)).toNat = O.toNat + 64 * keys.length :=
    Dread.SlotsProof.ofNat_toNat_add (by omega)
  refine entails_trans (sepConj_mono_right grp) ?_
  exact sseq (smem h1) (sseq (readOutRD_span RD O q1 v.1 h2) (sseq (smem h3)
    (sseq (sone (ws64_owned kw K (by omega)) (b := K + BitVec.ofNat 64 (24 * keys.length)) (by omega))
      (sseq (keySegs_span kw keys _ q2) (sseq (smem h5)
        (tmajs_span _ v.2 tms O _ rt' (by omega)))))))

theorem cbcOut_fill (x : G4.P4.CbA) (v : ClassRead × List TargetMajor) (s : MachineData) (rt rt' : BitVec 64) :
    G4.P4.cbcOut x v s rt rt' ⊢ RoomBytes rt (rt'.toNat - rt.toNat) :=
  fill_of (cbcOut_span x v s rt rt')

end ConLecheX86.Prove.F11.G4.CbcFill
