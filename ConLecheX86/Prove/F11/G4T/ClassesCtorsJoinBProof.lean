import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinC
import ConLecheX86.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic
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

/-! ## The code from the JoinB point -/

/-- Items 115-117 of `code`: the JoinB point to the call of `ib_target_ctor_at`. -/
def jbCode : Program := ⸨prog|
  movq %r12, %rdi
  movq 48(%rsp), %rsi
  callq ib_target_ctor_at⸩

set_option maxRecDepth 100000 in
theorem jb_code_split : code = code.take 115 ++ (jbCode ++ code.drop 118) := rfl

theorem jb_infix [XHost] {k : Nat} (hk : XInfixAt code k) : XInfixAt jbCode (k + 115) := by
  rw [jb_code_split] at hk
  have h := infix_append_left (infix_append_right hk)
  have e : (code.take 115).length = 115 := rfl
  rw [e] at h
  exact h

theorem jb_tm8 {M : TargetMajor} {tm : List (BitVec 64)} (h : TmOK M tm) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, tm = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  have hl := h.len
  unfold tmWords at hl
  match tm, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

section
variable [XHost]

theorem jb_ro_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem jb_ro_nfs (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (jb_ro_hs _ _))

theorem jb_ro_nfsCells : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | a :: as, e :: es => by
    show ROPlain (NfsRO a e ∗ nfsCellsRO as es)
    exact (jb_ro_nfs _ _).sepConj (jb_ro_nfsCells as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp

/-- The opened TMAJ piece (its pure atoms taken out, the CS array opened at its words `cw`). -/
def jbPiece (A : BitVec 64) (M : TargetMajor) (tm cw as : List (BitVec 64)) : SepProp :=
  (A ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ (tmCtors tm ↦₆₄ᵣ* cw) ∗
    ((tmNfs tm ↦₆₄ᵣ* as) ∗ nfsCellsRO as M.nfs)

theorem jb_ro_piece (A : BitVec 64) (M : TargetMajor) (tm cw as : List (BitVec 64)) :
    ROPlain (jbPiece A M tm cw as) :=
  (ROPlain.pointsToWords64RO _ _).sepConj ((jb_ro_hs _ _).sepConj ((jb_ro_hs _ _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj
      ((ROPlain.pointsToWords64RO _ _).sepConj (jb_ro_nfsCells _ _)))))

omit [XHost] in
theorem jb_drop3 (cw : List (BitVec 64)) (i : Nat) (h : 3 * i + 3 ≤ cw.length) :
    cw.drop (3 * i) = cw.getD (3 * i) 0#64 :: cw.getD (3 * i + 1) 0#64 :: cw.getD (3 * i + 2) 0#64 ::
      cw.drop (3 * i + 3) := by
  have hd : cw.drop (3 * i) = cw[3 * i] :: cw.drop (3 * i + 1) := List.drop_eq_getElem_cons (by omega)
  have hd1 : cw.drop (3 * i + 1) = cw[3 * i + 1] :: cw.drop (3 * i + 2) := List.drop_eq_getElem_cons (by omega)
  have hd2 : cw.drop (3 * i + 2) = cw[3 * i + 2] :: cw.drop (3 * i + 3) := List.drop_eq_getElem_cons (by omega)
  have g0 : cw.getD (3 * i) 0#64 = cw[3 * i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have g1 : cw.getD (3 * i + 1) 0#64 = cw[3 * i + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have g2 : cw.getD (3 * i + 2) 0#64 = cw[3 * i + 2] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [hd, hd1, hd2, g0, g1, g2]

/-- **The CS entry `j`'s three words and its LPS list** out of a CS array (the rest any bytes). -/
theorem jb_cs_entry (C : BitVec 64) (cw : List (BitVec 64)) (cs : List (CValH × Nat)) (j : Nat)
    (hl : cw.length = 3 * cs.length) (hj : j < cs.length) :
    (C ↦₆₄ᵣ* cw) ⊢
      ((C + BitVec.ofNat 64 (24 * j)) ↦₆₄ᵣ*
          [cw.getD (3 * j) 0#64, cw.getD (3 * j + 1) 0#64, cw.getD (3 * j + 2) 0#64]) ∗ anyHeap := by
  have h3 : 3 * j + 3 ≤ cw.length := by omega
  have ec : ∀ (a b c : BitVec 64) (l : List (BitVec 64)), a :: b :: c :: l = [a, b, c] ++ l := fun _ _ _ _ => rfl
  rw [wordsRO_split C cw (3 * j), List.length_take, Nat.min_eq_left (by omega), show 8 * (3 * j) = 24 * j by omega,
    jb_drop3 cw j h3, ec, WordList.wordsRO_append]
  have e : ∀ A1 X1 A2 : SepProp, (A1 ∗ (X1 ∗ A2)) = X1 ∗ (A1 ∗ A2) := by intros; ac_rfl
  rw [e]; exact sepConj_mono_right (entails_anyHeap _)

/-- The CS entry `j` as a one-entry CS array. -/
theorem jb_cs_close1 {C : BitVec 64} {cw : List (BitVec 64)} {cs : List (CValH × Nat)} {j : Nat}
    {Loc : BitVec 64 → List Handle → Prop}
    (hrep : CsRep cs cw) (hloc : CsLps Loc cs cw) (hrd : RdOK C (8 * cw.length)) (hj : j < cs.length) :
    ((C + BitVec.ofNat 64 (24 * j)) ↦₆₄ᵣ*
          [cw.getD (3 * j) 0#64, cw.getD (3 * j + 1) 0#64, cw.getD (3 * j + 2) 0#64]) ⊢
      CsRO (C + BitVec.ofNat 64 (24 * j)) [cs[j]] Loc := by
  unfold CsRO
  refine entails_trans ?_ (sepExists_intro [cw.getD (3 * j) 0#64, cw.getD (3 * j + 1) 0#64, cw.getD (3 * j + 2) 0#64])
  have hr : CsRep [cs[j]] [cw.getD (3 * j) 0#64, cw.getD (3 * j + 1) 0#64, cw.getD (3 * j + 2) 0#64] := by
    refine ⟨rfl, fun j' hj' => ?_⟩
    have e : j' = 0 := by simp at hj'; omega
    subst e
    exact hrep.2 j hj
  have hd : RdOK (C + BitVec.ofNat 64 (24 * j)) (8 * 3) := by
    refine hrd.within ?_
    have e : (C + BitVec.ofNat 64 (24 * j) - C).toNat = 24 * j % 2 ^ 64 := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    rw [e, hrep.1]
    have := Nat.mod_le (24 * j) (2 ^ 64)
    omega
  have hl1 : CsLps Loc [cs[j]] [cw.getD (3 * j) 0#64, cw.getD (3 * j + 1) 0#64, cw.getD (3 * j + 2) 0#64] := by
    intro j' hj'
    have e : j' = 0 := by simp at hj'; omega
    subst e
    exact hloc j hj
  rw [pure_sepConj_of_true ⟨hr, hl1, hd⟩]
  exact entails_refl _

/-- The piece closes into the TMAJ. -/
theorem jb_close_tmaj {A : BitVec 64} {M : TargetMajor} {tm cw as : List (BitVec 64)} (htm : TmOK M tm)
    (hrA : RdOK A 64) (hcs : CsRep M.ctors cw) (hcr : RdOK (tmCtors tm) (8 * cw.length))
    (hal : as.length = M.nfs.length) (har : RdOK (tmNfs tm) (8 * as.length)) :
    jbPiece A M tm cw as ⊢ TmajRO A M := by
  unfold jbPiece TmajRO TmajROw CsRO NfsTblRO
  refine entails_trans ?_ (sepExists_intro tm)
  rw [pure_sepConj_of_true ⟨htm, hrA⟩]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono ?_ ?_)))
  · refine entails_trans ?_ (sepExists_intro cw)
    rw [pure_sepConj_of_true ⟨hcs, fun _ _ => trivial, hcr⟩]
    exact entails_refl _
  · refine entails_trans ?_ (sepExists_intro as)
    rw [pure_sepConj_of_true ⟨hal, har⟩]
    exact entails_refl _

/-- **What `ib_target_ctor_at` is lent**: the TMAJ and the CS entry `j`, out of the piece (the rest any bytes). -/
theorem jb_pieceX {A : BitVec 64} {M : TargetMajor} {tm cw as : List (BitVec 64)} {j : Nat}
    {Loc : BitVec 64 → List Handle → Prop} (htm : TmOK M tm)
    (hrA : RdOK A 64) (hcs : CsRep M.ctors cw) (hloc : CsLps Loc M.ctors cw) (hcr : RdOK (tmCtors tm) (8 * cw.length))
    (hal : as.length = M.nfs.length) (har : RdOK (tmNfs tm) (8 * as.length)) (hj : j < M.ctors.length) :
    jbPiece A M tm cw as ⊢
      (TmajRO A M ∗ CsRO (tmCtors tm + BitVec.ofNat 64 (24 * j)) [M.ctors[j]] Loc) ∗ anyHeap := by
  have hdup : jbPiece A M tm cw as ⊢ jbPiece A M tm cw as ∗ (tmCtors tm ↦₆₄ᵣ* cw) := by
    unfold jbPiece
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Lend.dup (ROPlain.pointsToWords64RO _ _)))))) ?_
    have e : ∀ W H1 H2 CS N : SepProp, (W ∗ H1 ∗ H2 ∗ (CS ∗ CS) ∗ N) = (W ∗ H1 ∗ H2 ∗ CS ∗ N) ∗ CS := by
      intros; ac_rfl
    rw [e]
    exact entails_refl _
  refine entails_trans hdup ?_
  refine entails_trans (sepConj_mono (jb_close_tmaj htm hrA hcs hcr hal har)
    (entails_trans (jb_cs_entry _ cw M.ctors j hcs.1 hj) (sepConj_mono_left (jb_cs_close1 hcs hloc hcr hj)))) ?_
  rw [sepConj_assoc]
  exact entails_refl _

/-- The piece closes back into `CcCellsOpen`'s TMAJ part. -/
theorem jb_piece_close {A : BitVec 64} {M : TargetMajor} {tm cw as : List (BitVec 64)}
    {Loc : BitVec 64 → List Handle → Prop} (htm : TmOK M tm)
    (hrA : RdOK A 64) (hcs : CsRep M.ctors cw) (hloc : CsLps Loc M.ctors cw) (hcr : RdOK (tmCtors tm) (8 * cw.length))
    (hal : as.length = M.nfs.length) (har : RdOK (tmNfs tm) (8 * as.length)) :
    jbPiece A M tm cw as ⊢ ⌜TmOK M tm ∧ RdOK A 64⌝ ∗ (A ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ∗
      HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors Loc ∗
      (⌜as.length = M.nfs.length ∧ RdOK (tmNfs tm) (8 * as.length)⌝ ∗ (tmNfs tm ↦₆₄ᵣ* as) ∗ nfsCellsRO as M.nfs) := by
  unfold jbPiece CsRO
  rw [pure_sepConj_of_true ⟨htm, hrA⟩, pure_sepConj_of_true ⟨hal, har⟩]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_)))
  refine entails_trans ?_ (sepExists_intro cw)
  rw [pure_sepConj_of_true ⟨hcs, hloc, hcr⟩]
  exact entails_refl _

theorem jb_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem jb_open_cs {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {C : BitVec 64} {cs : List (CValH × Nat)} {Loc : BitVec 64 → List Handle → Prop}
    (hP : P ⊢ CsRO C cs Loc ∗ F)
    (h : ∀ cw, CsRep cs cw → CsLps Loc cs cw → RdOK C (8 * cw.length) →
      wpS p Q E s (SepProp.Satisfies ((C ↦₆₄ᵣ* cw) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := SepProp.Satisfies.mono hP hm
  simp only [CsRO, sepExists_sepConj] at h1
  obtain ⟨hh, ⟨cw, hx⟩, hk⟩ := h1
  dsimp only at hx
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h cw hx.1.1 hx.1.2.1 hx.1.2.2 m ⟨hh, hx.2, hk⟩

theorem jb_addX {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A F X : SepProp} (hP : P ⊢ A ∗ F) (hA : ROPlain A) (hX : A ⊢ X ∗ anyHeap)
    (h : wpS p Q E s (SepProp.Satisfies (X ∗ (A ∗ F)))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := SepProp.Satisfies.mono (entails_trans hP (sepConj_mono_left
    (entails_trans (Lend.dup hA) (sepConj_mono_left hX)))) hm
  rw [sepConj_assoc, sepConj_assoc] at h1
  exact h m (SepProp.Satisfies.drop_mid h1)

end

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.G4T.ClassesCtors
