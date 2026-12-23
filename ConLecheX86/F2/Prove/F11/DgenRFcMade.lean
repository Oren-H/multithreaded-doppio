import ConLecheX86.F2.Prove.F11.DgenRFcP0
import ConLecheX86.F2.Prove.F11.DgenMade
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.DgenRMcCc
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RFc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen ConLecheX86.Prove.F11.Dgen.RFc

open_if_ns ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen ConLecheX86.F2.Prove.F11.G4.P3

variable [XHost] (T : TierI)
variable {tas : List (BitVec 64)} {tbl : List NestCtorNf}

/-! ## Small lemmas -/

omit [XHost] in
theorem addOf (x : BitVec 64) (k m : Nat) :
    x + BitVec.ofNat 64 k + BitVec.ofNat 64 m = x + BitVec.ofNat 64 (k + m) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- A pure fact of a left side, taken out (the factor found by `xent`, the rest left). -/
theorem take_pure {P R Q : SepProp} {φ : Prop} (hP : P ⊢ ⌜φ⌝ ∗ R) (k : φ → R ⊢ Q) : P ⊢ Q :=
  SepProp.entails_trans hP (pure_elim k)

omit [XHost] in
/-- An owned region split at its first 4 bytes from `b + 4 j`. -/
theorem mr_split4 (b : BitVec 64) (j L : Nat) (h : 4 * j + 4 ≤ L) (hL : L < 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (4 * j)) (L - 4 * j) =
      memRegion (b + BitVec.ofNat 64 (4 * j)) 4 ∗
        memRegion (b + BitVec.ofNat 64 (4 * (j + 1))) (L - 4 * (j + 1)) := by
  have e : b + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 = b + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [addOf, show 4 * j + 4 = 4 * (j + 1) by omega]
  rw [show L - 4 * j = 4 + (L - 4 * (j + 1)) by omega,
    memRegion_split (b + BitVec.ofNat 64 (4 * j)) 4 (L - 4 * (j + 1)) (by omega), e]

omit [XHost] in
/-- Two owned regions that meet at `r` are one. -/
theorem mr_join (b r r' : BitVec 64) (c : Nat) (hc : b.toNat = c) (hb : c ≤ r.toNat) (hr : r.toNat ≤ r'.toNat) :
    memRegion b (r.toNat - c) ∗ memRegion r (r'.toNat - r.toNat) = memRegion b (r'.toNat - c) := by
  have e : b + BitVec.ofNat 64 (r.toNat - c) = r := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have := r'.isLt
  rw [show r'.toNat - c = (r.toNat - c) + (r'.toNat - r.toNat) by omega,
    memRegion_split b (r.toNat - c) (r'.toNat - r.toNat) (by omega), e]

theorem msMade_nil (A q : BitVec 64) (n : Nat) (msw : List (List (BitVec 64))) : msMadeR tas tbl A q n [] msw = emp := by
  cases msw <;> rfl

theorem msMade_cons (A q : BitVec 64) (n : Nat) (M : TargetMajor) (ms : List TargetMajor) (tm0 : List (BitVec 64))
    (msw : List (List (BitVec 64))) :
    msMadeR tas tbl A q n (M :: ms) (tm0 :: msw) =
      TmajMadeR A M tm0 q n tas tbl ∗ msMadeR tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw := rfl

/-- MS' split at class `j`, its input words there. -/
theorem msMade_split_some (n : Nat) : ∀ (j : Nat) (A q : BitVec 64) (ms : List TargetMajor)
    (msw : List (List (BitVec 64))) (M : TargetMajor) (tm0 : List (BitVec 64)),
    ms[j]? = some M → msw[j]? = some tm0 →
    msMadeR tas tbl A q n ms msw = msMadeR tas tbl A q n (ms.take j) (msw.take j) ∗
      (TmajMadeR (A + BitVec.ofNat 64 (64 * j)) M tm0 (q + BitVec.ofNat 64 (8 * n * j)) n tas tbl ∗
        msMadeR tas tbl (A + BitVec.ofNat 64 (64 * (j + 1))) (q + BitVec.ofNat 64 (8 * n * (j + 1))) n (ms.drop (j + 1))
          (msw.drop (j + 1)))
  | _, _, _, [], _, _, _, h, _ => by simp at h
  | _, _, _, _ :: _, [], _, _, _, h' => by simp at h'
  | 0, A, q, M0 :: ms, w0 :: msw, M, tm0, h, h' => by
    have hM : M0 = M := by simpa using h
    have hw : w0 = tm0 := by simpa using h'
    subst hM hw
    have e1 : A + BitVec.ofNat 64 (64 * 0) = A := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
      exact Nat.mod_eq_of_lt A.isLt
    have e2 : q + BitVec.ofNat 64 (8 * n * 0) = q := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
      exact Nat.mod_eq_of_lt q.isLt
    have e3 : BitVec.ofNat 64 (64 * (0 + 1)) = 64#64 := rfl
    have e4 : 8 * n * (0 + 1) = 8 * n := by omega
    rw [List.take_zero, List.take_zero, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, List.drop_zero,
      msMade_cons, msMade_nil, emp_sepConj, e1, e2, e3, e4]
  | j + 1, A, q, M0 :: ms, w0 :: msw, M, tm0, h, h' => by
    have h1 : ms[j]? = some M := by simpa using h
    have h1' : msw[j]? = some tm0 := by simpa using h'
    rw [List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons, msMade_cons,
      msMade_cons, msMade_split_some n j (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) ms msw M tm0 h1 h1', sepConj_assoc,
      addOf, addOf, addOf, addOf,
      show 64 + 64 * j = 64 * (j + 1) by omega, show 64 + 64 * (j + 1) = 64 * (j + 1 + 1) by omega,
      show 8 * n + 8 * n * j = 8 * n * (j + 1) by have := Nat.mul_add (8 * n) j 1; omega,
      show 8 * n + 8 * n * (j + 1) = 8 * n * (j + 1 + 1) by have := Nat.mul_add (8 * n) (j + 1) 1; omega]

omit [XHost] in
theorem getD_some {α : Type} (l : List α) (j : Nat) (d : α) (h : j < l.length) : l[j]? = some (l.getD j d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ## Read-only views are plain (held twice at a lending call) -/

theorem roPlain_HsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) := by
  unfold HsRO
  exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem roPlain_CsRO (C : BitVec 64) (cs) (Loc) : ROPlain (CsRO C cs Loc) := by
  unfold CsRO
  exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem roPlain_NfsRO (a : BitVec 64) (e) : ROPlain (NfsRO a e) := by
  unfold NfsRO
  exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_HsRO _ _))

theorem roPlain_nfsCellsRO : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, e :: es => (roPlain_NfsRO a e).sepConj (roPlain_nfsCellsRO as es)

/-! ## The pieces of `madeC .fc` at a round -/

/-- The witnesses of a round: the CCTL addresses `ca`, formerTysC's first `j` u32s `us`, the TMAJ words
`tm` of class `j` and its NFS address words `nf`. -/
structure FcZ where
  ca : List (BitVec 64)
  us : List (BitVec 32)
  tm : List (BitVec 64)
  nf : List (BitVec 64)

/-- The TMAJ's owned cells: its words and its NFS address words. -/
def zOwn (A : BitVec 64) (z : FcZ) : SepProp := (A ↦₆₄* z.tm) ∗ (tmNfs z.tm ↦₆₄* z.nf)

/-- The same read-only (what the callee is lent). -/
def zLent (A : BitVec 64) (z : FcZ) : SepProp := (A ↦₆₄ᵣ* z.tm) ∗ (tmNfs z.tm ↦₆₄ᵣ* z.nf)

/-- The TMAJ's read-only rest: its fields, the two access facts `TmajRO` asks, the inner lists, the NFS cells. -/
def zRO (A : BitVec 64) (M : TargetMajor) (z : FcZ) : SepProp :=
  ⌜TmOK M z.tm ∧ RdOK A 64 ∧ z.nf.length = M.nfs.length ∧ RdOK (tmNfs z.tm) (8 * z.nf.length)⌝ ∗
    (HsRO (tmDs z.tm) M.ds ∗ (HsRO (tmPfvs z.tm) M.pfvs ∗ (CsRO (tmCtors z.tm) M.ctors ∗ nfsCellsRO z.nf M.nfs)))

/-- The pure facts of the rest (ccMade's, msPart's, fcPart's at `j`, the class's NFS words' place). -/
def zFacts (a : IArgs T GA) (g : G T) (M : TargetMajor) (z : FcZ) : Prop :=
  (z.ca.length = g.ctors.length ∧ RdOK (slotW T g 6) (8 * z.ca.length) ∧ ∀ c ∈ z.ca, RdOK c 8) ∧
  (msEnd T a g < 2 ^ 64 ∧ WrOK (slotW T g 5) (msEnd T a g - (slotW T g 5).toNat) ∧
    ∀ M' ∈ g.ms2, M'.nfs.length ≤ a.a.tbl.length) ∧
  (z.us.length = g.j ∧ g.ftc.length = g.j ∧ z.us.map BitVec.toNat = g.ftc ∧ g.j ≤ nCls T a ∧
    (slotW T g 7).toNat + round8 (4 * nCls T a) ≤ g.rt.toNat ∧ WrOK (slotW T g 7) (4 * nCls T a)) ∧
  (tmNfs z.tm).toNat = (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a) +
    BitVec.ofNat 64 (8 * a.a.tbl.length * g.j)).toNat + 8 * (a.a.tbl.length - M.nfs.length) ∧
  List.Sublist (z.nf.zip M.nfs) (a.a.as.zip a.a.tbl)

/-- The cells of the rest: CTORS and the CCTL count words, formerTys, MS' before and after class `j`, class `j`'s
unused NFS bytes, `ib_classes_ctors`' records, formerTysC's first `j` cells, its block after cell `j`, the bytes
after it. -/
def zCells (a : IArgs T GA) (g : G T) (M : TargetMajor) (z : FcZ) : SepProp :=
  ∃∗ msw : List (List (BitVec 64)), ⌜MsLink T a g.ms2 msw ∧ TmKept (msw.getD g.j []) z.tm⌝ ∗
  ((slotW T g 6 ↦₆₄* z.ca) ∗ (ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs z.ca g.ctors ∗ (ftPart T a g (kM T a) (slotW T g 5) ∗
    (msMadeR a.a.as a.a.tbl (slotW T g 5) (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length
      (g.ms2.take g.j)
      (msw.take g.j) ∗
    (memRegion (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a) + BitVec.ofNat 64 (8 * a.a.tbl.length * g.j))
        (8 * (a.a.tbl.length - M.nfs.length)) ∗
    (msMadeR a.a.as a.a.tbl (slotW T g 5 + BitVec.ofNat 64 (64 * (g.j + 1)))
        (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a) + BitVec.ofNat 64 (8 * a.a.tbl.length * (g.j + 1)))
        a.a.tbl.length (g.ms2.drop (g.j + 1)) (msw.drop (g.j + 1)) ∗
    (ctRest T a g (slotW T g 7) z.ca ∗ (X86WP.Heap.pointsToWords32 (slotW T g 7) z.us ∗
    (memRegion (slotW T g 7 + BitVec.ofNat 64 (4 * (g.j + 1))) (round8 (4 * nCls T a) - 4 * (g.j + 1)) ∗
      memRegion (slotW T g 7 + BitVec.ofNat 64 (round8 (4 * nCls T a)))
        (g.rt.toNat - ((slotW T g 7).toNat + round8 (4 * nCls T a))))))))))))

omit [XHost] in
theorem zLends (A : BitVec 64) (z : FcZ) : Lends (zOwn A z) (zLent A z) :=
  Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.pointsToWords64 _ _)

theorem zRO_plain (A : BitVec 64) (M : TargetMajor) (z : FcZ) : ROPlain (zRO A M z) :=
  (ROPlain.pure _).sepConj ((roPlain_HsRO _ _).sepConj ((roPlain_HsRO _ _).sepConj
    ((roPlain_CsRO _ _ _).sepConj (roPlain_nfsCellsRO _ _))))

/-- **The callee's TMAJ**: the lent cells beside the read-only rest. -/
theorem lent_tmaj (A : BitVec 64) (M : TargetMajor) (z : FcZ) : zLent A z ∗ zRO A M z ⊢ TmajRO A M := by
  unfold zLent zRO TmajRO TmajROw NfsTblRO
  rw [sepConj_pure_left_comm]
  refine pure_elim fun hf => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine SepProp.entails_trans ?_ (sepExists_intro z.tm)
  simp only [sepConj_sepExists]
  refine SepProp.entails_trans ?_ (sepExists_intro z.nf)
  rw [pure_sepConj_of_true, pure_sepConj_of_true]
  · xent
  all_goals first | exact ⟨h1, h2⟩ | exact ⟨h3, h4⟩

/-! ## The round -/

/-- The right side of the round's opening (a definition, so that the rewriting of the left side leaves it). -/
def FrontR (a : IArgs T GA) (g : G T) (M : TargetMajor) : SepProp :=
  ⌜WrOK (ftA T g) 4⌝ ∗ ∃∗ z : FcZ, (zOwn (tmA T g) z ∗ zRO (tmA T g) M z) ∗ memRegion (ftA T g) 4 ∗
    (⌜zFacts T a g M z⌝ ∗ zCells T a g M z)

/-- **The opening of `madeC .fc` at a round.** -/
theorem front (a : IArgs T GA) (g : G T) (M : TargetMajor) (hj : g.j < nCls T a)
    (hM : g.ms2[g.j]? = some M) : madeC T .fc a g ⊢ FrontR T a g M := by
  show ccMade T a g (callsPart T a g (slotW T g 7)) ∗ fcPart T a g g.j ⊢ _
  unfold ccMade fcPart
  rw [sepExists_sepConj]
  refine sepExists_elim fun ca => ?_
  rw [sepConj_sepExists]
  refine sepExists_elim fun us => ?_
  refine take_pure (by xent) fun hcc => ?_
  refine take_pure (by xent) fun hfc => ?_
  obtain ⟨hcal, hca6, hcac⟩ := hcc
  obtain ⟨husl, hftl, humap, hjN, h7rt, hw7⟩ := hfc
  unfold callsPart msPart
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun msw => ?_
  refine take_pure (φ := MsLink T a g.ms2 msw) (by xent) fun hlk => ?_
  have hwl : g.j < msw.length := by rw [hlk.1]; exact hj
  rw [msMade_split_some a.a.tbl.length g.j (slotW T g 5) (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a)) g.ms2 msw
    M (msw.getD g.j []) hM (getD_some msw g.j [] hwl)]
  refine take_pure (by xent) fun hms => ?_
  obtain ⟨hme, hw5, hnfs⟩ := hms
  have hnf : M.nfs.length ≤ a.a.tbl.length := hnfs M (List.mem_of_getElem? hM)
  unfold TmajMadeR NfsMadeR
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun tm => sepExists_elim fun nf => ?_
  refine take_pure (by xent) fun htm => ?_
  refine take_pure (by xent) fun hnfp => ?_
  obtain ⟨hTn, hnfl, hsub⟩ := hnfp
  have hgr := g.rt.isLt
  have hjN1 : g.j + 1 ≤ nCls T a := hj
  have h1 : 8 * a.a.tbl.length * (g.j + 1) ≤ 8 * a.a.tbl.length * nCls T a := Nat.mul_le_mul_left _ hjN1
  have h2 := Nat.mul_add (8 * a.a.tbl.length) g.j 1
  have hme' := hme
  unfold msEnd at hme'
  have hq : (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a) + BitVec.ofNat 64 (8 * a.a.tbl.length * g.j)).toNat =
      (slotW T g 5).toNat + 64 * nCls T a + 8 * a.a.tbl.length * g.j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hWft : WrOK (ftA T g) 4 := hw7.sub (4 * g.j) 4 (by omega)
  have hRA : RdOK (tmA T g) 64 := RdOK.of_wr (hw5.sub (64 * g.j) 64 (by unfold msEnd; omega))
  have hRN : RdOK (tmNfs tm) (8 * nf.length) := by
    refine RdOK.within_wr hw5 ?_
    have := (tmNfs tm).isLt
    have := (slotW T g 5).isLt
    have hTn' := hTn
    rw [hq] at hTn'
    rw [BitVec.toNat_sub]
    unfold msEnd
    omega
  have h4 : 4 * g.j + 4 ≤ round8 (4 * nCls T a) := by unfold round8; omega
  rw [mr_split4 (slotW T g 7) g.j (round8 (4 * nCls T a)) h4 (by omega)]
  have hf : zFacts T a g M ⟨ca, us, tm, nf⟩ :=
    ⟨⟨hcal, hca6, hcac⟩, ⟨hme, hw5, hnfs⟩, ⟨husl, hftl, humap, hjN, h7rt, hw7⟩, hTn, hsub⟩
  unfold FrontR
  rw [pure_sepConj_of_true hWft]
  refine SepProp.entails_trans ?_ (sepExists_intro (⟨ca, us, tm, nf⟩ : FcZ))
  rw [pure_sepConj_of_true hf]
  unfold zOwn zRO zCells
  dsimp only
  simp only [sepConj_sepExists]
  refine SepProp.entails_trans ?_ (sepExists_intro msw)
  rw [pure_sepConj_of_true, pure_sepConj_of_true]
  · xent
  all_goals first | exact ⟨hlk, htm.2⟩ | exact ⟨htm.1, hRA, hnfl, hRN⟩

theorem madeC_fc_gStep (a : IArgs T GA) (g : G T) (v σ' x' φ' rt') :
    madeC T .fc a (gStep T g v σ' x' φ' rt') =
      ccMade T a g (callsPart T a g (slotW T g 7)) ∗ fcPart T a (gStep T g v σ' x' φ' rt') (g.j + 1) := rfl

theorem fcPart_gStep (a : IArgs T GA) (g : G T) (v σ' x' φ' rt') (n : Nat) :
    fcPart T a (gStep T g v σ' x' φ' rt') n = ∃∗ us : List (BitVec 32),
      ⌜us.length = n ∧ (g.ftc ++ [v]).length = n ∧ us.map BitVec.toNat = g.ftc ++ [v] ∧ n ≤ nCls T a ∧
        (slotW T g 7).toNat + round8 (4 * nCls T a) ≤ rt'.toNat ∧ WrOK (slotW T g 7) (4 * nCls T a)⌝ ∗
      X86WP.Heap.pointsToWords32 (slotW T g 7) us ∗
      memRegion (slotW T g 7 + BitVec.ofNat 64 (4 * n)) (round8 (4 * nCls T a) - 4 * n) ∗
      memRegion (slotW T g 7 + BitVec.ofNat 64 (round8 (4 * nCls T a)))
        (rt'.toNat - ((slotW T g 7).toNat + round8 (4 * nCls T a))) := rfl

/-- **The closing of a round**: the pieces with cell `j` holding the handle and the callee's new bytes are
`madeC .fc` at the next ghost. -/
theorem back (a : IArgs T GA) (g : G T) (M : TargetMajor) (hj : g.j < nCls T a) (hM : g.ms2[g.j]? = some M)
    (z : FcZ) (v : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hrt : g.rt.toNat ≤ rt'.toNat) (hv : v < 2 ^ 32) :
    ((zOwn (tmA T g) z ∗ zRO (tmA T g) M z) ∗ (ftA T g ↦₃₂ BitVec.ofNat 32 v) ∗
      (⌜zFacts T a g M z⌝ ∗ zCells T a g M z)) ∗ memRegion g.rt (rt'.toNat - g.rt.toNat) ⊢
      madeC T .fc a (gStep T g v σ' x' φ' rt') := by
  unfold zOwn zRO zCells
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun msw => ?_
  refine take_pure (φ := MsLink T a g.ms2 msw ∧ TmKept (msw.getD g.j []) z.tm) (by xent) fun hkw => ?_
  obtain ⟨hlk, hkept⟩ := hkw
  have hwl : g.j < msw.length := by rw [hlk.1]; exact hj
  refine take_pure (by xent) fun hro => ?_
  obtain ⟨htm, -, hnfl, -⟩ := hro
  refine take_pure (by xent) fun hf => ?_
  obtain ⟨hcc, hms, ⟨husl, hftl, humap, -, h7rt, hw7⟩, hTn, hsub⟩ := hf
  have hgr := g.rt.isLt
  have hFC : (z.us ++ [BitVec.ofNat 32 v]).length = g.j + 1 ∧ (g.ftc ++ [v]).length = g.j + 1 ∧
      (z.us ++ [BitVec.ofNat 32 v]).map BitVec.toNat = g.ftc ++ [v] ∧ g.j + 1 ≤ nCls T a ∧
      (slotW T g 7).toNat + round8 (4 * nCls T a) ≤ rt'.toNat ∧ WrOK (slotW T g 7) (4 * nCls T a) := by
    refine ⟨by simp [husl], by simp [hftl], ?_, hj, by omega, hw7⟩
    rw [List.map_append, humap, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have hc : (slotW T g 7 + BitVec.ofNat 64 (round8 (4 * nCls T a))).toNat =
      (slotW T g 7).toNat + round8 (4 * nCls T a) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [madeC_fc_gStep, fcPart_gStep]
  unfold ccMade callsPart msPart
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepExists_intro z.ca))
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepExists_intro (z.us ++ [BitVec.ofNat 32 v])))
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine SepProp.entails_trans ?_ (sepExists_intro msw)
  rw [msMade_split_some a.a.tbl.length g.j (slotW T g 5) (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a)) g.ms2 msw
    M (msw.getD g.j []) hM (getD_some msw g.j [] hwl)]
  unfold TmajMadeR NfsMadeR
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine SepProp.entails_trans ?_ (sepExists_intro z.tm)
  refine SepProp.entails_trans ?_ (sepExists_intro z.nf)
  rw [X86WP.Heap.WordList.words32_append, husl, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
    sepConj_emp, ← mr_join (slotW T g 7 + BitVec.ofNat 64 (round8 (4 * nCls T a))) g.rt rt' _ hc h7rt hrt]
  rw [pure_sepConj_of_true, pure_sepConj_of_true, pure_sepConj_of_true, pure_sepConj_of_true,
    pure_sepConj_of_true, pure_sepConj_of_true]
  · xent
  all_goals first | exact hcc | exact hms | exact hlk | exact ⟨htm, hkept⟩ | exact ⟨hTn, hnfl, hsub⟩ | exact hFC

/-- **`made_step` at `madeC`** (`Laws.made_step`). -/
theorem made_step_C (a : IArgs T GA) : MadeStep T (madeC T) a := by
  intro g M hprog hM
  have hjl : g.j < g.ms2.length :=
    Nat.lt_of_not_le fun h => by rw [List.getElem?_eq_none h] at hM; cases hM
  have hj : g.j < nCls T a := by
    have := hprog.2
    unfold nCls
    omega
  exact ⟨FcZ, zOwn (tmA T g), zLent (tmA T g), zRO (tmA T g) M, fun z => ⌜zFacts T a g M z⌝ ∗ zCells T a g M z,
    front T a g M hj hM, fun z => zLends _ z, fun z => zRO_plain _ M z, fun z => lent_tmaj _ M z,
    fun z v σ' x' φ' rt' _ _ hrt hv => back T a g M hj hM z v σ' x' φ' rt' hrt hv⟩

/-- **`made_ed` at `madeC`** (`Laws.made_ed`): at `j = nCls` formerTysC is complete. -/
theorem made_ed_C (a : IArgs T GA) (g : G T) (e : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (hj : g.j = nCls T a) : madeC T .fc a g ⊢ madeC T .ed a (gEd T g e σ' x' φ') := by
  have e1 : madeC T .fc a g = madeC T .ed a (gEd T g e σ' x' φ') := by
    show ccMade T a g (callsPart T a g (slotW T g 7)) ∗ fcPart T a g g.j =
      ccMade T a g (callsPart T a g (slotW T g 7)) ∗ fcPart T a g (nCls T a)
    rw [hj]
  exact Entails.of_eq e1

/-- **The region `fc`'s `Laws` at `P0C T nd`**, for every argument, given the stack bound. -/
theorem laws_P0C (nd : Nat) (a : IArgs T GA) (nFy nP nZ : Nat)
    (hneed : 128 + nFy ≤ nd + 128 ∧ 128 + nP ≤ nd + 128 ∧ 128 + nZ ≤ nd + 128) :
    Laws T (P0C T nd) a nFy nP nZ :=
  laws_P0 T nd (madeC T) a nFy nP nZ (made_step_C T a)
    (fun g e σ' x' φ' _ hj _ _ => made_ed_C T a g e σ' x' φ' hj) hneed

end ConLecheX86.F2.Prove.F11.Dgen.RFc
