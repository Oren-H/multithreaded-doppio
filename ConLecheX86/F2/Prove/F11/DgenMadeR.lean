import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfs
import X86WP.Tactic
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4.P3

variable [XHost]

def NfsMadeR (q : BitVec 64) (n : Nat) (T : BitVec 64) (es : List NestCtorNf) (tas : List (BitVec 64))
    (tbl : List NestCtorNf) : SepProp :=
  ∃∗ as' : List (BitVec 64), ⌜T.toNat = q.toNat + 8 * (n - es.length) ∧ as'.length = es.length ∧
    List.Sublist (as'.zip es) (tas.zip tbl)⌝ ∗
    memRegion q (8 * (n - es.length)) ∗ (T ↦₆₄* as') ∗ nfsCellsRO as' es

/-- A TMAJ made, its inner lists read-only. -/
def TmajMadeR (A : BitVec 64) (M : TargetMajor) (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat)
    (tas : List (BitVec 64)) (tbl : List NestCtorNf) : SepProp :=
  ∃∗ tm : List (BitVec 64), ⌜TmOK M tm ∧ TmKept tm0 tm⌝ ∗ (A ↦₆₄* tm) ∗ HsRO (tmDs tm) M.ds ∗
    HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗ NfsMadeR q n (tmNfs tm) M.nfs tas tbl

/-- An MS made. -/
def msMadeR (tas : List (BitVec 64)) (tbl : List NestCtorNf) :
    BitVec 64 → BitVec 64 → Nat → List TargetMajor → List (List (BitVec 64)) → SepProp
  | _, _, _, [], _ => emp
  | A, q, n, M :: ms, tm0 :: msw =>
    TmajMadeR A M tm0 q n tas tbl ∗ msMadeR tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw
  | _, _, _, _ :: _, [] => ⌜False⌝

theorem msMadeR_nil (tas : List (BitVec 64)) (tbl : List NestCtorNf) (A q : BitVec 64) (n : Nat)
    (msw : List (List (BitVec 64))) : msMadeR tas tbl A q n [] msw = emp := by
  cases msw <;> rfl

theorem msMade_nil' (tas : List (BitVec 64)) (tbl : List NestCtorNf) (A q : BitVec 64) (n : Nat)
    (msw : List (List (BitVec 64))) : msMade tas tbl A q n [] msw = emp := by
  cases msw <;> rfl

theorem noRO_nfsMade (q : BitVec 64) (n : Nat) (T : BitVec 64) (es : List NestCtorNf) (tas : List (BitVec 64))
    (tbl : List NestCtorNf) : SepProp.NoRO (NfsMade q n T es tas tbl) := by
  unfold NfsMade
  exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) (SepProp.NoRO.pointsToWords64 _ _))

theorem noRO_tmajMade (A : BitVec 64) (M : TargetMajor) (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat)
    (tas : List (BitVec 64)) (tbl : List NestCtorNf) : SepProp.NoRO (TmajMade A M tm0 q n tas tbl) := by
  unfold TmajMade
  exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) (noRO_nfsMade _ _ _ _ _ _))

theorem noRO_msMade (tas : List (BitVec 64)) (tbl : List NestCtorNf) : ∀ (A q : BitVec 64) (n : Nat)
    (ms : List TargetMajor) (msw : List (List (BitVec 64))), SepProp.NoRO (msMade tas tbl A q n ms msw)
  | A, q, n, [], msw => by rw [msMade_nil']; exact SepProp.NoRO.emp
  | A, q, n, M :: ms, tm0 :: msw => SepProp.NoRO.sepConj (noRO_tmajMade _ _ _ _ _ _ _) (noRO_msMade tas tbl _ _ n ms msw)
  | _, _, _, _ :: _, [] => SepProp.NoRO.pure _

/-- **`noRO_N` at `ClassesNfs.sig`**: the out is pure facts and owned cells. -/
theorem noRO_out (nd : Nat) : ∀ (x : ClassesNfs.Args) (v : List TargetMajor) (s : MachineData) (rt rt' : BitVec 64),
    SepProp.NoRO ((ClassesNfs.sig nd).out x v s rt rt') :=
  fun _ _ _ _ _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noRO_msMade _ _ _ _ _ _ _)

/-! ## The table's cells: a sublist read-only -/

/-- NFS cells read-only at the pairs `l` (address, entry). -/
def nfsZ : List (BitVec 64 × NestCtorNf) → SepProp
  | [] => emp
  | p :: r => NfsRO p.1 p.2 ∗ nfsZ r

theorem nfsCellsRO_eq_Z : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), nfsCellsRO as es = nfsZ (as.zip es)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, e :: es => by
    show NfsRO a e ∗ nfsCellsRO as es = NfsRO a e ∗ nfsZ (as.zip es)
    rw [nfsCellsRO_eq_Z as es]

theorem nfsZ_sub {l1 l2 : List (BitVec 64 × NestCtorNf)} (h : l1.Sublist l2) : nfsZ l2 ⊢ nfsZ l1 ∗ anyHeap := by
  induction h with
  | slnil =>
    show emp ⊢ emp ∗ anyHeap
    rw [emp_sepConj]
    exact entails_anyHeap _
  | cons p _ ih =>
    show NfsRO p.1 p.2 ∗ nfsZ _ ⊢ _
    refine SepProp.entails_trans (sepConj_mono_right ih) ?_
    rw [sepConj_left_comm]
    exact sepConj_mono_right (entails_anyHeap _)
  | cons_cons p _ ih =>
    show NfsRO p.1 p.2 ∗ nfsZ _ ⊢ (NfsRO p.1 p.2 ∗ nfsZ _) ∗ anyHeap
    rw [sepConj_assoc]
    exact sepConj_mono_right ih

theorem nfsCellsRO_sub {as tas : List (BitVec 64)} {es tbl : List NestCtorNf}
    (h : (as.zip es).Sublist (tas.zip tbl)) : nfsCellsRO tas tbl ⊢ nfsCellsRO as es ∗ anyHeap := by
  rw [nfsCellsRO_eq_Z, nfsCellsRO_eq_Z]
  exact nfsZ_sub h

theorem roPlain_nfsCellsRO' : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, e :: es => by
    show ROPlain (NfsRO a e ∗ nfsCellsRO as es)
    exact ROPlain.sepConj (ConLecheX86.F2.Prove.F11.G4T.MajorNfs.ROPlain.nfsRO a e) (roPlain_nfsCellsRO' as es)

theorem mr_take_pure {P R Q : SepProp} {φ : Prop} (hP : P ⊢ ⌜φ⌝ ∗ R) (k : φ → R ⊢ Q) : P ⊢ Q :=
  SepProp.entails_trans hP (pure_elim k)

theorem mr_swap {L X Y F R : SepProp} (h1 : L ⊢ X ∗ F) (hxy : X ⊢ Y) (h2 : Y ∗ F ⊢ R) : L ⊢ R :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left hxy) h2)

/-- The rest beside `anyHeap` goes into it. -/
theorem mr_any {L R Z : SepProp} (h : L ⊢ R ∗ (anyHeap ∗ Z)) : L ⊢ R ∗ anyHeap :=
  SepProp.entails_trans h (sepConj_mono_right (entails_anyHeap _))

theorem tmaj_toR (A B : BitVec 64) (M M0 : TargetMajor) (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat)
    (tas : List (BitVec 64)) (tbl : List NestCtorNf)
    (hds : M.ds = M0.ds) (hpf : M.pfvs = M0.pfvs) (hct : M.ctors = M0.ctors) :
    TmajMade A M tm0 q n tas tbl ∗ (TmajROw B M0 tm0 ∗ nfsCellsRO tas tbl) ⊢
      ⌜M.nfs.length ≤ tbl.length⌝ ∗ (TmajMadeR A M tm0 q n tas tbl ∗ anyHeap) := by
  unfold TmajMade NfsMade TmajROw
  rw [sepExists_sepConj]
  refine sepExists_elim fun tm => ?_
  refine mr_take_pure (φ := TmOK M tm ∧ TmKept tm0 tm) (by xent) fun hk => ?_
  simp only [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun as' => ?_
  refine mr_take_pure (φ := (tmNfs tm).toNat = q.toNat + 8 * (n - M.nfs.length) ∧ as'.length = M.nfs.length ∧
    List.Sublist (as'.zip M.nfs) (tas.zip tbl)) (by xent) fun hψ => ?_
  refine mr_take_pure (φ := TmOK M0 tm0 ∧ RdOK B 64) (by xent) fun _ => ?_
  obtain ⟨hT, hl, hsub⟩ := hψ
  have hle : M.nfs.length ≤ tbl.length := by
    have := hsub.length_le
    simp only [List.length_zip] at this
    omega
  have h3 : tmDs tm = tmDs tm0 := hk.2.1 3 (by decide) (by decide)
  have h4 : tmCtors tm = tmCtors tm0 := hk.2.1 4 (by decide) (by decide)
  have h6 : tmPfvs tm = tmPfvs tm0 := hk.2.1 6 (by decide) (by decide)
  rw [pure_sepConj_of_true hle]
  unfold TmajMadeR NfsMadeR
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepExists_intro tm))
  rw [pure_sepConj_of_true hk]
  simp only [sepConj_sepExists, sepExists_sepConj]
  refine SepProp.entails_trans ?_ (sepExists_intro as')
  rw [pure_sepConj_of_true (And.intro hT (And.intro hl hsub)), h3, h4, h6, hds, hpf, hct]
  refine mr_swap (X := nfsCellsRO tas tbl) (by xent) (nfsCellsRO_sub hsub) ?_
  exact mr_any (by xent)

theorem msMade_toR (tas : List (BitVec 64)) (tbl : List NestCtorNf) (n : Nat) :
    ∀ (A q B : BitVec 64) (v ms : List TargetMajor) (msw : List (List (BitVec 64))),
    v.length = ms.length → (∀ i (h1 : i < v.length) (h2 : i < ms.length), v[i] = { ms[i] with nfs := v[i].nfs }) →
    msMade tas tbl A q n v msw ∗ (msROw B ms msw ∗ nfsCellsRO tas tbl) ⊢
      ⌜∀ M ∈ v, M.nfs.length ≤ tbl.length⌝ ∗ (msMadeR tas tbl A q n v msw ∗ anyHeap)
  | A, q, B, [], ms, msw, _, _ => by
    have h0 : ∀ M ∈ ([] : List TargetMajor), M.nfs.length ≤ tbl.length := by simp
    rw [msMade_nil', msMadeR_nil, emp_sepConj, emp_sepConj, pure_sepConj_of_true h0]
    exact entails_anyHeap _
  | _, _, _, _ :: _, [], _, hl, _ => by simp at hl
  | _, _, _, _ :: _, _ :: _, [], _, _ => by
    show ⌜False⌝ ∗ _ ⊢ _
    exact pure_elim fun h => h.elim
  | A, q, B, M :: v, M0 :: ms, tm0 :: msw, hl, hk => by
    have hM : M = { M0 with nfs := M.nfs } := hk 0 (by simp) (by simp)
    have hds : M.ds = M0.ds := by rw [hM]
    have hpf : M.pfvs = M0.pfvs := by rw [hM]
    have hct : M.ctors = M0.ctors := by rw [hM]
    have hl' : v.length = ms.length := by simpa using hl
    have hk' : ∀ i (h1 : i < v.length) (h2 : i < ms.length), v[i] = { ms[i] with nfs := v[i].nfs } := by
      intro i h1 h2
      exact hk (i + 1) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
    show (TmajMade A M tm0 q n tas tbl ∗ msMade tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n v msw) ∗
        ((TmajROw B M0 tm0 ∗ msROw (B + 64#64) ms msw) ∗ nfsCellsRO tas tbl) ⊢
      ⌜∀ M' ∈ M :: v, M'.nfs.length ≤ tbl.length⌝ ∗
        ((TmajMadeR A M tm0 q n tas tbl ∗ msMadeR tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n v msw) ∗
          anyHeap)
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (Lend.dup (roPlain_nfsCellsRO' tas tbl)))) ?_
    refine SepProp.entails_trans (Q := (TmajMade A M tm0 q n tas tbl ∗ (TmajROw B M0 tm0 ∗ nfsCellsRO tas tbl)) ∗
      (msMade tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n v msw ∗
        (msROw (B + 64#64) ms msw ∗ nfsCellsRO tas tbl))) (by xent) ?_
    refine SepProp.entails_trans (sepConj_mono (tmaj_toR A B M M0 tm0 q n tas tbl hds hpf hct)
      (msMade_toR tas tbl n (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) (B + 64#64) v ms msw hl' hk')) ?_
    refine mr_take_pure (φ := M.nfs.length ≤ tbl.length) (by xent) fun h1 => ?_
    refine mr_take_pure (φ := ∀ M' ∈ v, M'.nfs.length ≤ tbl.length) (by xent) fun h2 => ?_
    have hF : ∀ M' ∈ M :: v, M'.nfs.length ≤ tbl.length := by
      intro M' hM'
      rcases List.mem_cons.mp hM' with rfl | hv
      · exact h1
      · exact h2 M' hv
    rw [pure_sepConj_of_true hF]
    refine SepProp.entails_trans (Q := (TmajMadeR A M tm0 q n tas tbl ∗
      msMadeR tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n v msw) ∗ (anyHeap ∗ anyHeap)) (by xent) ?_
    exact sepConj_mono_right (entails_anyHeap _)

end ConLecheX86.F2.Prove.F11.Dgen
