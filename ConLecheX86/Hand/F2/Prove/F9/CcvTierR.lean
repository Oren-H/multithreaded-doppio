import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp

open X86WP (XHost MemRd)

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

open ConLecheX86.Prove.Exit (GiveUpAt)

open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

namespace ConLecheX86.F2.Prove.F9.Arms

open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

namespace CcvI

variable [XHost] (T : CcvI)

/-- R copy of `resolveW` with the marking resolve step. -/
def resolveWR : Contract (WArgs T Handle) :=
  T.amW { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ T.LiveEW x.σ x.a, res := resU, need := calleeNeed }
    (fun x => liftC T.C (resolveAtR T.C T.K (T.fvw x) x.a) x.σ)

/-- R copy of `ccvW` with the marking resolve step. -/
def ccvWR : Contract (WArgs T CcvArgs) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.cv.name ∧
        t.regs.rsi.toBitVec = x.a.L ∧ t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧
        t.regs.rcx.toBitVec.toNat = x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat ∧
        T.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ T.CVLiveW x.σ x.a.cv ∧ ((T.stW x.σ).decNs x.a.cv.lps).isSome
      res := resU, need := ccvNeed }
    (fun x => liftC T.C (checkConstantValAtR T.C T.K (T.fvw x) x.a.cv x.a.aO x.a.aR x.a.aS) x.σ)

end CcvI

section Decl

variable [XHost] (A : ArmsIR)

/-- R copy of `FvLift` with the marking resolve step. -/
def FvLiftR : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

/-- R copy of `fvLift_of_atDecl` with the marking resolve step. -/
theorem fvLift_of_atDeclR (h : AtDeclR A) : FvLiftR A := by
  intro σ g c g' _
  rw [h, h]

omit [XHost] in
/-- Copy of `ent_mid`, unchanged. -/
private theorem ent_mid {P D V X F R : SepProp} (h : P ⊢ (D ∗ V) ∗ R) (hV : V = X ∗ F) :
    P ⊢ X ∗ ((D ∗ F) ∗ R) := by
  subst hV
  refine entails_trans h ?_
  xent

/-- R copy of `sat_V` with the marking resolve step. -/
theorem sat_VR {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G}
    (h : ∃ (m : Mem 64) (R : SepProp), Satisfies (ACellsR A S B d σ g ∗ R) m) :
    ∃ (m : Mem 64) (R : SepProp), Satisfies (A.V S B σ g ∗ R) m := by
  obtain ⟨m, R, hm⟩ := h
  refine ⟨m, DeclCells S d ∗ R, Satisfies.mono ?_ hm⟩
  simp only [ACellsR]
  xent

/-- R copy of `ArmsI.toCcv` with the marking resolve step. -/
def ArmsIR.toCcv (hFL : FvLiftR A) : CcvI where
  C := A.C
  K := A.K
  G := A.G
  D := DeclImg
  W := ACellsR A
  Acc S B d := A.Acc S B ∧ DeclAcc S d
  LoOK := A.LoOK
  LiveH := A.LiveH
  Grows := A.Grows
  grows_refl := A.grows_refl
  grows_trans := A.grows_trans
  live_grows := A.live_grows
  dec_grows := A.dec_grows
  lo_grows := A.lo_grows
  live_lt := A.live_lt
  fv := A.fv
  fv_core := hFL
  hlb := A.hlb
  harea S B d σ g hsat := by
    obtain ⟨hs, F, hV, hok, hrd⟩ := A.harea S B σ g (sat_VR A hsat)
    refine ⟨hs, hok, fun h => hrd h.1, fun P R j ea hP hj hjb hea => ?_⟩
    have h := ent_mid (D := DeclCells S d) (R := R) hP hV
    have := MemRd.of_words32_in (ea := ea) (off := 4 * j) h (by subst hea; bv_omega) (by omega) (by omega)
    rwa [show 4 * j / 4 = j by omega] at this
  hdr S B d σ g h hl hsat := by
    obtain ⟨u, F, hV, hok, hrd⟩ := A.hdr S B σ g h hl (sat_VR A hsat)
    exact ⟨u, hok, fun h => hrd h.1, fun P R hP => MemRd.of_pts32 (ent_mid hP hV)⟩
  nflag S B d σ g n hl hsat := by
    obtain ⟨w, F, hV, hok, hrd⟩ := A.nflag S B σ g n hl (sat_VR A hsat)
    refine ⟨w, hok, fun h => hrd h.1, fun P R hP => ?_⟩
    have := MemRd.of_pts64_at (off := 4) (w := .W8) (ent_mid hP hV) (by decide)
    rwa [wordOfBytes_bytesW64 _ _ _ (by decide)] at this
  LpsL := A.LpsL
  lps_cnt S B d σ g L lps P R hL hP := MemRd_of_ent (A.lps_cnt S B d σ g L lps R hL) hP
  lps_rd S B d L lps hL h := A.lps_rd S B d L lps hL h.1 h.2
  lps_len := A.lps_len

/-- R copy of `toW` with the marking resolve step. -/
def toWR {α : Type} (hFL : FvLiftR A) (x : AArgsR A α) : CcvI.WArgs (A.toCcv hFL) α := ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

/-- R copy of `ofW` with the marking resolve step. -/
def ofWR {α : Type} (hFL : FvLiftR A) (x : CcvI.WArgs (A.toCcv hFL) α) : AArgsR A α := ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

/-- R copy of `ccvC_of_W` with the marking resolve step. -/
theorem ccvC_of_WR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (CcvI.ccvWR (A.toCcv hFL)).Meets d l) :
    (ccvCR A).Meets d l := fun x R ra t => h (toWR A hFL x) R ra t

/-- R copy of `envFindW_of` with the marking resolve step. -/
theorem envFindW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (envFindCR A).Meets d l) :
    (CcvI.envFindW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- R copy of `litShapeW_of` with the marking resolve step. -/
theorem litShapeW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (litShapeCR A).Meets d l) :
    (CcvI.litShapeW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- R copy of `lpsNodupW_of` with the marking resolve step. -/
theorem lpsNodupW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (lpsNodupCR A).Meets d l) :
    (CcvI.lpsNodupW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- R copy of `hlbW_of` with the marking resolve step. -/
theorem hlbW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (hlbCR A).Meets d l) :
    (CcvI.hlbW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- R copy of `allLPW_of` with the marking resolve step. -/
theorem allLPW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (allLPCR A).Meets d l) :
    (CcvI.allLPW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- R copy of `resolveW_of` with the marking resolve step. -/
theorem resolveW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (resolveCR A).Meets d l) :
    (CcvI.resolveWR (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- R copy of `inferW_of` with the marking resolve step. -/
theorem inferW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (inferCR A).Meets d l) :
    (CcvI.inferW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

/-- R copy of `ensureSortW_of` with the marking resolve step. -/
theorem ensureSortW_ofR (hFL : FvLiftR A) {d : Nat} {l : Int64} (h : (ensureSortCR A).Meets d l) :
    (CcvI.ensureSortW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofWR A hFL x) R ra t

end Decl

end ConLecheX86.F2.Prove.F9.Arms
