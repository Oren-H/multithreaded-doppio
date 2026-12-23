import ConLecheX86.Prove.F9.ArmsRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

namespace ConLecheX86.Prove.F9.Arms

/-- **What `check_constant_val` sees of the machine**, with the cells abstract. -/
structure CcvI [XHost] where
  C : CoreI
  K : ColdI C
  /-- the layout ghost -/
  G : Type
  /-- the cells' own ghost (the DECL / BLOCK image at the declaration level; the block's at F11) -/
  D : Type
  /-- the cells of a state laid out as `g`, at `(S, B)` = (r14, r15) -/
  W : BitVec 64 → BitVec 64 → D → DS C → G → SepProp
  /-- the static access facts of the cells -/
  Acc : BitVec 64 → BitVec 64 → D → Prop
  LoOK : G → BitVec 64 → Prop
  LiveH : DS C → Handle → Prop
  Grows : DS C → G → DS C → G → Prop
  grows_refl : ∀ σ g, Grows σ g σ g
  grows_trans : ∀ {a b c : DS C} {ga gb gc : G}, Grows a ga b gb → Grows b gb c gc → Grows a ga c gc
  live_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' → LiveH σ h → LiveH σ' h
  /-- a call keeps an expression node an expression node (the store only grows) -/
  dec_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' →
    ((C.store σ.core).decodeE h).isSome → ((C.store σ'.core).decodeE h).isSome
  lo_grows : ∀ σ g σ' g' lo, Grows σ g σ' g' → LoOK g lo → LoOK g' lo
  live_lt : ∀ {σ : DS C} {h : Handle}, LiveH σ h → h < 2 ^ 32
  /-- the environment view the layout presents -/
  fv : DS C → G → EnvV
  /-- a call that changes only the core's state keeps the view -/
  fv_core : ∀ (σ : DS C) (g : G) (c : C.CS) (g' : G), Grows σ g { σ with core := c } g' →
    fv { σ with core := c } g' = fv σ g
  hlb : Store → Handle → Bool
  /-- READ: the H area's u32 slots hold the view's well-known names -/
  harea : ∀ S B d σ g, (∃ (m : Mem 64) (R : SepProp), Satisfies (W S B d σ g ∗ R) m) → ∃ hs : List (BitVec 32), HOK (fv σ g).wk hs ∧
    (Acc S B d → RdOK (S + 8192#64) (4 * hs.length)) ∧
    ∀ (P R : SepProp) (j : Nat) (ea : BitVec 64), (P ⊢ W S B d σ g ∗ R) → j < hs.length →
      8192 + 4 * j < 2 ^ 64 → ea = S + BitVec.ofNat 64 (8192 + 4 * j) → MemRd (Satisfies P) ea .W32 (hs.getD j 0#32)
  /-- READ: the header word of a live expression node -/
  hdr : ∀ S B d σ g h, LiveH σ h ∧ ((C.store σ.core).decodeE h).isSome → (∃ (m : Mem 64) (R : SepProp), Satisfies (W S B d σ g ∗ R) m) →
    ∃ w : BitVec 64, HdrOK K hlb (C.store σ.core) h w ∧
    (Acc S B d → RdOK (B + BitVec.ofNat 64 (8 * h)) 8) ∧
    ∀ (P R : SepProp), (P ⊢ W S B d σ g ∗ R) → MemRd (Satisfies P) (B + BitVec.ofNat 64 (8 * h)) .W64 w
  /-- READ: the flag byte (`NF_OFF` = 20) of a live name node: byte 4 of its word 2 -/
  nflag : ∀ S B d σ g n, LiveH σ n ∧ (∃ v, (C.store σ.core).node? n = some (.n v)) → (∃ (m : Mem 64) (R : SepProp), Satisfies (W S B d σ g ∗ R) m) →
    ∃ w : BitVec 64, NFlagOK (fv σ g).wk n w ∧
    (Acc S B d → RdOK (B + BitVec.ofNat 64 (8 * n + 16)) 8) ∧
    ∀ (P R : SepProp), (P ⊢ W S B d σ g ∗ R) →
      MemRd (Satisfies P) (B + BitVec.ofNat 64 (8 * n + 16) + BitVec.ofNat 64 4) .W8 ((w >>> 32).setWidth 8)
  /-- a counted lps list at address `L` -/
  LpsL : BitVec 64 → BitVec 64 → D → BitVec 64 → List Handle → Prop
  /-- READ: its count word -/
  lps_cnt : ∀ S B d σ g L lps (P R : SepProp), LpsL S B d L lps → (P ⊢ W S B d σ g ∗ R) →
    MemRd (Satisfies P) L .W32 (BitVec.ofNat 32 lps.length)
  lps_rd : ∀ S B d L lps, LpsL S B d L lps → Acc S B d → RdOK L 4
  lps_len : ∀ S B d L lps, LpsL S B d L lps → lps.length < 2 ^ 32

namespace CcvI

variable [XHost] (T : CcvI)

/-- The ghost of a call (the same fields as `AArgs`, with the cells' ghost `d : T.D`). -/
structure WArgs (α : Type) where
  S : BitVec 64
  B : BitVec 64
  d : T.D
  σ : DS T.C
  g : T.G
  lo : BitVec 64
  a : α

/-- A callee's signature. -/
structure WSig (α β : Type) where
  regs : WArgs T α → MachineData → Prop
  res : β → DS T.C → MachineData → Prop
  need : Nat := 0

def amW {α β : Type} (sig : WSig T α β) (m : WArgs T α → Except Exit (β × DS T.C)) : Contract (WArgs T α) where
  pre x t := T.W x.S x.B x.d x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ sig.regs x t ∧
    T.LoOK x.g x.lo ∧ x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ v : β, ∃∗ p : DS T.C × T.G, ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 s ∧ T.Grows x.σ x.g p.1 p.2⌝ ∗
    (T.W x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := GiveUpAt t a s
  acc x t := T.Acc x.S x.B x.d ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- A handle answer, live in the new state. -/
def resHW (v : Handle) (σ' : DS T.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ T.LiveH σ' v

/-- A level answer, a live level node in the new state. -/
def resHLW (v : Handle) (σ' : DS T.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ T.LiveH σ' v ∧ ((T.C.store σ'.core).decodeL v).isSome

/-- A live NAME node. -/
abbrev LiveNW (σ : DS T.C) (h : Handle) : Prop := T.LiveH σ h ∧ ∃ v, (T.C.store σ.core).node? h = some (.n v)

/-- A live EXPRESSION node. -/
abbrev LiveEW (σ : DS T.C) (h : Handle) : Prop := T.LiveH σ h ∧ ((T.C.store σ.core).decodeE h).isSome

/-- An expression answer, a live expression node in the new state (infer's). -/
def resHEW (v : Handle) (σ' : DS T.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ T.LiveEW σ' v

abbrev stW (σ : DS T.C) : Store := T.C.store σ.core

abbrev fvw {α : Type} (x : WArgs T α) : EnvV := T.fv x.σ x.g

/-- The common data is live: its name a name node, its type an expression node. -/
def CVLiveW (σ : DS T.C) (cv : CValH) : Prop := T.LiveNW σ cv.name ∧ T.LiveEW σ cv.type

def envFindW : Contract (WArgs T Handle) :=
  T.amW { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ T.LiveNW x.σ x.a, res := resNZ, need := calleeNeed }
    (fun x => .ok (((T.fvw x).findV (T.stW x.σ) x.a).isSome, x.σ))

def regsNLTW (x : WArgs T CvL) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a.cv.name ∧ t.regs.rsi.toBitVec = x.a.L ∧
    t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧ T.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ T.CVLiveW x.σ x.a.cv ∧
    ((T.stW x.σ).decNs x.a.cv.lps).isSome

def litShapeW : Contract (WArgs T CvL) :=
  T.amW { regs := T.regsNLTW, res := resZ, need := calleeNeed }
    (fun x => pureChk (T.K.litShapeOkH (T.stW x.σ) (T.fvw x).wk x.a.cv) x.σ)

def lpsNodupW : Contract (WArgs T CvL) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec = x.a.L + 4#64 ∧
        t.regs.rsi.toBitVec.toNat = x.a.cv.lps.length ∧ T.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ T.CVLiveW x.σ x.a.cv
      res := resZ, need := calleeNeed }
    (fun x => .ok (T.K.nodupH x.a.cv.lps, x.σ))

def hlbW : Contract (WArgs T Handle) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec = 0#64 ∧ t.regs.rsi.toBitVec = 4294967295#64 ∧
        t.regs.rdx.toBitVec.toNat = x.a ∧ T.LiveEW x.σ x.a
      res := resZ, need := calleeNeed }
    (fun x => .ok (T.hlb (T.stW x.σ) x.a, x.σ))

def allLPW : Contract (WArgs T LpsE) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec = x.a.L ∧
        t.regs.rsi.toBitVec.toNat = x.a.e ∧ T.LpsL x.S x.B x.d x.a.L x.a.lps ∧ T.LiveEW x.σ x.a.e
      res := resZ, need := calleeNeed }
    (fun x => pureChk (T.K.allLPDefinedH (T.stW x.σ) x.a.lps x.a.e) x.σ)

def resolveW : Contract (WArgs T Handle) :=
  T.amW { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ T.LiveEW x.σ x.a, res := resU, need := calleeNeed }
    (fun x => liftC T.C (resolveAt T.C T.K (T.fvw x) x.a) x.σ)

def inferW : Contract (WArgs T Handle) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec = 0#64 ∧
        t.regs.rdx.toBitVec = 0#64 ∧ T.LiveEW x.σ x.a
      res := T.resHEW, need := 0 }
    (fun x => liftC T.C (T.C.infer (T.fvw x) 0 x.a) x.σ)

def ensureSortW : Contract (WArgs T Handle) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec = 0#64 ∧ T.LiveEW x.σ x.a
      res := T.resHLW, need := calleeNeed }
    (fun x => liftC T.C (T.C.ensureSort (T.fvw x) 0 x.a) x.σ)

/-- **`check_constant_val(rdi n, rsi L, rdx t, rcx f)`** over `W`: M4a's `checkConstantValAt` at the layout's view,
on the core's state. -/
def ccvW : Contract (WArgs T CcvArgs) :=
  T.amW
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.cv.name ∧
        t.regs.rsi.toBitVec = x.a.L ∧ t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧
        t.regs.rcx.toBitVec.toNat = x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat ∧
        T.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ T.CVLiveW x.σ x.a.cv ∧ ((T.stW x.σ).decNs x.a.cv.lps).isSome
      res := resU, need := ccvNeed }
    (fun x => liftC T.C (checkConstantValAt T.C T.K (T.fvw x) x.a.cv x.a.aO x.a.aR x.a.aS) x.σ)

end CcvI

/-- A load fact under a stronger assertion. -/
theorem MemRd_of_ent {P Q : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies Q) a w v)
    (hP : P ⊢ Q) : MemRd (Satisfies P) a w v := fun m hm => hr m (Satisfies.mono hP hm)

/-! ## The declaration level is an instance -/

section Decl

variable [XHost] (A : ArmsI)

/-- A call that changes only the core's state keeps the layout's view (at the declaration level it follows from
`AtDecl A`: `view { σ with core := c } = view σ` by `rfl`). -/
def FvLift : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

theorem fvLift_of_atDecl (h : AtDecl A) : FvLift A := by
  intro σ g c g' _
  rw [h, h]

omit [XHost] in
private theorem ent_mid {P D V X F R : SepProp} (h : P ⊢ (D ∗ V) ∗ R) (hV : V = X ∗ F) :
    P ⊢ X ∗ ((D ∗ F) ∗ R) := by
  subst hV
  refine entails_trans h ?_
  xent

/-- A satisfiable frame of the declaration level's cells is one of the view's. -/
theorem sat_V {S B : BitVec 64} {d : DeclImg} {σ : DS A.C} {g : A.G}
    (h : ∃ (m : Mem 64) (R : SepProp), Satisfies (ACells A S B d σ g ∗ R) m) :
    ∃ (m : Mem 64) (R : SepProp), Satisfies (A.V S B σ g ∗ R) m := by
  obtain ⟨m, R, hm⟩ := h
  refine ⟨m, DeclCells S d ∗ R, Satisfies.mono ?_ hm⟩
  simp only [ACells]
  xent

/-- **The declaration level's tier**: `W := DeclCells S d ∗ V` (`ACells`), `Acc := A.Acc ∧ DeclAcc`. -/
def ArmsI.toCcv (hFL : FvLift A) : CcvI where
  C := A.C
  K := A.K
  G := A.G
  D := DeclImg
  W := ACells A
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
    obtain ⟨hs, F, hV, hok, hrd⟩ := A.harea S B σ g (sat_V A hsat)
    refine ⟨hs, hok, fun h => hrd h.1, fun P R j ea hP hj hjb hea => ?_⟩
    have h := ent_mid (D := DeclCells S d) (R := R) hP hV
    have := MemRd.of_words32_in (ea := ea) (off := 4 * j) h (by subst hea; bv_omega) (by omega) (by omega)
    rwa [show 4 * j / 4 = j by omega] at this
  hdr S B d σ g h hl hsat := by
    obtain ⟨w, F, hV, hok, hrd⟩ := A.hdr S B σ g h hl (sat_V A hsat)
    exact ⟨w, hok, fun h => hrd h.1, fun P R hP => MemRd.of_pts64 (ent_mid hP hV)⟩
  nflag S B d σ g n hl hsat := by
    obtain ⟨w, F, hV, hok, hrd⟩ := A.nflag S B σ g n hl (sat_V A hsat)
    refine ⟨w, hok, fun h => hrd h.1, fun P R hP => ?_⟩
    have := MemRd.of_pts64_at (off := 4) (w := .W8) (ent_mid hP hV) (by decide)
    rwa [wordOfBytes_bytesW64 _ _ _ (by decide)] at this
  LpsL := A.LpsL
  lps_cnt S B d σ g L lps P R hL hP := MemRd_of_ent (A.lps_cnt S B d σ g L lps R hL) hP
  lps_rd S B d L lps hL h := A.lps_rd S B d L lps hL h.1 h.2
  lps_len := A.lps_len

/-! ## Bridges: the identity map of the ghost (every field is definitionally the same) -/

/-- The ghost of a declaration-level call as the tier's. -/
def toW {α : Type} (hFL : FvLift A) (x : AArgs A α) : CcvI.WArgs (A.toCcv hFL) α := ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

/-- The tier's ghost as a declaration-level call's. -/
def ofW {α : Type} (hFL : FvLift A) (x : CcvI.WArgs (A.toCcv hFL) α) : AArgs A α := ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

theorem ccvC_of_W (hFL : FvLift A) {d : Nat} {l : Int64} (h : (CcvI.ccvW (A.toCcv hFL)).Meets d l) :
    (ccvC A).Meets d l := fun x R ra t => h (toW A hFL x) R ra t

theorem envFindW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (envFindC A).Meets d l) :
    (CcvI.envFindW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

theorem litShapeW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (litShapeC A).Meets d l) :
    (CcvI.litShapeW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

theorem lpsNodupW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (lpsNodupC A).Meets d l) :
    (CcvI.lpsNodupW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

theorem hlbW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (hlbC A).Meets d l) :
    (CcvI.hlbW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

theorem allLPW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (allLPC A).Meets d l) :
    (CcvI.allLPW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

theorem resolveW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (resolveC A).Meets d l) :
    (CcvI.resolveW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

theorem inferW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (inferC A).Meets d l) :
    (CcvI.inferW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

theorem ensureSortW_of (hFL : FvLift A) {d : Nat} {l : Int64} (h : (ensureSortC A).Meets d l) :
    (CcvI.ensureSortW (A.toCcv hFL)).Meets d l := fun x R ra t => h (ofW A hFL x) R ra t

end Decl

end ConLecheX86.Prove.F9.Arms
