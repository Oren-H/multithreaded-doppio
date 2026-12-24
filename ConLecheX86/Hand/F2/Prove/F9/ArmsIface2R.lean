import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F1.OwnDeclared
import ConLecheX86.F2.Prove.F1.OwnRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

open X86WP (XHost XInfixAt)

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

open ConLecheX86.Prove.Exit (GiveUpAt)

open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt declTag quotCode)

open X86WP (MemRd)

namespace ConLecheX86.F2.Prove.F9.Arms

open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

noncomputable section

/-- R copy of `ArmsI` (the marking resolve step). -/
structure ArmsIR [XHost] where
  C : CoreI
  K : ColdI C
  indArm : List CInfoH → Nat → AM C Unit
  front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)
  G : Type
  V : BitVec 64 → BitVec 64 → DS C → G → SepProp
  top : BitVec 64 → BitVec 64 → G → BitVec 64
  VR : BitVec 64 → BitVec 64 → DS C → G → SepProp
  v_top : ∀ S B σ g, V S B σ g = (((S + 1256#64) ↦₆₄ top S B g) ∗ VR S B σ g)
  Acc : BitVec 64 → BitVec 64 → Prop
  LoOK : G → BitVec 64 → Prop
  LiveH : DS C → Handle → Prop
  Grows : DS C → G → DS C → G → Prop
  grows_refl : ∀ σ g, Grows σ g σ g
  grows_trans : ∀ {a b c : DS C} {ga gb gc : G}, Grows a ga b gb → Grows b gb c gc → Grows a ga c gc
  live_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' → LiveH σ h → LiveH σ' h
  lo_grows : ∀ σ g σ' g' lo, Grows σ g σ' g' → LoOK g lo → LoOK g' lo
  live_lt : ∀ {σ : DS C} {h : Handle}, LiveH σ h → h < 2 ^ 32
  fv : DS C → G → EnvV
  hlb : Store → Handle → Bool
  harea : ∀ S B σ g, (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) → ∃ (hs : List (BitVec 32)) (F : SepProp),
    V S B σ g = (((S + 8192#64) ↦₃₂* hs) ∗ F) ∧
    HOK (fv σ g).wk hs ∧ (Acc S B → RdOK (S + 8192#64) (4 * hs.length))
  hdr : ∀ S B σ g h, LiveH σ h ∧ ((C.store σ.core).decodeE h).isSome → (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) →
    ∃ (u : BitVec 32) (F : SepProp),
    V S B σ g = (((B + BitVec.ofNat 64 (4 * h)) ↦₃₂ u) ∗ F) ∧ HdrOK K hlb (C.store σ.core) h (u.setWidth 64) ∧
    (Acc S B → RdOK (B + BitVec.ofNat 64 (4 * h)) 4)
  nflag : ∀ S B σ g n, LiveH σ n ∧ (∃ v, (C.store σ.core).node? n = some (.n v)) → (∃ (m : Mem 64) (R : SepProp), Satisfies (V S B σ g ∗ R) m) →
    ∃ (w : BitVec 64) (F : SepProp),
    V S B σ g = (((B + BitVec.ofNat 64 (4 * n + 16)) ↦₆₄ w) ∗ F) ∧ NFlagOK (fv σ g).wk n w ∧
    (Acc S B → RdOK (B + BitVec.ofNat 64 (4 * n + 16)) 8)
  LpsL : BitVec 64 → BitVec 64 → DeclImg → BitVec 64 → List Handle → Prop
  lps_cnt : ∀ S B d σ g L lps (R : SepProp), LpsL S B d L lps →
    MemRd (Satisfies ((DeclCells S d ∗ V S B σ g) ∗ R)) L .W32 (BitVec.ofNat 32 lps.length)
  lps_rd : ∀ S B d L lps, LpsL S B d L lps → Acc S B → DeclRd S d → RdOK L 4
  lps_len : ∀ S B d L lps, LpsL S B d L lps → lps.length < 2 ^ 32
  lps_at : ∀ S B d l lps, ConLecheX86.Prove.F9.Decl.DeclShape d → LpsAt d.bw d.top l lps →
    LpsL S B d (d.bb + BitVec.ofNat 64 (8 * l)) lps
  /-- the state's cursor is a node, and the arena is laid out up to it -/
  CurOK : DS C → G → Prop
  cur_lt : ∀ {σ : DS C} {g : G}, CurOK σ g → σ.cur < 2 ^ 32
  cur_grows : ∀ {σ σ' : DS C} {g g' : G}, CurOK σ g → Grows σ g σ' g' → σ'.cur = σ.cur → CurOK σ' g'
  RL : DS C → G → DeclH → Prop
  rl_dec : ∀ {σ : DS C} {g : G} {r : DeclH}, RL σ g r → ((C.store σ.core).decD r).isSome
  rl_rec : ∀ {σ : DS C} {g : G} {r : DeclH}, RL σ g r → RecLiveOf LiveH σ r
  rl_kind : ∀ σ g σ' g' r, RL σ g r → Grows σ g σ' g' → RL σ' g' r
  basis_stable : ∀ σ g σ' g' r, RL σ g r → Grows σ g σ' g' →
    (thePartsRF2 C K indArm front).kind r σ = .ok ((), σ') →
    (thePartsRF2 C K indArm front).basisOk σ' r = some true → (thePartsRF2 C K indArm front).basisOk σ r = some true
  Inv : DS C → G → Prop
  inv_of : ∀ S B σ g (m : Mem 64) (F : SepProp), Satisfies (V S B σ g ∗ F) m → Inv σ g
  dec_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' →
    ((C.store σ.core).decodeE h).isSome → ((C.store σ'.core).decodeE h).isSome
  lvl_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' →
    ((C.store σ.core).decodeL h).isSome → ((C.store σ'.core).decodeL h).isSome
  name_grows : ∀ {σ σ' : DS C} {g g' : G} {h : Handle}, Grows σ g σ' g' →
    (∃ v, (C.store σ.core).node? h = some (.n v)) → ∃ v, (C.store σ'.core).node? h = some (.n v)
  decD_grows : ∀ {σ σ' : DS C} {g g' : G} {r : DeclH}, Grows σ g σ' g' →
    ((C.store σ.core).decD r).isSome → ((C.store σ'.core).decD r).isSome
  ns_grows : ∀ {σ σ' : DS C} {g g' : G} {hs : List Handle}, Grows σ g σ' g' →
    ((C.store σ.core).decNs hs).isSome → ((C.store σ'.core).decNs hs).isSome
  /-- the level names of a term do not change as the state grows: a yes stays a yes -/
  lp_grows : ∀ {σ σ' : DS C} {g g' : G} {lps : List Handle} {h : Handle}, Inv σ g → Inv σ' g' → Grows σ g σ' g' → ((C.store σ.core).decNs lps).isSome →
    ((C.store σ.core).decodeE h).isSome → K.allLPDefinedH (C.store σ.core) lps h = some true → K.allLPDefinedH (C.store σ'.core) lps h = some true
  /-- what the names bit says of a live record stays as the state grows -/
  own_grows : ∀ σ g σ' g' r, RL σ g r → ConLecheX86.F2.Prove.F1.Masks.OwnRec (C.store σ.core) r → Grows σ g σ' g' → ConLecheX86.F2.Prove.F1.Masks.OwnRec (C.store σ'.core) r
  own_lp : ∀ {σ : DS C} {g : G} {r : DeclH} {cv : CValH} {v : Handle}, Inv σ g → RL σ g r → ConLecheX86.F2.Prove.F1.Masks.OwnRec (C.store σ.core) r →
    ((∃ h, r = .defnDecl cv v h) ∨ r = .thmDecl cv v ∨ r = .opaqueDecl cv v) →
    K.allLPDefinedH (C.store σ.core) cv.lps cv.type = some true ∧ K.allLPDefinedH (C.store σ.core) cv.lps v = some true

variable [XHost] (A : ArmsIR)

/-- R copy of `ArmsI.P` (the marking resolve step). -/
abbrev ArmsIR.P : Parts := thePartsRF2 A.C A.K A.indArm A.front

/-- R copy of `ACells` (the marking resolve step). -/
def ACellsR (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) : SepProp :=
  DeclCells S d ∗ A.V S B σ g

/-- R copy of `LiveN` (the marking resolve step). -/
abbrev LiveNR (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ∃ v, (A.C.store σ.core).node? h = some (.n v)

/-- R copy of `LiveE` (the marking resolve step). -/
abbrev LiveER (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ((A.C.store σ.core).decodeE h).isSome

/-- R copy of `LiveL` (the marking resolve step). -/
abbrev LiveLR (σ : DS A.C) (h : Handle) : Prop := A.LiveH σ h ∧ ((A.C.store σ.core).decodeL h).isSome

/-- R copy of `CVLive` (the marking resolve step). -/
def CVLiveR (σ : DS A.C) (cv : CValH) : Prop := LiveNR A σ cv.name ∧ LiveER A σ cv.type

/-- R copy of `RecLive` (the marking resolve step). -/
def RecLiveR (σ : DS A.C) : DeclH → Prop
  | .defnDecl cv v _ => CVLiveR A σ cv ∧ LiveER A σ v
  | .thmDecl cv v => CVLiveR A σ cv ∧ LiveER A σ v
  | .opaqueDecl cv v => CVLiveR A σ cv ∧ LiveER A σ v
  | .axiomDecl cv => CVLiveR A σ cv
  | .quotDecl _ cv => CVLiveR A σ cv
  | .indDecl .. => True

theorem recLive_iffR {σ : DS A.C} : ∀ {r : DeclH}, RecLiveR A σ r ↔ RecLiveOf A.LiveH σ r
  | .defnDecl .. => Iff.rfl
  | .thmDecl .. => Iff.rfl
  | .opaqueDecl .. => Iff.rfl
  | .axiomDecl .. => Iff.rfl
  | .quotDecl .. => Iff.rfl
  | .indDecl .. => Iff.rfl

theorem rl_liveR {σ : DS A.C} {g : A.G} {r : DeclH} (h : A.RL σ g r) : RecLiveR A σ r := (recLive_iffR A).2 (A.rl_rec h)

/-- R copy of `LiveN.grows` (the marking resolve step). -/
theorem LiveNR.grows {σ σ' : DS A.C} {g g' : A.G} {h : Handle} (hg : A.Grows σ g σ' g') (hh : LiveNR A σ h) :
    LiveNR A σ' h := ⟨A.live_grows hg hh.1, A.name_grows hg hh.2⟩

/-- R copy of `LiveE.grows` (the marking resolve step). -/
theorem LiveER.grows {σ σ' : DS A.C} {g g' : A.G} {h : Handle} (hg : A.Grows σ g σ' g') (hh : LiveER A σ h) :
    LiveER A σ' h := ⟨A.live_grows hg hh.1, A.dec_grows hg hh.2⟩

/-- R copy of `LiveL.grows` (the marking resolve step). -/
theorem LiveLR.grows {σ σ' : DS A.C} {g g' : A.G} {h : Handle} (hg : A.Grows σ g σ' g') (hh : LiveLR A σ h) :
    LiveLR A σ' h := ⟨A.live_grows hg hh.1, A.lvl_grows hg hh.2⟩

/-- R copy of `CVLive.grows` (the marking resolve step). -/
theorem CVLiveR.grows {σ σ' : DS A.C} {g g' : A.G} {cv : CValH} (hg : A.Grows σ g σ' g') (hh : CVLiveR A σ cv) :
    CVLiveR A σ' cv := ⟨LiveNR.grows A hg hh.1, LiveER.grows A hg hh.2⟩

/-- R copy of `ArmsI.toIface` (the marking resolve step). -/
def ArmsIR.toIface : ConLecheX86.Prove.F9.Decl.Iface where
  P := A.P
  G := A.G
  V := A.V
  top := A.top
  VR := A.VR
  v_top := A.v_top
  DeclAt d k r := RecAt d.dw d.bw d.top k r
  tagOf := declTag
  tag_byte _ _ _ h := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  Acc := A.Acc
  basis_stable := A.basis_stable
  Live := A.RL
  live_kind := A.rl_kind
  Own σ r := ConLecheX86.F2.Prove.F1.Masks.OwnRec (A.C.store σ.core) r
  own_grows := A.own_grows
  Grows := A.Grows
  cur σ := σ.cur
  CurOK := A.CurOK
  cur_lt _ _ h := A.cur_lt h
  cur_grows _ _ _ _ h hg he := A.cur_grows h hg he
  cur_gate _ _ _ h := pinC_cur h
  LoOK := A.LoOK
  lo_grows := A.lo_grows
  Inv := A.Inv
  inv_of := A.inv_of

/-- R copy of `AArgs` (the marking resolve step). -/
structure AArgsR (α : Type) where
  S : BitVec 64
  B : BitVec 64
  d : DeclImg
  σ : DS A.C
  g : A.G
  lo : BitVec 64
  a : α

/-- R copy of `ASig` (the marking resolve step). -/
structure ASigR (α β : Type) where
  regs : AArgsR A α → MachineData → Prop
  res : β → DS A.C → MachineData → Prop
  need : Nat := 0

/-- R copy of `amC` (the marking resolve step). -/
def amCR {α β : Type} (sig : ASigR A α β) (m : AArgsR A α → Except Exit (β × DS A.C)) :
    Contract (AArgsR A α) where
  pre x t := ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ sig.regs x t ∧
    A.LoOK x.g x.lo ∧ x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ v : β, ∃∗ p : DS A.C × A.G, ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 s ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
    (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := GiveUpAt t a s
  acc x t := (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- R copy of `resHL` (the marking resolve step). -/
def resHLR (v : Handle) (σ' : DS A.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveLR A σ' v

/-- R copy of `resHE` (the marking resolve step). -/
def resHER (v : Handle) (σ' : DS A.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveER A σ' v

/-- R copy of `stO` (the marking resolve step). -/
abbrev stOR (σ : DS A.C) : Store := A.C.store σ.core

/-- R copy of `fvx` (the marking resolve step). -/
abbrev fvxR {α : Type} (x : AArgsR A α) : EnvV := A.fv x.σ x.g

def regsNLTR (x : AArgsR A CvL) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a.cv.name ∧ t.regs.rsi.toBitVec = x.a.L ∧
    t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧ A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ CVLiveR A x.σ x.a.cv ∧
    ((A.C.store x.σ.core).decNs x.a.cv.lps).isSome

def regsQNLTR (x : AArgsR A (QuotKind × CvL)) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = quotCode x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2.cv.name ∧
    t.regs.rdx.toBitVec = x.a.2.L ∧ t.regs.rcx.toBitVec.toNat = x.a.2.cv.type ∧
    A.LpsL x.S x.B x.d x.a.2.L x.a.2.cv.lps ∧ CVLiveR A x.σ x.a.2.cv ∧
    ((A.C.store x.σ.core).decNs x.a.2.cv.lps).isSome

/-- R copy of `regsHN` (the marking resolve step). -/
def regsHNR (x : AArgsR A Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ LiveNR A x.σ x.a

def regsHER (x : AArgsR A Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ LiveER A x.σ x.a

/-- R copy of `RecOK` (the marking resolve step). -/
def RecOKR (d : DeclImg) (σ : DS A.C) (x : RecK) : Prop :=
  x.k < d.n ∧ ConLecheX86.Prove.F9.Decl.DeclShape d ∧ RecAt d.dw d.bw d.top x.k x.r ∧ RecLiveR A σ x.r

/-- R copy of `regsK` (the marking resolve step). -/
def regsKR (x : AArgsR A RecK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.k ∧ x.a.k < 2 ^ 32 ∧ RecOKR A x.d x.σ x.a

/-- R copy of `regsD` (the marking resolve step). -/
def regsDR (x : AArgsR A RecK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k) ∧ x.a.k < 2 ^ 32 ∧ RecOKR A x.d x.σ x.a

section Callees

/-- R copy of `envFindC` (the marking resolve step). -/
def envFindCR : Contract (AArgsR A Handle) :=
  amCR A { regs := regsHNR A, res := resNZ, need := calleeNeed }
    (fun x => .ok (((fvxR A x).findV (stOR A x.σ) x.a).isSome, x.σ))

/-- R copy of `litShapeC` (the marking resolve step). -/
def litShapeCR : Contract (AArgsR A CvL) :=
  amCR A { regs := regsNLTR A, res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.litShapeOkH (stOR A x.σ) (fvxR A x).wk x.a.cv) x.σ)

/-- R copy of `lpsNodupC` (the marking resolve step). -/
def lpsNodupCR : Contract (AArgsR A CvL) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec = x.a.L + 4#64 ∧
        t.regs.rsi.toBitVec.toNat = x.a.cv.lps.length ∧ A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ CVLiveR A x.σ x.a.cv
      res := resZ, need := calleeNeed }
    (fun x => .ok (A.K.nodupH x.a.cv.lps, x.σ))

def hlbCR : Contract (AArgsR A Handle) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec = 0#64 ∧ t.regs.rsi.toBitVec = 4294967295#64 ∧
        t.regs.rdx.toBitVec.toNat = x.a ∧ LiveER A x.σ x.a
      res := resZ, need := calleeNeed }
    (fun x => .ok (A.hlb (stOR A x.σ) x.a, x.σ))

def allLPCR : Contract (AArgsR A LpsE) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec = x.a.L ∧
        t.regs.rsi.toBitVec.toNat = x.a.e ∧ A.LpsL x.S x.B x.d x.a.L x.a.lps ∧ LiveER A x.σ x.a.e
      res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.allLPDefinedH (stOR A x.σ) x.a.lps x.a.e) x.σ)

def resolveCR : Contract (AArgsR A Handle) :=
  amCR A { regs := regsHER A, res := resU, need := calleeNeed }
    (fun x => liftC A.C (resolveAtR A.C A.K (fvxR A x) x.a) x.σ)

/-- R copy of `inferC` (the marking resolve step). -/
def inferCR : Contract (AArgsR A Handle) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec = 0#64 ∧
        t.regs.rdx.toBitVec = 0#64 ∧ LiveER A x.σ x.a
      res := resHER A, need := 0 }
    (fun x => liftC A.C (A.C.infer (fvxR A x) 0 x.a) x.σ)

/-- The result of the inference with a wanted type: `rax` holds the handle in its lower half and the flag in bit 32. -/
def resHEWR (v : Handle × Bool) (σ' : DS A.C) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1 + v.2.toNat * 2 ^ 32 ∧ LiveER A σ' v.1

/-- `infer_body(rdi e, rsi P * 2^32, rdx 0) -> rax` at a lambda `e` with the wanted type `P`: `C.inferW`. -/
def inferWCR : Contract (AArgsR A (Handle × Handle)) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 * 2 ^ 32 ∧
        t.regs.rdx.toBitVec = 0#64 ∧ isLamH (stOR A x.σ) x.a.1 = true ∧ LiveER A x.σ x.a.1 ∧ LiveER A x.σ x.a.2
      res := resHEWR A, need := calleeNeed }
    (fun x => liftC A.C (A.C.inferW (fvxR A x) 0 x.a.1 x.a.2) x.σ)

/-- R copy of `ensureSortC` (the marking resolve step). -/
def ensureSortCR : Contract (AArgsR A Handle) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec = 0#64 ∧ LiveER A x.σ x.a
      res := resHLR A, need := calleeNeed }
    (fun x => liftC A.C (A.C.ensureSort (fvxR A x) 0 x.a) x.σ)

/-- R copy of `defeqC` (the marking resolve step). -/
def defeqCR : Contract (AArgsR A (Handle × Handle)) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 ∧
        t.regs.rdx.toBitVec = 0#64 ∧ LiveER A x.σ x.a.1 ∧ LiveER A x.σ x.a.2
      res := resZ, need := 0 }
    (fun x => liftC A.C (A.C.defeq (fvxR A x) 0 x.a.1 x.a.2) x.σ)

/-- R copy of `mkLZeroC` (the marking resolve step). -/
def mkLZeroCR : Contract (AArgsR A Unit) :=
  amCR A { regs := fun _ _ => True, res := resHLR A, need := calleeNeed }
    (fun x => match (stOR A x.σ).mkLZero2 with
      | none => .error .exhausted
      | some (z, st') => .ok (z, { x.σ with core := A.C.withStore x.σ.core st' }))

/-- R copy of `lvlEquivC` (the marking resolve step). -/
def lvlEquivCR : Contract (AArgsR A (Handle × Handle)) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 ∧
        LiveLR A x.σ x.a.1 ∧ LiveLR A x.σ x.a.2
      res := res012, need := calleeNeed }
    (fun x => liftC A.C (A.C.isEquivL x.a.1 x.a.2) x.σ)

/-- R copy of `natOpC` (the marking resolve step). -/
def natOpCR : Contract (AArgsR A RecK) :=
  amCR A
    { regs := fun x t => regsKR A x t ∧
        ∃ cv v h, x.a.r = .defnDecl cv v h ∧ natOpNamesH (fvxR A x).wk cv.name = true
      res := resU, need := calleeNeed }
    (fun x => match defnCI x.a.r with
      | some ci => liftC A.C (A.K.natOpArmH (fvxR A x).wk (fvxR A x) ci) x.σ
      | none => .error .exhausted)

def divModCR : Contract (AArgsR A RecK) :=
  amCR A
    { regs := fun x t => regsKR A x t ∧
        ∃ cv v h, x.a.r = .defnDecl cv v h ∧ natDivModNamesH (fvxR A x).wk cv.name = true
      res := resU, need := calleeNeed }
    (fun x => match defnCI x.a.r with
      | some ci => pinC A.C (A.K.divModPinH x.σ.pins x.σ.pst x.σ.inl (fvxR A x).wk (fvxR A x) ci) x.σ
      | none => .error .exhausted)

/-- R copy of `reducePinC` (the marking resolve step). -/
def reducePinCR : Contract (AArgsR A RecK) :=
  amCR A
    { regs := fun x t => regsKR A x t ∧
        ∃ cv v, x.a.r = .opaqueDecl cv v ∧ reduceOpNamesH (fvxR A x).wk cv.name = true
      res := resU, need := calleeNeed }
    (fun x => match x.a.r with
      | .opaqueDecl cv v => liftC A.C (A.K.reducePinH (fvxR A x).wk (fvxR A x) (.axiomInfo cv) v) x.σ
      | _ => .error .exhausted)

def InstallFreshR (x : AArgsR A RecK) : Prop :=
  ∀ c : CInfoH, installCI x.a.r = some c → x.σ.env.declared (A.C.store x.σ.core) c.cv.name = false

def installCR (tag : Nat) : Contract (AArgsR A RecK) :=
  amCR A { regs := fun x t => regsDR A x t ∧ declTag x.a.r = tag ∧ InstallFreshR A x ∧
            ((A.C.store x.σ.core).decD x.a.r).isSome
         , res := resU, need := calleeNeed }
    (fun x => match installCI x.a.r with
      | some ci => installH A.C ci x.σ
      | none => .error .exhausted)

/-- R copy of `installQuotC` (the marking resolve step). -/
def installQuotCR : Contract (AArgsR A QRec) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k) ∧ x.a.k < 2 ^ 32 ∧
        RecOKR A x.d x.σ ⟨x.a.k, x.a.r⟩ ∧ t.regs.rsi.toBitVec.toNat = quotCode x.a.q ∧
        (x.a.r = .quotDecl x.a.q x.a.cv ∨ (x.a.q = .sound ∧ x.a.r = .axiomDecl x.a.cv)) ∧
        A.K.quotPinHitH (stOR A x.σ) x.a.q x.a.cv = some true ∧
        A.K.quotPredsOkH (stOR A x.σ) (fvxR A x).wk (fvxR A x) x.a.q = some true ∧
        A.K.quotFormOkH (stOR A x.σ) (fvxR A x).wk (fvxR A x) x.a.q x.a.cv = some true
      res := resU, need := calleeNeed }
    (fun x => match A.K.quotAtH (stOR A x.σ) x.a.q x.a.cv with
      | none => .error .exhausted
      | some (c, st1) => installBasisH A.C c { x.σ with core := A.C.withStore x.σ.core st1 })

def stdAxCR : Contract (AArgsR A CvL) :=
  amCR A { regs := regsNLTR A, res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.stdAxiomOkH (stOR A x.σ) (fvxR A x).wk (fvxR A x) x.a.cv) x.σ)

def trustCR : Contract (AArgsR A CvL) :=
  amCR A { regs := regsNLTR A, res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.trustCompilerOkH (stOR A x.σ) (fvxR A x).wk (fvxR A x) x.a.cv) x.σ)

def ofRedCR : Contract (AArgsR A CvL) :=
  amCR A { regs := regsNLTR A, res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.ofReduceAxOkH (stOR A x.σ) (fvxR A x).wk (fvxR A x) x.a.cv) x.σ)

def quotPinCR : Contract (AArgsR A (QuotKind × CvL)) :=
  amCR A { regs := regsQNLTR A, res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.quotPinHitH (stOR A x.σ) x.a.1 x.a.2.cv) x.σ)

/-- R copy of `quotPredsC` (the marking resolve step). -/
def quotPredsCR : Contract (AArgsR A QuotKind) :=
  amCR A { regs := fun x t => t.regs.rdi.toBitVec.toNat = quotCode x.a, res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.quotPredsOkH (stOR A x.σ) (fvxR A x).wk (fvxR A x) x.a) x.σ)

def quotFormCR : Contract (AArgsR A (QuotKind × CvL)) :=
  amCR A { regs := regsQNLTR A, res := resZ, need := calleeNeed }
    (fun x => pureChk (A.K.quotFormOkH (stOR A x.σ) (fvxR A x).wk (fvxR A x) x.a.1 x.a.2.cv) x.σ)

end Callees

section Own

/-- R copy of `ccvC` (the marking resolve step). -/
def ccvCR : Contract (AArgsR A CcvArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.cv.name ∧
        t.regs.rsi.toBitVec = x.a.L ∧ t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧
        t.regs.rcx.toBitVec.toNat = x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat ∧
        A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ CVLiveR A x.σ x.a.cv ∧ ((A.C.store x.σ.core).decNs x.a.cv.lps).isSome
      res := resU, need := ccvNeed }
    (fun x => liftC A.C (checkConstantValAtR A.C A.K (fvxR A x) x.a.cv x.a.aO x.a.aR x.a.aS) x.σ)

def pcCR : Contract (AArgsR A CValH) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.type ∧ LiveER A x.σ x.a.type
      res := resU, need := pcNeed }
    (fun x => propMF2 A.C x.a x.σ)

def qaCR : Contract (AArgsR A QRec) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = quotCode x.a.q ∧
        t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.k ∧ x.a.k < 2 ^ 32 ∧ RecOKR A x.d x.σ ⟨x.a.k, x.a.r⟩ ∧
        (x.a.r = .quotDecl x.a.q x.a.cv ∨ (x.a.q = .sound ∧ x.a.r = .axiomDecl x.a.cv)) ∧
        ((A.C.store x.σ.core).decNs x.a.cv.lps).isSome
      res := resU, need := qaNeed }
    (fun x => quotM A.C A.K x.a.q x.a.cv x.σ)

/-- R copy of `armC` (the marking resolve step). -/
abbrev armCR (tag : Nat) := ConLecheX86.Prove.F9.Decl.kindC A.toIface (some tag)

/-- R copy of `AtDecl` (the marking resolve step). -/
def AtDeclR : Prop := ∀ σ g, A.fv σ g = view σ

/-- R copy of `KeepsDecl` (the marking resolve step). -/
def KeepsDeclR : Prop :=
  (∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (checkConstantValAtR A.C A.K V cv aO aR aS) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (cv : CValH) (v : Handle) (σ σ' : DS A.C) (u : Unit),
      valueMR A.C A.K cv v σ = .ok (u, σ') → (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (cv : CValH) (σ σ' : DS A.C) (u : Unit),
      propMF2 A.C cv σ = .ok (u, σ') → (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (A.K.natOpArmH wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (v : Handle) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (A.K.reducePinH wk V ci v) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      pinC A.C (A.K.divModPinH σ.pins σ.pst σ.inl wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      liftC A.C (A.K.byteOpArmH wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env) ∧
  (∀ (wk : Wk) (V : EnvV) (ci : CInfoH) (σ σ' : DS A.C) (u : Unit),
      pinC A.C (A.K.ofListGateH σ.pins σ.pst σ.inl wk V ci) σ = .ok (u, σ') →
      (A.C.store σ'.core).decl = (A.C.store σ.core).decl ∧ σ'.env = σ.env)

end Own

end

end ConLecheX86.F2.Prove.F9.Arms
