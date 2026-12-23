import ConLecheX86.Prove.F9.PinsC.ReducePin

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt)

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## The ghost values and the cuts -/

structure KG (T : Tables) where
  b : Bool
  cv : CValH
  v : Handle
  x0 : QX T
  F0 : SepProp

/-- The cuts. `xc`: the helpers' cells now (a check step of `x0`); `cN`: the element inductive's record that
`env_find` found; `σ1 g1`: the state and layout after `defeq(value, pin, 0)`; `x1 F1`: the split of the view
there; `x2`: the helpers' cells after `st_mk_app` (a store step of `x1`); `vx`: the node it made. -/
inductive KCut [XHost] (A : ArmsI) (T : Tables) : Type where
  | entry
  | stored (q : KG T)
  | find (q : KG T) (xc : QX T)
  | guard (q : KG T) (xc : QX T) (cN : CInfoH)
  | val (q : KG T) (xc : QX T) (cN : CInfoH)
  | app (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp)
  | id (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp) (x2 : QX T) (vx : Handle)

variable [XHost] (A : ArmsI)

def KCall {T : Tables} (x : AArgs A RecK) (t : MachineData) (q : KG T) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ x.a.k < 2 ^ 32 ∧ RecOK A x.d x.σ x.a ∧
    x.a.r = .opaqueDecl q.cv q.v ∧ reduceOpNamesH (fvx A x).wk q.cv.name = true ∧ A.LoOK x.g x.lo ∧
    x.lo.toNat + calleeNeed ≤ t.regs.rsp.toBitVec.toNat ∧ (A.Acc x.S x.B ∧ DeclAcc x.S x.d) ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

def KRegs {T : Tables} (x : AArgs A RecK) (t s : MachineData) (q : KG T) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k) ∧
    s.regs.r12.toBitVec = (if q.b then 1#64 else 0#64) ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 q.v ∧ q.v < 2 ^ 32 ∧ KCall A x t q

/-- The facts of a split of the view at `σ g` into the helpers' cells `x0` and the rest `F0` (`PinsCI.split`'s,
the entailment left out: it is used where the split is made). -/
def SplitOK {T : Tables} (x : AArgs A RecK) (σ : DS A.C) (g : A.G) (x0 : QX T) (F0 : SepProp) : Prop :=
  x0.S = x.S ∧ x0.B = x.B ∧ x0.st = stO A σ ∧ x0.V = A.fv σ g ∧ x0.lo = x.lo ∧ QRep x0 ∧ QAcc x0 ∧
    (∀ x' : QX T, CheckStep x0 x' → QRep x' →
      ∃ g', (QCells x' ∗ F0 ⊢ A.V x.S x.B σ g') ∧ A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧ A.LoOK g' x.lo) ∧
    (∀ x' : QX T, MakeStep x0 x' → QRep x' →
      ∃ g', (QCells x' ∗ F0 ⊢ A.V x.S x.B (withSt A σ x'.st) g') ∧ A.Grows σ g (withSt A σ x'.st) g' ∧
        A.fv (withSt A σ x'.st) g' = A.fv σ g ∧ A.LoOK g' x.lo) ∧
    VHeld A x.S x.B σ g

/-- The stack at every cut after the entry (`r` = its `rsp`): the return slot, the pushed `rbx r12 r13`, the stack
area below them. -/
def KStack (x : AArgs A RecK) (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    (r ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- The memory at a cut after the entry, with the view's part `W` (split or whole). -/
def KMem (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (W : SepProp) : SepProp :=
  KStack A x ra t r ∗ ((DeclCells x.S x.d ∗ W) ∗ R)

abbrev nameW (x : AArgs A RecK) : BitVec 32 := (x.d.dw.getD (4 * x.a.k + 1) 0#64).extractLsb' 0 32

/-- What the checks established, up to and including the element's pin (`checkReducePinH_of`'s (1), (2)). -/
def ChkEl {T : Tables} (q : KG T) (cN : CInfoH) : Prop :=
  pinMatchesM q.x0.hs (pOp q.b) q.cv.name q.cv.type q.cv.lps = true ∧
    q.x0.V.findV q.x0.st (hslot q.x0.hs (sEl q.b)) = some cN ∧ ckOf cN = 4 ∧
    pinMatchesM q.x0.hs (pEl q.b) cN.cv.name cN.cv.type cN.cv.lps = true

/-- **The table.** -/
def kcuts {T : Tables} (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (KCut A T) where
  lab
    | .entry => "reduce_pin"
    | .stored .. => "reduce_pin__stored"
    | .find .. => "reduce_pin__elem_find"
    | .guard .. => "reduce_pin__guard"
    | .val .. => "reduce_pin__val"
    | .app .. => "reduce_pin__app"
    | .id .. => "reduce_pin__id"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (reducePinC A).args x s ∧ (reducePinC A).acc x s
    | .stored q => fun s => KRegs A x t s q ∧ SplitOK A x x.σ x.g q.x0 q.F0 ∧
        s.regs.rdi.toBitVec = BitVec.setWidth 64 (nameW A x) ∧
        s.regs.rcx.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * pOp q.b)
    | .find q xc => fun s => KRegs A x t s q ∧ SplitOK A x x.σ x.g q.x0 q.F0 ∧ CheckStep q.x0 xc ∧ QRep xc ∧
        pinMatchesM q.x0.hs (pOp q.b) q.cv.name q.cv.type q.cv.lps = true ∧
        s.regs.rdi.toBitVec = BitVec.setWidth 64 (q.x0.hs.getD (sEl q.b) 0#32)
    | .guard q xc cN => fun s => KRegs A x t s q ∧ SplitOK A x x.σ x.g q.x0 q.F0 ∧ CheckStep q.x0 xc ∧ QRep xc ∧
        ChkEl q cN ∧ s.regs.rdi.toBitVec = BitVec.setWidth 64 (q.x0.hs.getD (sVal q.b) 0#32)
    | .val q xc cN => fun s => KRegs A x t s q ∧ SplitOK A x x.σ x.g q.x0 q.F0 ∧ CheckStep q.x0 xc ∧ QRep xc ∧
        ChkEl q cN ∧ termGuardM q.x0 (hslot q.x0.hs (sVal q.b)) = some true ∧
        s.regs.rdi.toBitVec = BitVec.ofNat 64 q.v ∧
        s.regs.rsi.toBitVec = BitVec.setWidth 64 (q.x0.hs.getD (sVal q.b) 0#32)
    | .app q cN σ1 g1 x1 F1 => fun s => KRegs A x t s q ∧ SplitOK A x x.σ x.g q.x0 q.F0 ∧ ChkEl q cN ∧
        termGuardM q.x0 (hslot q.x0.hs (sVal q.b)) = some true ∧
        liftC A.C (A.C.defeq (A.fv x.σ x.g) 0 q.v (hslot q.x0.hs (sVal q.b))) x.σ = .ok (true, σ1) ∧
        A.Grows x.σ x.g σ1 g1 ∧ A.LoOK g1 x.lo ∧ A.fv σ1 g1 = A.fv x.σ x.g ∧ SplitOK A x σ1 g1 x1 F1 ∧
        s.regs.rdi.toBitVec = BitVec.ofNat 64 q.v ∧
        s.regs.rsi.toBitVec = BitVec.setWidth 64 (x1.hs.getD (sCv q.b) 0#32)
    | .id q cN σ1 g1 x1 F1 x2 vx => fun s => KRegs A x t s q ∧ SplitOK A x x.σ x.g q.x0 q.F0 ∧ ChkEl q cN ∧
        termGuardM q.x0 (hslot q.x0.hs (sVal q.b)) = some true ∧
        liftC A.C (A.C.defeq (A.fv x.σ x.g) 0 q.v (hslot q.x0.hs (sVal q.b))) x.σ = .ok (true, σ1) ∧
        A.Grows x.σ x.g σ1 g1 ∧ A.LoOK g1 x.lo ∧ A.fv σ1 g1 = A.fv x.σ x.g ∧ SplitOK A x σ1 g1 x1 F1 ∧
        MakeStep x1 x2 ∧ QRep x2 ∧ x1.st.mkApp q.v (hslot x1.hs (sCv q.b)) = some (vx, x2.st) ∧
        s.regs.rdi.toBitVec.toNat = vx ∧
        s.regs.rsi.toBitVec = BitVec.setWidth 64 (x1.hs.getD (sCv q.b) 0#32)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((reducePinC A).pre x t.noMem ∗ R))
    | .stored q => fun s => SepProp.Satisfies (KMem A x R ra t s.regs.rsp.toBitVec (QCells q.x0 ∗ q.F0))
    | .find q xc => fun s => SepProp.Satisfies (KMem A x R ra t s.regs.rsp.toBitVec (QCells xc ∗ q.F0))
    | .guard q xc _ => fun s => SepProp.Satisfies (KMem A x R ra t s.regs.rsp.toBitVec (QCells xc ∗ q.F0))
    | .val q xc _ => fun s => SepProp.Satisfies (KMem A x R ra t s.regs.rsp.toBitVec (QCells xc ∗ q.F0))
    | .app _ _ _ _ x1 F1 => fun s => SepProp.Satisfies (KMem A x R ra t s.regs.rsp.toBitVec (QCells x1 ∗ F1))
    | .id _ _ _ _ _ F1 x2 _ => fun s => SepProp.Satisfies (KMem A x R ra t s.regs.rsp.toBitVec (QCells x2 ∗ F1))
  meas
    | .entry => fun _ => 7
    | .stored .. => fun _ => 6
    | .find .. => fun _ => 5
    | .guard .. => fun _ => 4
    | .val .. => fun _ => 3
    | .app .. => fun _ => 2
    | .id .. => fun _ => 1

/-! ## The hypotheses of every region (the theorem's, `reduce_pin_meets`) -/

structure RPH (T : Tables) : Prop where
  hT : TablesKeep T
  hP : PinsCI A T
  hfv : AtDecl A
  hK : ∀ wk V ci v, A.K.reducePinH wk V ci v = NatPins.checkReducePinH A.C V ci ci.cv.name v
  hL : CoreLaws A.C
  hQM : MkQ T
  hR : RecFacts A
  hPM : pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches")
  hEF : envFindC.Meets 0 (Kraken.Labels.label! "env_find")
  hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard")
  hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq")
  hM : MkApp.mkAppC.Meets 0 (Kraken.Labels.label! "st_mk_app")

theorem RPH.hTop {A : ArmsI} {T : Tables} (_H : RPH A T) :
    ∀ x : AArgs A RecK, RecOK A x.d x.σ x.a → x.d.top ≤ x.d.bw.length := by
  intro x h
  obtain ⟨-, hshape, -, -⟩ := h
  obtain ⟨-, -, -, -, htop, -, -⟩ := hshape
  exact htop

section Regions

variable {A} {k : Nat} (hk : XInfixAt code k) {T : Tables} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

/-- The post of every region: the contract's outcome at the call. -/
abbrev KPost : MachineState → Prop := (reducePinC A).Outcome 0 x R ra t

end Regions

end ConLecheX86.Prove.F9.PinsC.ReducePin
