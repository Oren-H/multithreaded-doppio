import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.M4a.NatPins
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.F7.LitSlots
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Hand.Kept.NumTab

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

/-! ## The cells -/

/-- The ghost of the helpers' cells over the other-tables view `T`. -/
structure QX (T : Tables2) where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg2
  tv : T.Img
  V : EnvV
  env : Env
  e : EnvImg
  hs : List (BitVec 32)
  f : Nat
  lim : BitVec 64
  gen : BitVec 32
  wb : BitVec 64
  ws : List (BitVec 64)
  lo : BitVec 64
  /-- the word `S_LIT_RES` -/
  lr : BitVec 64
  num : ConLecheX86.F2.Prove.Walk.Wn.NumK

@[irreducible] def MemoCells (S : BitVec 64) (c : ConLecheX86.F2.Prove.Walk.Wn.NumK) : SepProp := ConLecheX86.F2.Prove.Walk.Wn.NumCells S c.1 ∗ memRegion (S + 3920#64) 8

theorem memoCells_eq (S : BitVec 64) (c : ConLecheX86.F2.Prove.Walk.Wn.NumK) : MemoCells S c = ConLecheX86.F2.Prove.Walk.Wn.NumCells S c.1 ∗ memRegion (S + 3920#64) 8 := by unfold MemoCells; rfl

/-- **The helpers' cells.** -/
def QCells {T : Tables2} (x : QX T) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ T.cells x.S x.tv ∗ EnvCells x.S x.e ∗ FuelCell x.S x.f ∗ LimitCell x.S x.lim ∗
    HCells x.S x.hs ∗ WalkArea x.S x.gen x.wb x.ws ∗ ConLecheX86.Prove.Store.LitCell x.S x.lr ∗ MemoCells x.S x.num

/-- **What the images stand for.** -/
structure QRep {T : Tables2} (x : QX T) : Prop where
  img : StoreImgOK2 x.st x.img
  tab : T.ok x.st x.img x.tv
  env : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e
  okv : EnvOKV x.st x.V x.env
  pins : PinsOK x.st x.hs
  fuel : x.f < 2 ^ 64
  slack : x.lo.toNat + cSlack ≤ x.lim.toNat
  wlen : x.ws.length = ConLecheX86.Prove.Walk.aWords
  wfit : x.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64
  stamps : ConLecheX86.Prove.Walk.StampsLe x.gen x.ws
  /-- the bits of `S_LIT_RES` say which names of the literals the table holds. -/
  lit : ConLecheX86.Prove.F7.LitOk.LitBasis x.st x.V x.lr x.hs
  /-- nothing of the core is open (the slots of equations and certificates hold variables) -/
  closed : x.st.ctx = []
  res : ConLecheX86.Prove.View.RBase x.st x.V

/-- **The literal word's meaning reads the store's declaration words only**: it holds at every store with the same. -/
theorem litBasis_of_decl {st st' : Store} {V : EnvV} {lr : BitVec 64} {hs : List (BitVec 32)}
    (hd : st'.decl = st.decl) (h : ConLecheX86.Prove.F7.LitOk.LitBasis st V lr hs) :
    ConLecheX86.Prove.F7.LitOk.LitBasis st' V lr hs := by
  have e : ∀ n, V.base.findH st' n = V.base.findH st n := fun n => by
    unfold EnvT.findH Store.declOf; rw [hd]
  have ef : ∀ sl, ConLecheX86.Prove.F7.LitOk.foundBase st' V hs sl = ConLecheX86.Prove.F7.LitOk.foundBase st V hs sl :=
    fun sl => by simp only [ConLecheX86.Prove.F7.LitOk.foundBase, e]
  exact ⟨h.1.trans (ef _).symm, h.2.trans (by rw [ef, ef])⟩

/-- **The access facts of the cells**. -/
def QAcc [XHost] {T : Tables2} (x : QX T) : Prop :=
  StoreAcc2 x.B x.S x.img ∧ T.acc x.S x.tv ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    WrOK x.wb (8 * ConLecheX86.Prove.Walk.aWords) ∧ ConLecheX86.F2.Prove.Walk.Wn.NumAcc x.S

def CheckStep {T : Tables2} (x x' : QX T) : Prop :=
  x'.S = x.S ∧ x'.B = x.B ∧ x'.st = x.st ∧ x'.img = x.img ∧ x'.tv = x.tv ∧ x'.V = x.V ∧ x'.env = x.env ∧
    x'.e = x.e ∧ x'.hs = x.hs ∧ x'.f ≤ x.f ∧ x'.lim = x.lim ∧ x'.wb = x.wb ∧ x'.lo = x.lo ∧ x'.lr = x.lr

def cacheWordsQ2 (v : Node) : List Nat := if v.small then [] else ConLecheX86.Prove.F9.PinsC.cacheWordsQ v

def StoreStepQ (st st' : Store) (img img' : StoreImg2) : Prop :=
  st.Ext st' ∧ Grow2 img img' ∧ (∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
    ∀ w ∈ cacheWordsQ2 ent.node, u64At img'.us (h + 2 * w) = 0#64) ∧ st'.decl = st.decl ∧
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes ∧ ConLecheX86.Prove.View.StoreStepR st st' ∧
    (ConLecheX86.Model.Store.PadsOK2 st img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us)

/-- **A store function's step**: as `CheckStep` but the store and the images of the store and the other tables
grow (`StoreStepQ`); the other tables' access facts are kept. -/
def MakeStep {T : Tables2} (x x' : QX T) : Prop :=
  x'.S = x.S ∧ x'.B = x.B ∧ StoreStepQ x.st x'.st x.img x'.img ∧ x'.V = x.V ∧ x'.env = x.env ∧
    x'.e = x.e ∧ x'.hs = x.hs ∧ x'.f ≤ x.f ∧ x'.lim = x.lim ∧ x'.wb = x.wb ∧ x'.lo = x.lo ∧
    (T.acc x.S x.tv → T.acc x'.S x'.tv) ∧ x'.lr = x.lr

/-! ## The two forms -/

/-- A helper's signature: its argument registers and what they mean in the state, its extra cells (handed over and
back unchanged) and their access facts, the stack bytes it uses below `rsp` without a guard. -/
structure QSig (T : Tables2) (α : Type) where
  regs : QX T → α → MachineData → Prop
  xcells : α → SepProp := fun _ => emp
  xacc : α → Prop := fun _ => True
  need : Nat := 0

/-- The ghost of a call. -/
structure QArgs (T : Tables2) (α : Type) where
  x : QX T
  a : α

variable [XHost]

/-- **THE FORM OF A CHECK** (`m`: the model's answer on the cells' state; `none` = the model gives up). -/
def qC {T : Tables2} {α : Type} (sig : QSig T α) (m : QX T → α → Option Bool) : Contract (QArgs T α) where
  pre c t := QCells c.x ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)
  args c t := t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧ sig.regs c.x c.a t ∧ QRep c.x ∧
    c.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post c t _ := ∃∗ x' : QX T, ⌜CheckStep c.x x' ∧ QRep x'⌝ ∗
    (QCells x' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))
  res c _ s := ∃ b, m c.x c.a = some b ∧ resB b s
  ends _ t a s := GiveUpAt t a s
  acc c t := QAcc c.x ∧ sig.xacc c.a ∧ StackArea c.x.lo t.regs.rsp.toBitVec

def sC {T : Tables2} {α : Type} (sig : QSig T α) (m : QX T → α → Option (Handle × Store)) :
    Contract (QArgs T α) where
  pre c t := QCells c.x ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)
  args c t := t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧ sig.regs c.x c.a t ∧ QRep c.x ∧
    c.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post c t s := ∃∗ x' : QX T, ⌜MakeStep c.x x' ∧ QRep x' ∧
      m c.x c.a = some (s.regs.rax.toBitVec.toNat, x'.st)⌝ ∗
    (QCells x' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))
  res _ _ _ := True
  ends _ t a s := GiveUpAt t a s
  acc c t := QAcc c.x ∧ sig.xacc c.a ∧ StackArea c.x.lo t.regs.rsp.toBitVec

/-! ## The models the checks are stated against (on the cells' state) -/

/-- The literal flags of the view (con-leche's `natLitSupported`-free lookups the walk uses: M4a's `natLitH`,
`litFlagsH`: of a string and of a byte array). -/
def litN {T : Tables2} (x : QX T) : Bool := ConLecheX86.Model.natLitH x.st x.V x.V.wk
def litS {T : Tables2} (x : QX T) : Bool × Bool := ConLecheX86.Model.litFlagsH x.st x.V x.V.wk

/-- **`consts_resolve`'s model**. -/
def crM {T : Tables2} (x : QX T) (h : Handle) : Option Bool :=
  constsResolveH x.st x.V (litN x) (litS x) h

/-- **`pin_term_guard`'s model** (NatPins' `termGuardH` on the cells' state, the walk at the call's view): a give-up
at a saturated range, else the range 0, no free variable, no level parameter, and `consts_resolve`. -/
def termGuardM {T : Tables2} (x : QX T) (e : Handle) : Option Bool :=
  if x.st.lbr e = satLbr then none
  else if x.st.lbr e = 0 ∧ x.st.hasFV e = false ∧ x.st.hasLP e = false then crM x e
  else some false

/-- **`nat_shape`'s model**: one lookup at the view, then the kind (`kd = 0`: any), the type by handle,
the level parameters empty (`lp = 0`: not asked). -/
def natShapeM {T : Tables2} (x : QX T) (n kd t lp : Nat) : Bool :=
  match x.V.findV x.st n with
  | some ci => decide ((kd = 0 ∨ ckOf ci = kd) ∧ ci.cv.type = t ∧ (lp = 0 ∨ ci.cv.lps = []))
  | none => false

/-! ## The helpers' contracts (and the stated contract of `consts_resolve`, a callee) -/

def sigE (T : Tables2) : QSig T Handle where
  regs x e t := t.regs.rdi.toBitVec.toNat = e ∧ ∃ v, x.st.node? e = some (.e v)
  need := 64

def crC (T : Tables2) : Contract (QArgs T Handle) := qC (sigE T) (fun x e => crM x e)

/-- **`pin_term_guard`**. -/
def termGuardC (T : Tables2) : Contract (QArgs T Handle) := qC (sigE T) (fun x e => termGuardM x e)

/-- `nat_shape(rdi = n, rsi = kd, rdx = t, rcx = lp)`: a name node, a kind code, an expression handle, 0 or 1. -/
def sigNS (T : Tables2) : QSig T NSArgs where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ (∃ v, x.st.node? a.n = some (.n v)) ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 a.kd ∧ a.kd < 2 ^ 32 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 a.t ∧
    a.t < 2 ^ 32 ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 a.lp ∧ a.lp ≤ 1
  need := 32

/-- **`nat_shape`**: gives up only through `env_find`. -/
def natShapeC (T : Tables2) : Contract (QArgs T NSArgs) :=
  qC (sigNS T) (fun x a => some (natShapeM x a.n a.kd a.t a.lp))

/-- `subst_const0(rdi = n, rsi = r, rdx = e)`: handles, zero-extended; `e` a node of the store, `r` an expression
node. -/
def sigSC0 (T : Tables2) : QSig T SC0Args where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ t.regs.rsi.toBitVec.toNat = a.r ∧
    t.regs.rdx.toBitVec.toNat = a.e ∧ a.n < 2 ^ 32 ∧ a.r < 2 ^ 32 ∧ (∃ ent, x.st.nodes[a.e]? = some ent) ∧
    ∃ v, x.st.node? a.r = some (.e v)

/-- **`subst_const0`**. -/
def substConst0C (T : Tables2) : Contract (QArgs T SC0Args) :=
  sC (sigSC0 T) (fun x a => ConLecheX86.Model.NatPins.substConst0HF2 a.n a.r x.st a.e)

/-! ## `pin_matches` (a leaf over its own cells, in `lps_eq`'s form) -/

end ConLecheX86.F2.Prove.F9.PinsC
