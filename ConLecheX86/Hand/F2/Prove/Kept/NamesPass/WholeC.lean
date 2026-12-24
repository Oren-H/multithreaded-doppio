import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Whole
import ConLecheX86.M4a.ResWalk
import ConLecheX86.F2.Store.StretchW2
import ConLecheX86.Hand.Compose.LaterLend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Lp (PsOK names)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeImg)
open ConLecheX86.F2.Prove.View.WholeM (WholeCells WholeRep WholeAcc)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords)
open ConLecheX86.Prove.Store (StoreImg2)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesPass

variable [XHost]

/-- The ghost of a call: the image, the model's state, the list's words, the stack (`names_consts`' ghost), the cursor and the two roots. -/
structure PWArgs where
  w : WArgsN
  cur : Nat
  t : Handle
  v : Handle

/-- The image after the call: the level names' tables `f'`, the list `l'`. -/
def nlImg (x : WholeImg) (f' : FrLpu.Img) (l' : FrLater.Img) : WholeImg :=
  { x with kept := ConLecheX86.Hand.Compose.LaterKept.keptL (ConLecheX86.Hand.Compose.LpuKept.keptU x.kept x.kept.gen x.kept.walk f') l' }

/-- **What the call leaves**: the representation of the same state. -/
structure PwLeft (M : LMap) (L2 : Lim2) (y : PWArgs) (f' : FrLpu.Img) (l' : FrLater.Img) : Prop where
  rep : WholeRep M L2 y.w.fe (nlImg y.w.x f' l') y.w.σ
  same : FrLpu.Same y.w.x.kept.mem.fr.lpu f'
  later : FrLater.Same y.w.x.kept.mem.fr.later l'

/-- The cells of a call: the image, the stack's limit, the area below `p`. -/
def PWCells (M : LMap) (y : PWArgs) (x : WholeImg) (p : BitVec 64) : SepProp :=
  WholeCells M y.w.S y.w.B x ∗ (((y.w.S + 56#64) ↦₆₄ y.w.lim) ∗ memRegion y.w.lo (p.toNat - y.w.lo.toNat))

/-- **The contract of `names_pass`** over the whole image, at the map `M`. -/
def passWholeC (M : LMap) (L2 : Lim2) : Contract PWArgs where
  pre y t := PWCells M y y.w.x t.regs.rsp.toBitVec
  args y t := t.regs.r14.toBitVec = y.w.S ∧ t.regs.r15.toBitVec = y.w.B ∧ (t.regs.rdx.toBitVec.toNat = y.t ∧ t.regs.rcx.toBitVec.toNat = y.v ∧ t.regs.r8.toBitVec.toNat ≤ 1) ∧
    WholeRep M L2 y.w.fe y.w.x y.w.σ ∧ (y.w.σ.store.decodeE y.t).isSome = true ∧ (y.w.σ.store.decodeE y.v).isSome = true ∧
    y.w.lo.toNat + 48 ≤ y.w.lim.toNat ∧ y.w.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat
  post y t s := ∃∗ b : Bool, ∃∗ p : FrLpu.Img × FrLater.Img, ⌜PwLeft M L2 y p.1 p.2 ∧ (b = true → t.regs.r8.toBitVec.toNat = 1) ∧ s.regs.rax.toBitVec.toNat = 8 * b.toNat⌝ ∗
    PWCells M y (nlImg y.w.x p.1 p.2) t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc y t := WholeAcc M y.w.S y.w.B y.w.x ∧ StackArea y.w.lo t.regs.rsp.toBitVec

end ConLecheX86.Hand.F2.Prove.Kept.NamesPass
