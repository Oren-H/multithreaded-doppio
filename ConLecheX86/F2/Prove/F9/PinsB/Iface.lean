import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.M4a.NamesLink
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinsB (LimitCell cSlack HCells LList CvA resB)

/-- The ghost values every check is handed: `S` (`r14`), `B` (`r15`), the store and its image, the environment view,
its decode and its image, the H area's cells, the fuel word at the entry, the stack limit word, the stack area's
lowest byte. -/
structure PArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg2
  V : EnvV
  env : Env
  e : EnvImg
  hs : List (BitVec 32)
  f : Nat
  lim : BitVec 64
  lo : BitVec 64

/-- The cells of the checks' state, with the fuel word `f`. -/
def PCells (x : PArgs) (f : Nat) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs

/-- What the images stand for. -/
structure PRep (x : PArgs) : Prop where
  img : StoreImgOK2 x.st x.img
  env : EnvRep x.st x.V x.img x.e
  okv : EnvOKV x.st x.V x.env
  pins : PinsOK x.st x.hs
  fuel : x.f < 2 ^ 64
  slack : x.lo.toNat + cSlack ≤ x.lim.toNat

/-- The access facts of the checks' bytes. -/
def PAcc [XHost] (x : PArgs) : Prop :=
  StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length)

/-- A check's signature: its argument registers (and what they mean in the state), its extra cells and their access
facts, the stack bytes it needs below `rsp`. -/
structure PSig (α : Type) where
  regs : PArgs → α → MachineData → Prop
  xcells : α → SepProp := fun _ => emp
  xacc : α → Prop := fun _ => True
  need : Nat

/-- The ghost of a call: the state's, the check's own. -/
structure CArgs (α : Type) where
  x : PArgs
  a : α

/-- **The signature of the value checks** `(rdi = name, rsi = lps, rdx = type)`: `lit_shape_ok`, `std_axiom_ok`,
`trust_compiler_ok`, `of_reduce_ax_ok`; the list's cells are the extra cells. -/
def cvSig [XHost] (need : Nat) : PSig CvA where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.cv.name ∧ t.regs.rsi.toBitVec = a.L.addr ∧
    t.regs.rdx.toBitVec.toNat = a.cv.type ∧ a.ok x.st
  xcells a := a.L.cells
  xacc a := a.L.acc
  need := need

/-- **THE CONTRACT FORM of a check** (`m`: the model's answer; `none` never happens under the args). -/
def pC [XHost] {α : Type} (sig : PSig α) (m : PArgs → α → Option Bool) : Contract (CArgs α) where
  pre c t := PCells c.x c.x.f ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)
  args c t := t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧ sig.regs c.x c.a t ∧ PRep c.x ∧
    c.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post c t _ := ∃∗ f' : Nat, ⌜f' ≤ c.x.f⌝ ∗
    (PCells c.x f' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))
  res c _ s := ∃ b, m c.x c.a = some b ∧ resB b s
  ends _ t a s := GiveUpAt t a s
  acc c t := PAcc c.x ∧ sig.xacc c.a ∧ StackArea c.x.lo t.regs.rsp.toBitVec

/-- `env_find`'s answer register: nonzero exactly when the view's lookup finds a record. -/
theorem find_rax {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {n : Handle} {rax rdx : BitVec 64}
    (hr : EnvRep st V img e)
    (h : match V.findV st n with
      | none => rax = 0#64 ∧ rdx = 0#64
      | some c => CRecAt e c rax rdx) : (rax = 0#64) ↔ (V.findV st n).isSome = false := by
  revert h
  cases V.findV st n with
  | none => intro h; simp [h.1]
  | some c => intro h; simp [ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hr h]

end ConLecheX86.F2.Prove.F9.PinsB
