import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.M4b.Install
import ConLecheX86.M4b.BlockShape

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.G0

variable [XHost]

/-! ## `ib_rec_target` -/

/-! ## Store functions behind a view, and `ib_drop_vars` -/

/-- The ghosts of a call over the store view `W`: the model state, the view's image, the stack area's lowest
byte. -/
structure WArgs (σ : Type) (W : SView) where
  s : σ
  wi : W.Img
  lo : BitVec 64

/-- **A store function behind the view `W`** (the W form of a callee): `need s t` what it asks of the state and
the argument registers; `f t` its model on the argument registers of the entry `t`. At the return: `f t` ran `.ok`
on the state with the answer `rax`, ending in the model's own state `s'`, and the view stands for its store
(`W.ok`, `W.acc`, `W.lok` at the same `lo`); or a give-up. Its frames stay in `[lo, rsp)` below `W.need` bytes. -/
def wFnC (σ : Type) [IndCtx σ] (W : SView) (need : σ → MachineData → Prop) (f : MachineData → AM σ Handle) :
    Contract (WArgs σ W) where
  pre x t := W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∗ StackMem x.lo t
  args x t := W.ok (IndCtx.store x.s) x.wi ∧ (IndCtx.store x.s).WF ∧ need x.s t ∧ W.lok x.wi x.lo ∧
    x.lo.toNat + W.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ s' : σ, ∃∗ wi' : W.Img,
    ⌜f t x.s = .ok (s.regs.rax.toBitVec.toNat, s') ∧ W.ok (IndCtx.store s') wi' ∧
      W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∧ W.lok wi' x.lo⌝ ∗
    (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∗ StackMem x.lo t)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- `st_mk_lzero()`: `zeroLevel` (the level `zero`, interned). -/
abbrev lzeroWC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) :=
  wFnC σ W (fun _ _ => True) (fun _ => zeroLevel)

abbrev sortWC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) :=
  wFnC σ W (fun s t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
      ((IndCtx.store s).decodeL t.regs.rdi.toBitVec.toNat).isSome)
    (fun t => internSortE t.regs.rdi.toBitVec.toNat)

abbrev inst1WC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) :=
  wFnC σ W (fun s t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧
      ((IndCtx.store s).viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
      ((IndCtx.store s).viewE? t.regs.rsi.toBitVec.toNat).isSome)
    (fun t => instantiate1Fast coreWalkFuel t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
      t.regs.rdx.toBitVec.toNat)

end ConLecheX86.Prove.F11.G0
