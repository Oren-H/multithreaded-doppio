import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.M4b.Install
import ConLecheX86.M4b.BlockShape
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G0.Contracts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G0
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

variable [XHost]

/-! ## `ib_rec_target` -/

/-- The ghosts of a call of `ib_rec_target`: the model state, the arena image, the `S_IB_TOP` word (read by
`ib_strip_pis_body`), the name list's address and cells, the stack area's lowest byte. -/
structure TArgs (σ : Type) where
  s : σ
  img : StoreImg2
  top : BitVec 64
  p : BitVec 64
  vs : List (BitVec 32)
  lo : BitVec 64

/-- The memory of `ib_rec_target`: the arena, the `S_IB_TOP` word, the names (read only), the stack area. -/
def TCells {σ : Type} (x : TArgs σ) (t : MachineData) : SepProp :=
  Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ (x.p ↦₃₂ᵣ* x.vs) ∗
    StackMem x.lo t

/-- **`ib_rec_target(rdi names, rsi k, rdx mI, ecx ty)`**: `rax` = `recTargetOf names mI ty` (the index of the
member the major's head names, `k` for none); nothing written; no end. -/
def recTargetC (σ : Type) [IndCtx σ] : Contract (TArgs σ) where
  pre x t := TCells x t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? (t.regs.rcx.toBitVec.toNat % 2 ^ 32)).isSome ∧
    t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.vs.length ∧ x.vs.length < 2 ^ 32 ∧
    x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := TCells x t
  res x t s := ∃ r, recTargetOf (x.vs.map BitVec.toNat) t.regs.rdx.toBitVec.toNat
      (t.regs.rcx.toBitVec.toNat % 2 ^ 32) x.s = .ok (r, x.s) ∧ s.regs.rax.toBitVec.toNat = r
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ RdOK (t.regs.r14.toBitVec + 944#64) 8 ∧
    RdOK x.p (4 * x.vs.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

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
  args x t := W.ok (IndCtx.store x.s) x.wi ∧ (IndCtx.store x.s).WF2 ∧ need x.s t ∧ W.lok x.wi x.lo ∧
    x.lo.toNat + W.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ s' : σ, ∃∗ wi' : W.Img,
    ⌜f t x.s = .ok (s.regs.rax.toBitVec.toNat, s') ∧ W.ok (IndCtx.store s') wi' ∧
      W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∧ W.lok wi' x.lo⌝ ∗
    (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∗ StackMem x.lo t)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- `st_mk_lzero()`: `zeroLevel` (the level `zero`, interned). -/
abbrev lzeroWC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) :=
  wFnC σ W (fun _ _ => True) (fun _ => zeroLevelF2)

abbrev sortWC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) :=
  wFnC σ W (fun s t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
      ((IndCtx.store s).decodeL t.regs.rdi.toBitVec.toNat).isSome)
    (fun t => internSortEF2 t.regs.rdi.toBitVec.toNat)

abbrev inst1WC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) :=
  wFnC σ W (fun s t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧
      ((IndCtx.store s).viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
      ((IndCtx.store s).viewE? t.regs.rsi.toBitVec.toNat).isSome)
    (fun t => instantiate1FastF2 coreWalkFuel t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
      t.regs.rdx.toBitVec.toNat)

def dropVarsC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) where
  pre x t := W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∗ StackMem x.lo t
  args x t := W.ok (IndCtx.store x.s) x.wi ∧ (IndCtx.store x.s).WF2 ∧
    ((IndCtx.store x.s).viewE? (t.regs.rsi.toBitVec.toNat % 2 ^ 32)).isSome ∧ W.lok x.wi x.lo ∧
    x.lo.toNat + 32 + W.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ s' : σ, ∃∗ wi' : W.Img,
    ⌜exprDropVarsF2 t.regs.rdi.toBitVec.toNat (t.regs.rsi.toBitVec.toNat % 2 ^ 32) x.s =
        .ok (s.regs.rax.toBitVec.toNat, s') ∧ W.ok (IndCtx.store s') wi' ∧
      W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∧ W.lok wi' x.lo⌝ ∗
    (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∗ StackMem x.lo t)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F11.G0
