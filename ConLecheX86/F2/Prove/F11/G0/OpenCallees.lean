import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (IbList)

namespace ConLecheX86.F2.Prove.F11.G0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

variable [XHost]

/-- **`st_mk_fvar(rdi idx, rsi ty)`** in the W form: `internFVarE idx ty`, `ty` (the whole `rsi`, below `2^32`) an
expression node of the store. -/
abbrev mkFVarWC (σ : Type) [IndCtx σ] (W : SView) : Contract (WArgs σ W) :=
  wFnC σ W (fun s t => t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧
      ((IndCtx.store s).viewE? t.regs.rsi.toBitVec.toNat).isSome)
    (fun t => internFVarEF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)

/-- The ghosts of a call of `inst_list` over the view `W`: the model state, the view's image, the W_IB list's
address and cells, the stack area's lowest byte. -/
structure ILArgs (σ : Type) (W : SView) where
  s : σ
  wi : W.Img
  p : BitVec 64
  vs : List (BitVec 32)
  lo : BitVec 64

/-- **`inst_list(rdi x, rsi top, rdx m, rcx 0)`** in the W form with the list: the `m` cells `vs` at
`p = top - 4m` read only (kept); `rax` = `instantiateListFastSh coreWalkFuel x (vs.map toNat).toArray 0` on the
state, ending in the model's own state; or a give-up. -/
def instListWC (σ : Type) [IndCtx σ] (W : SView) : Contract (ILArgs σ W) where
  pre x t := W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∗ IbList x.p x.vs ∗ StackMem x.lo t
  args x t := W.ok (IndCtx.store x.s) x.wi ∧ (IndCtx.store x.s).WF2 ∧
    (t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ ((IndCtx.store x.s).viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
      ∀ v ∈ x.vs, ((IndCtx.store x.s).decodeE v.toNat).isSome) ∧
    W.lok x.wi x.lo ∧ x.lo.toNat + W.need ≤ t.regs.rsp.toBitVec.toNat ∧
    t.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 (4 * x.vs.length) ∧
    t.regs.rdx.toBitVec.toNat = x.vs.length ∧ t.regs.rcx.toBitVec = 0#64 ∧
    x.p.toNat + 4 * x.vs.length < 2 ^ 64
  post x t s := ∃∗ s' : σ, ∃∗ wi' : W.Img,
    ⌜instantiateListFastShF2 coreWalkFuel t.regs.rdi.toBitVec.toNat (x.vs.map BitVec.toNat).toArray 0
        x.s = .ok (s.regs.rax.toBitVec.toNat, s') ∧ W.ok (IndCtx.store s') wi' ∧
      W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∧ W.lok wi' x.lo⌝ ∗
    (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∗ IbList x.p x.vs ∗ StackMem x.lo t)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∧ RdOK x.p (4 * x.vs.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F11.G0
