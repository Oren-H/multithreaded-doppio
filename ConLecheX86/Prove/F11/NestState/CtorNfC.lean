import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.Prove.F11.Tier

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.NestSt.CtorNf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc nsOut)

variable (T : TierI) [XHost]

structure RFA where
  p : BitVec 64
  F : FvMap
  e : Handle

/-- Its registers. -/
def RFA.regs (σ : RState) (x : RFA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ FvMapOK σ.store x.F

def rfvK (nd : Nat) : Contract (KArgs T.V RFA) :=
  rmC T.V { regs := RFA.regs, res := resH, xcells := fun x => Rfv.FvOwn x.p x.F, need := nd }
    (fun x _ _ => @replaceFVars RState T.I x.F x.e) fuelTop

/-! ## `ib_nest_ctor_nf(rdi FRAME, rsi name, edx closed)` -/

/-- The ghost of `ib_nest_ctor_nf`: the FRAME `F` for `fr` (its `us`, `ds` are read), the NCTX `C` for `ctx` with
the hole fvars `nh`, the PROG `P` for `prog` (the FRAME's `FR_CTX`, `FR_PROG`), the constructor `cv` (only its
name is passed), the walked telescope `closed`, the state. -/
structure NfA where
  F : BitVec 64
  fr : NFrame
  C : BitVec 64
  ctx : NestCtx
  nh : List Handle
  P : BitVec 64
  prog : List NestHole
  cv : CValH
  closed : Handle
  ns : NestState

/-- The model: M4b's `nestCtorNf ctx prog us ds cv closed`, then the caller's push. -/
def model (x : NfA) : RM NestState := do
  let nf ← @nestCtorNf RState T.I x.ctx x.prog x.fr.us x.fr.ds x.cv x.closed
  pure { x.ns with ctorNfs := x.ns.ctorNfs.push nf }

def NfA.regs (σ : RState) (x : NfA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.F ∧ t.regs.rsi.toBitVec.toNat = x.cv.name ∧ x.cv.name < 2 ^ 32 ∧
    t.regs.rdx.toBitVec.toNat = x.closed ∧ x.closed < 2 ^ 32 ∧ LiveE σ.store x.closed ∧
    x.fr.us < 2 ^ 32 ∧ x.fr.ds.length < 2 ^ 32 ∧ (∀ h ∈ x.fr.ds, LiveE σ.store h) ∧
    FvMapOK σ.store (.holeImg x.ctx x.prog x.prog.length)

def nfSig (nd : Nat) : ISig NfA NestState where
  regs := NfA.regs
  res _ _ _ := True
  xcells x := FrameCells x.F x.C x.P x.fr ∗ NctxFix x.C x.ctx x.nh ∗ ProgRO x.P x.prog
  xacc x := NsAcc x.C
  out x v _ rt rt' := ConLecheX86.Prove.F11.Nest.nsOutR x.C v rt rt' ∗ ⌜ConLecheX86.Prove.F11.Nest.NsRoomOK v rt'⌝
  need := nd

/-- The ghost's facts beside the registers (`ibWC`'s `wargs`), the nest contracts' `nestW`: the W_IB
room's base is not address 0, so the new NFS cell (at the room's top) is not the chain's end mark `0`
(`NfsChain`'s `h ≠ 0`); and `NsRoomOK` of the entry's top (it bounds `NC_NNFS`). -/
abbrev nfWargs : IArgs T NfA → Prop := ConLecheX86.Prove.F11.Nest.nestW T (·.ns)

/-- **`ib_nest_ctor_nf`**: M4b's `nestCtorNf ctx prog fr.us fr.ds cv closed` pushed onto `ns.ctorNfs`; the state's
keys and active keys unchanged. -/
def ctorNfC (nd : Nat) : Contract (IArgs T NfA) :=
  ibWC T (nfSig nd) (fun x => NsCells x.C x.ns) (fun x _ => model T x) (nfWargs T)

end ConLecheX86.Prove.F11.NestSt.CtorNf
