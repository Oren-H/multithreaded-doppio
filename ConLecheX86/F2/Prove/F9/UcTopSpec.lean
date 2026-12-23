import ConLecheX86.Prove.F9.UcTopSpec
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.Prove.F9.Uc (exitLab ClassAt HSorry SorryLive)

namespace ConLecheX86.F2.Prove.F9.Uc

variable [XHost]

/-- The model's exit of a failed constants check at `h` (M4a's `unresolvedExitH`). -/
def ucExit (x : CArgs) : Option Exit :=
  unresolvedExitH x.st (x.V.wk.get .sorryAxName) (strLitH x.st x.V x.V.wk) x.h

/-- The model's exit of `resolveAt V h` when it does not return (`none` when it returns). -/
def cvExit (x : CArgs) : Option Exit :=
  match constsResolveH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h with
  | some true => none
  | some false => some ((ucExit x).getD .exhausted)
  | none => some .exhausted

def TopArgs (x : CArgs) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.h ∧
    StoreImgOK2 x.st x.img ∧ EnvRep x.st x.V x.img x.e ∧ (∃ v, x.st.node? x.h = some (.e v)) ∧
    HNames x.st x.V x.lr x.hs ∧ HWk x.hs x.V.wk ∧ HSorry x.hs x.V.wk ∧ SorryLive x.st x.V.wk ∧ x.aws.length = aWords ∧ StampsLe x.gen x.aws ∧
    x.lo.toNat + 64 ≤ x.lim.toNat ∧ x.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat ∧
    x.A.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.f < 2 ^ 64

/-- The access facts of both (`consts_resolve`'s). -/
def TopAcc (x : CArgs) (t : MachineData) : Prop :=
  StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    RdOK (x.S + 56#64) 8 ∧ WrOK (x.S + 532#64) 4 ∧ RdOK (x.S + 928#64) 8 ∧ WrOK x.A (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-- **The contract of `unres_class`**: never returns; every end is the model's class (or a give-up). -/
def ucTopC : Contract CArgs where
  pre x t := TopCells x x.gen x.aws x.f t.regs.rsp.toBitVec
  args := TopArgs
  post _ _ _ := ⌜False⌝
  res _ _ _ := False
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ ClassAt (ucExit x) a
  acc := TopAcc

end ConLecheX86.F2.Prove.F9.Uc
