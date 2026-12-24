import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.Prove.F9.Flush (FlushI)

namespace ConLecheX86.F2.Prove.F9.ClCheckJoin

variable [XHost]

structure FrSideJ (code ro : Program) (M : CallArgs → TopModel) (k0 k1 : Nat) where
  /-- The ghost type of the contract chosen for `fr_main`. -/
  FA : Type
  /-- The contract chosen for `fr_main`. -/
  frC : Contract FA
  /-- That contract is met at reservation 0. -/
  fr : frC.Meets 0 (Kraken.Labels.label! "fr_main")
  /-- The ghost values of the call. -/
  frx : CallArgs → FA
  /-- The frame `fr_main` leaves alone. -/
  FrF : CallArgs → SepProp
  fr_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
      ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗
      zbytes (Wof a + 4096#64) 2093032 ∗ ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a ∗ RO3 code ro k0 k1 a ⊢
      frC.pre (frx a) e ∗ FrF a
  fr_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    frC.args (frx a) e
  fr_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
    GrantAcc code ro k0 k1 a → ConLecheX86.Hand.Own.PinCells.PinsAt a → frC.acc (frx a) e
  fr_ends : ∀ a (e : MachineData) a' s, frC.ends (frx a) e a' s → GiveUpAt e a' s
  fr_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc code ro k0 k1 a → frC.res (frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    frC.post (frx a) e e' ∗ FrF a ⊢
      FrontOut (M a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ anyHeap

end ConLecheX86.F2.Prove.F9.ClCheckJoin
