import ConLecheX86.F2.Compose.Bridge.StackMasks
import ConLecheX86.Prove.F10.FrMainRKC16
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.StateBlock
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F10.FrMainPureC16
import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.FrSideC16
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Prep
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.F2.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMainC16 (preA preLenA)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK top B stk lo)

variable [XHost] {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {preB : List (BitVec 8)} {D : Nat}

theorem fr_acc_of {code ro : Program} {k0 k1 : Nat} (xOf : CallArgs → Args T F H)
    (hbiacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
      ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      F2.Prove.F10.BiInit.ArgsAcc (xOf a).bi e)
    (hidacc : ∀ a, ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      IdAcc (xOf a).ids)
    (hdeclacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → ElOK a → BootOK a →
      SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a → DeclAcc e.regs.r14.toBitVec (F.d (xOf a).wi))
    (hfacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → ElOK a → BootOK a →
      SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a → F.acc e.regs.r14.toBitVec (xOf a).wi)
    (htbr : ∀ a, ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      RdOK (xOf a).tb (xOf a).pb)
    (htbw : ∀ a, ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      WrOK (xOf a).tb (xOf a).pb)
    (hnil : ∀ a, GrantAcc code ro k0 k1 a → RdOK ConLecheX86.Prove.F1.PfNat.nilAddr 16)
    (hpreA : ∀ a, GrantAcc code ro k0 k1 a → RdOK preA preB.length)
    (hpreLen : ∀ a, GrantAcc code ro k0 k1 a → RdOK preLenA 8)
    (hinA : ∀ a, GrantAcc code ro k0 k1 a → RdOK (xOf a).inA (xOf a).inB.length)
    (hordacc : ∀ a, ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      OrderAcc (xOf a).o)
    (hhacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → ElOK a → BootOK a →
      SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a → H.acc e.regs.r14.toBitVec (xOf a).hi)
    (hpnLen : ∀ a, GrantAcc code ro k0 k1 a → RdOK ConLecheX86.Hand.Own.PinConst.pnLenA 8)
    (htabs : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → ElOK a → BootOK a →
      SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a → 
        ConLecheX86.F2.Prove.F1.PsLines2.RdMemAcc e.regs.r14.toBitVec ∧ ConLecheX86.F2.Prove.F1.Gap.FarMemAcc e.regs.r14.toBitVec (xOf a).sm) :
    ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
      e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ro k0 k1 a →
      (ConLecheX86.Compose.Bridge.withArea (frMainC T F room H preB) D).acc (xOf a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e :=
  fun a e h14 h15 hrsp hel hboot hwork hgrant =>
    ⟨⟨hbiacc a e h14 h15 hel hboot hwork hgrant, hidacc a hel hboot hwork hgrant,
      hdeclacc a e h14 hel hboot hwork hgrant, hfacc a e h14 hel hboot hwork hgrant,
      htbr a hel hboot hwork hgrant, htbw a hel hboot hwork hgrant, hnil a hgrant, hpreA a hgrant,
      hpreLen a hgrant, hinA a hgrant, hordacc a hel hboot hwork hgrant,
      hhacc a e h14 hel hboot hwork hgrant, hpnLen a hgrant,
      htabs a e h14 hel hboot hwork hgrant⟩,
      hrsp ▸ ConLecheX86.F2.Compose.Bridge.StackMasks.stackArea_loR hboot hel hwork rfl (stk a hboot hel hwork hgrant.2.2.2.1).1⟩

end ConLecheX86.F2.Compose.Supply.FrSideC16

/-! ## The axioms of what this file adds -/
