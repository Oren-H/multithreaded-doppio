import ConLecheX86.Prove.F10.FrMainCutsC16
import ConLecheX86.Prove.F10.PartPrepTwinC16
import ConLecheX86.Prove.F10.PartTwinC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16 ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs biInitC BiCells HCells RoCells HRel NameW2 boolW)
open ConLecheX86.Prove.F10.ResetIds (frResetC IdsRoom)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderImg OrderCells OrderAcc ofOrder nflag KeyFlags)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.Prove.F10.FrMainC16.Twin
open ConLecheX86.Prove.F10.FrMainC16

variable [XHost]

def frMainCT (T : BiTabs) (F : RestFam) (room : Room) (H : HoistSpec) (preB : List (BitVec 8))
    (HK : H.Img → H.Img → Prop) : Contract (Args T F H) :=
  { frMainC T F room H preB with
    post := fun x t _ => ∃∗ g : Out T F H,
      ⌜runSteps x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
        startM g.rN.st = .ok g.p0 ∧ streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧
        startM g.p1.st = .ok g.p2 ∧ streamM room g.p2 (splitLines (bytesU x.inB)) = .ok g.p3 ∧
        prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
        (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
        ImgOK g.p3 g.img g.ids ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
        StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec g.img ∧ T.V.acc t.regs.r14.toBitVec g.vi ∧
        IdAcc g.ids ∧ (F.view g.p1.decls).acc t.regs.r14.toBitVec g.wi ∧ HRel g.rN.H g.hs ∧
        H.acc t.regs.r14.toBitVec g.hi ∧ F.keep x.wi g.wi ∧
        (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧ BiInit.Geom x.bi.img g.img ∧
        ConLecheX86.Prove.Twin.IdKeep x.ids g.ids ∧ HK x.hi g.hi⌝ ∗
      (BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) x.bi.ws x.bi.bs ∗
        (IdCells t.regs.r14.toBitVec g.ids ∗ (DeclCells t.regs.r14.toBitVec (F.d g.wi) ∗ F.cells t.regs.r14.toBitVec g.wi)) ∗
        Fixed preB x t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 1104#64) ↦₆₄ 6#64) ∗
        (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, g.ord.length, g.ord.map (BitVec.ofNat 32) ++ x.o.cells.drop g.ord.length⟩ ∗
          H.cells t.regs.r14.toBitVec g.hi) ∗
        (((t.regs.r14.toBitVec + 1416#64) ↦₆₄ x.pa) ∗ ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ x.pl) ∗
          ((t.regs.r14.toBitVec + 848#64) ↦₆₄ 0#64) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ 0#64))) }

end ConLecheX86.Prove.F10.FrMainC16.Twin
