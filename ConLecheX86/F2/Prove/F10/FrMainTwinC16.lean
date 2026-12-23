import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.F2.Prove.F10.ResetIds (frResetC)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec nflag KeyFlags)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMainC16
open_if_ns ConLecheX86.F2.Prove.F10.FrMainC16

variable [XHost]

def frMainCT (T : BiTabs) (F : RestFam) (room : Room) (H : HoistSpec) (preB : List (BitVec 8))
    (HK : H.Img → H.Img → Prop) : Contract (Args T F H) :=
  { frMainC T F room H preB with
    post := fun x t _ => ∃∗ g : Out T F H,
      ⌜runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
        startMF2 g.rN.st = .ok g.p0 ∧ ConLecheX86.F2.Prove.F1.Lines.streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧
        startMF2 g.p1.st = .ok g.p2 ∧ InputM room g.p2 (splitLines (bytesU x.inB)) g.p3 ∧
        prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
        (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
        ImgOK g.p3 g.img g.ids ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
        StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec g.img ∧ T.V.acc t.regs.r14.toBitVec g.vi ∧
        IdAcc g.ids ∧ (F.view g.p1.decls).acc t.regs.r14.toBitVec g.wi ∧ HRel g.rN.H g.hs ∧
        H.acc t.regs.r14.toBitVec g.hi ∧ F.keep x.wi g.wi ∧
        (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧ ConLecheX86.F2.Prove.F10.BiInit.Geom x.bi.img g.img ∧
        ConLecheX86.Prove.Twin.IdKeep x.ids g.ids ∧ HK x.hi g.hi⌝ ∗
      (BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) x.bi.ws x.bi.bs ∗
        (IdCells t.regs.r14.toBitVec g.ids ∗ (DeclCells t.regs.r14.toBitVec (F.d g.wi) ∗ F.cells t.regs.r14.toBitVec g.wi)) ∗
        Fixed preB x t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 1104#64) ↦₆₄ 5#64) ∗
        (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, g.ord.length, g.ord.map (BitVec.ofNat 32) ++ x.o.cells.drop g.ord.length⟩ ∗
          H.cells t.regs.r14.toBitVec g.hi) ∗
        (((t.regs.r14.toBitVec + 1416#64) ↦₆₄ ConLecheX86.Hand.Own.Weak.pnA) ∗
          ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen) ∗
          ((t.regs.r14.toBitVec + 848#64) ↦₆₄ 0#64) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ 0#64)) ∗
        ConLecheX86.Prove.F1.Rn.TabCells t.regs.r14.toBitVec g.tabs ∗ ConLecheX86.F2.Prove.F1.PsLines2.RdMem t.regs.r14.toBitVec) }

def M1T {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8)) (x : Args T F H)
    (B S : BitVec 64) (g : G1 T F) : Prop :=
  runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧ startMF2 g.rN.st = .ok g.p0 ∧
  ConLecheX86.F2.Prove.F1.Lines.streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧ POK (frV T) (F.view #[]) g.p1 g.q ∧
  PAcc (frV T) (F.view #[]) B S g.q ∧ HRel g.rN.H g.hs ∧ (F.d g.wi).n = 5 ∧ g.p1.decls.size = 5 ∧
  ConLecheX86.Prove.F10.FrMainC16.AllDecD g.p1 ∧ 1 ≤ g.p1.names.size ∧ F.keep x.wi g.wi ∧ ConLecheX86.F2.Prove.F10.BiInit.Geom x.bi.img g.img ∧
  ConLecheX86.Prove.Twin.IdKeep x.ids g.ids

/-- **The twin's invariant after the input's parse**: `M3` with
`ConLecheX86.Prove.Twin.IdKeep x.ids g.ids` appended LAST. Note the ghost is `G3`, so `g.ids` here is the image AFTER the second
`fr_reset_ids` and the input's `fr_parse`: the `.flag` region builds this component, it does not pass it on. -/
def M3T {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8)) (x : Args T F H)
    (B S : BitVec 64) (g : G3 T F) : Prop :=
  runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧ startMF2 g.rN.st = .ok g.p0 ∧
  ConLecheX86.F2.Prove.F1.Lines.streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧ startMF2 g.p1.st = .ok g.p2 ∧
  InputM room g.p2 (splitLines (bytesU x.inB)) g.p3 ∧ POK (frV T) (F.view g.p1.decls) g.p3 g.q ∧
  PAcc (frV T) (F.view g.p1.decls) B S g.q ∧ HRel g.rN.H g.hs ∧ g.p1.decls.size = 5 ∧
  keysH g.p1.decls.toList = .ok g.keys ∧ KeyFlags g.img.us g.keys g.p3.decls ∧ F.keep x.wi g.wi ∧
  (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧ ConLecheX86.F2.Prove.F10.BiInit.Geom x.bi.img g.img ∧
  ConLecheX86.Prove.Twin.IdKeep x.ids g.ids

def cutsT {T : BiTabs} {F : RestFam} {H : HoistSpec} (room : Room) (preB : List (BitVec 8)) (D : Nat)
    (x : Args T F H) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T F) :=
  { cuts room preB D x R ra t with
    pre := fun c s => match c with
      | .entry => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
          s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frMainC T F room H preB).args x s ∧
          (frMainC T F room H preB).acc x s ∧ StackAt (D + 16) s.regs.rsp.toBitVec
      | .key g => Com room preB x D t s ∧ M1T room preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g ∧
          s.regs.rax.toBitVec = (F.d g.wi).db + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) ∧
          s.regs.rcx.toBitVec.toNat < 5 ∧
          (∀ j < s.regs.rcx.toBitVec.toNat, nflag g.img.us (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) j) = j + 1) ∧
          ∀ j (hj : j < g.p1.decls.size), j < s.regs.rcx.toBitVec.toNat → KeyOK g.p1.decls[j]
      | .flag g => Com room preB x D t s ∧ M1T room preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g ∧
          s.regs.rax.toBitVec = (F.d g.wi).db + BitVec.ofNat 64 (32 * s.regs.rcx.toBitVec.toNat) ∧
          s.regs.rcx.toBitVec.toNat < 5 ∧
          (∀ j < s.regs.rcx.toBitVec.toNat, nflag g.img.us (ConLecheX86.Prove.F10.FrMainC16.w1name (F.d g.wi) j) = j + 1) ∧
          ∀ j (hj : j < g.p1.decls.size), j ≤ s.regs.rcx.toBitVec.toNat → KeyOK g.p1.decls[j]
      | .parsed g => Com room preB x D t s ∧ M3T room preB x s.regs.r15.toBitVec s.regs.r14.toBitVec g }

theorem fm_end' {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {preB : List (BitVec 8)} {D : Nat}
    {HK : H.Img → H.Img → Prop} {x : Args T F H} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : ConLecheX86.Prove.F1.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (frMainCT T F room H preB HK).Outcome (D + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end ConLecheX86.F2.Prove.F10.FrMainC16.Twin
