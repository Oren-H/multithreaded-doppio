import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.F2.Compose.Bridge.FrPreJ5
import ConLecheX86.F2.Compose.Bridge.FrPreMasks
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M
import ConLecheX86.F2.Prove.F0.LayoutFactsM

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO)
open ConLecheX86.Check (CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region Wof BootOK RO3)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK top mapOf mapOf_is stack_facts stk_numsM)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiCells)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Prove.F10.Prep (OrderCells)
open ConLecheX86.F2.Prove.F1.PgView (RestFam lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args frMainC Fixed)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Prove.F1.Apply (IdCells)
open ConLecheX86.Prove.F1.Decl (DeclCells)
open ConLecheX86.F2.Compose.Bridge.FrPreSplitM (FixOwn)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (orderPre)

namespace ConLecheX86.F2.Compose.Bridge.FrPreJ5

variable [XHost]

omit [XHost] in
theorem idCells_of_layout (a : CallArgs) (hok : ElOK a) :
    (ConLecheX86.Compose.Bridge.FrPreIdsM.idWords (mapOf a).toLMap (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (mapOf a) a.b.size) ∗
        ConLecheX86.Compose.Bridge.FrPreIdsM.idBytes (mapOf a).toLMap (Wof a)) ∗
        (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.MskZ (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size) ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.MtZ (Wof a)) ⊢
      IdCells (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)) ∗
        (ConLecheX86.Prove.F1.Apply.MaskScr (Wof a) ∗ zbytes (Wof a + 3112960#64) 20480) :=
  ConLecheX86.F2.Compose.Bridge.FrPreMasks.idCells_masks (mapOf_is hok) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM_ok _ _)

omit [XHost] in
theorem orderCells_of_entryJ (M : LMap) (W : BitVec 64) :
    orderPre M.toLMap W ⊢ OrderCells W (ConLecheX86.F2.Compose.Bridge.FrPreJ.orderGhostJ M W) :=
  ConLecheX86.Compose.Bridge.FrPreJ.orderCells_of_entryJ M.toLMap W

theorem stack_areaJ (a : CallArgs) (e : MachineData) (hb : BootOK a) (hok : ElOK a)
    (hs : SliceOk a.work a.wlen) (hsp : e.regs.rsp.toBitVec = top a - 8#64) :
    zbytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO) ⊢
      memRegion (ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) (e.regs.rsp.toBitVec.toNat - (ConLecheX86.F2.Compose.Bridge.StackMasks.loR a).toNat) :=
  ConLecheX86.F2.Compose.Bridge.StackMasks.stack_split hb hok hs hsp

theorem pre_of_groupsC16 {T : BiTabs} {F : RestFam} {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec}
    {preB : List (BitVec 8)}
    (W B : BitVec 64) (e : MachineData) (x : Args T F H) (R : SepProp)
    (h14 : e.regs.r14.toBitVec = W) (h15 : e.regs.r15.toBitVec = B)
    (PBi PId PDe PF PFx PW0 POH PW4 : SepProp)
    (hbi : PBi ⊢ BiCells T B W x.bi.img x.bi.vi x.bi.hs x.bi.bt x.bi.bf x.bi.ws x.bi.bs)
    (hid : PId ⊢ IdCells W x.ids)
    (hde : PDe ⊢ DeclCells W (F.d x.wi))
    (hf : PF ⊢ F.cells W x.wi)
    (hfx : PFx ⊢ Fixed preB x W)
    (hw0 : PW0 ⊢ (W + 1104#64) ↦₆₄ x.i0)
    (hoh : POH ⊢ OrderCells W x.o ∗ H.cells W x.hi)
    (hw4 : PW4 ⊢ (((W + 1416#64) ↦₆₄ x.pa) ∗ ((W + 1424#64) ↦₆₄ x.pl) ∗ ((W + 848#64) ↦₆₄ x.c0) ∗
      ((W + 856#64) ↦₆₄ x.d0)) ∗ ConLecheX86.F2.Prove.F1.Gap.GapCells W false ∗
        ConLecheX86.F2.Prove.F1.PsLines2.RdMem W ∗ ConLecheX86.F2.Prove.F1.Gap.FarMem W x.sm false) :
    (PBi ∗ (PId ∗ (PDe ∗ PF)) ∗ PFx ∗ PW0 ∗ POH ∗ PW4) ∗ R ⊢ (frMainC T F room H preB).pre x e ∗ R := by
  refine sepConj_mono_left ?_
  simp only [frMainC, h14, h15]
  exact sepConj_mono hbi (sepConj_mono (sepConj_mono hid (sepConj_mono hde hf))
    (sepConj_mono hfx (sepConj_mono hw0 (sepConj_mono hoh hw4))))

theorem fr_pre_of_groupsQC16 {T : BiTabs} {F : RestFam} {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec}
    {preB : List (BitVec 8)}
    (W B lo : BitVec 64) (e : MachineData) (x : Args T F H) (Fr Q Rs Rf : SepProp)
    (h14 : e.regs.r14.toBitVec = W) (h15 : e.regs.r15.toBitVec = B)
    (PBi PId PDe PF PFx PW0 POH PW4 : SepProp)
    (hbi : PBi ⊢ BiCells T B W x.bi.img x.bi.vi x.bi.hs x.bi.bt x.bi.bf x.bi.ws x.bi.bs)
    (hid : PId ⊢ IdCells W x.ids)
    (hde : PDe ⊢ DeclCells W (F.d x.wi))
    (hf : PF ⊢ F.cells W x.wi)
    (hfx : PFx ⊢ Fixed preB x W ∗ Q)
    (hw0 : PW0 ⊢ (W + 1104#64) ↦₆₄ x.i0)
    (hoh : POH ⊢ OrderCells W x.o ∗ H.cells W x.hi)
    (hw4 : PW4 ⊢ (((W + 1416#64) ↦₆₄ x.pa) ∗ ((W + 1424#64) ↦₆₄ x.pl) ∗ ((W + 848#64) ↦₆₄ x.c0) ∗
      ((W + 856#64) ↦₆₄ x.d0)) ∗ ConLecheX86.F2.Prove.F1.Gap.GapCells W false ∗
        ConLecheX86.F2.Prove.F1.PsLines2.RdMem W ∗ ConLecheX86.F2.Prove.F1.Gap.FarMem W x.sm false)
    (hstk : Rs ⊢ memRegion lo (e.regs.rsp.toBitVec.toNat - lo.toNat))
    (hfr : Q ∗ Rf ⊢ Fr) :
    (PBi ∗ (PId ∗ (PDe ∗ PF)) ∗ PFx ∗ PW0 ∗ POH ∗ PW4) ∗ (Rs ∗ Rf) ⊢
      ((frMainC T F room H preB).pre x e ∗ memRegion lo (e.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ Fr := by
  refine entails_trans
    (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hfx)))) ?_
  refine entails_trans (Entails.of_eq
    (P := ((PBi ∗ (PId ∗ (PDe ∗ PF)) ∗ (Fixed preB x W ∗ Q) ∗ PW0 ∗ POH ∗ PW4) ∗ (Rs ∗ Rf)))
    (Q := ((PBi ∗ (PId ∗ (PDe ∗ PF)) ∗ Fixed preB x W ∗ PW0 ∗ POH ∗ PW4) ∗ (Rs ∗ (Q ∗ Rf)))) (by ac_rfl)) ?_
  refine entails_trans (pre_of_groupsC16 (T := T) (F := F) (room := room) (H := H) (preB := preB)
    W B e x (Rs ∗ (Q ∗ Rf)) h14 h15 PBi PId PDe PF (Fixed preB x W) PW0 POH PW4
    hbi hid hde hf (entails_refl _) hw0 hoh hw4) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono hstk hfr)) ?_
  exact Entails.of_eq (by ac_rfl)

theorem fixedC16_of {T : BiTabs} {H : HoistSpec} {cap : Nat} (a : CallArgs) (preB : List (BitVec 8))
    (x : Args T (lineFc cap) H) (htb : x.tb = at' (Wof a) (mapOf a).tail) (hpb : x.pb = (mapOf a).cPbuf)
    (hinA : x.inA = a.inp) (hinB : x.inB = bytesOf a.b) :
    FixOwn a ∗ ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗ RoFix preB ∗ (a.inp ↦ᵣ bytesOf a.b) ⊢
      Fixed preB x (Wof a) := by
  have hl : (BitVec.ofNat 64 a.b.size : BitVec 64) = BitVec.ofNat 64 x.inB.length := by
    rw [hinB, ConLecheX86.Prove.F9.ClCheck.Fix.bytesOf_length]
  simp only [FixOwn, RoFix, Fixed, htb, hpb, hinA, hinB, hl, ConLecheX86.F2.Prove.F1.PgView.lineFc_ro,
    ConLecheX86.F2.Prove.F1.PgView.lineF_ro, ConLecheX86.Prove.F10.FrMain.preA, ConLecheX86.Prove.F10.FrMain.preLenA,
    ConLecheX86.Prove.F10.FrMainC16.preA, ConLecheX86.Prove.F10.FrMainC16.preLenA]
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (zb_region _ _))) ?_
  xent

theorem fixedC16_of_ro3 {code ro : Program} {k0 k1 : Nat} {T : BiTabs} {H : HoistSpec} {cap : Nat}
    (a : CallArgs) (preB : List (BitVec 8)) (x : Args T (lineFc cap) H)
    (hdup : textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1)
    (htb : x.tb = at' (Wof a) (mapOf a).tail) (hpb : x.pb = (mapOf a).cPbuf)
    (hinA : x.inA = a.inp) (hinB : x.inB = bytesOf a.b) :
    (FixOwn a ∗ ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf)) ∗ RO3 code ro k0 k1 a ⊢
      Fixed preB x (Wof a) ∗ RO3 code ro k0 k1 a := by
  have hdupIn : (a.inp ↦ᵣ bytesOf a.b) ⊢ (a.inp ↦ᵣ bytesOf a.b) ∗ (a.inp ↦ᵣ bytesOf a.b) :=
    Lend.dup (ROPlain.pointsToBytesRO _ _)
  have hfix := fixedC16_of a preB x htb hpb hinA hinB
  simp only [RO3]
  refine entails_trans (sepConj_mono_right (sepConj_mono hdupIn
    (sepConj_mono_right hdup))) ?_
  refine entails_trans ?_ (sepConj_mono_left hfix)
  xentU

theorem fr_preJ5_stmt : ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt := by
  unfold ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.FrPreJ5Stmt
  intro code ro k0 k1 room preB
  exact fr_preJ5 idCells_of_layout orderCells_of_entryJ stack_areaJ fixedC16_of_ro3 fr_pre_of_groupsQC16

end ConLecheX86.F2.Compose.Bridge.FrPreJ5

/-! ## The axioms of what this file adds -/
