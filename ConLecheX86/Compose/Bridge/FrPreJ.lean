import ConLecheX86.Compose.Bridge.FrPreSplit8J
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.Compose.Bridge.FrPreHcellsM
import ConLecheX86.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.Compose.Values.FrPreDeclM
import ConLecheX86.Prove.F10.FrMainCC16
import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.Prove.F10.PartOrder
import ConLecheX86.Prove.F9.FrPreLokM
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.Prove.F9.ClEnvGeomM

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Check (CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region Wof Lof BootOK RO3)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK Hole top B mapOf mapOf_is)
open ConLecheX86.Prove.F10.BiInit (BiTabs BiCells RoCells)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (RestFam lineF lineFc LCellsC)
open ConLecheX86.Prove.F10.FrMainC16 (Args frMainC Fixed preA preLenA)
open ConLecheX86.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells wiOf)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes idsImg0 idCells_of_layout)
open ConLecheX86.Compose.Bridge.FrPreHcellsC16 (hiOf)
open ConLecheX86.Compose.Values.FrPreDeclM (declImg0 declCells_init)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 hPre declPre FixOwn hcells_of_split)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (biPre orderPre biCells_of_split)
open ConLecheX86.Prove.F10.Prep (OrderImg)
open ConLecheX86.Prove.F10.PartOrder (word64_of_zbytes words32_of_zbytes)
open ConLecheX86.Prove.F9.ClCheck.ELM (stack_facts stk_numsM)
open ConLecheX86.Compose.Bridge.FrPreSplit8J (rest4WJ rest4ZJ rest4AJ fr_pre_split9J)
open ConLecheX86.Compose.FrPost.FrameJ (FrLayoutJ FrFJ)

namespace ConLecheX86.Compose.Bridge.FrPreJ

def orderGhostJ (M : LMap) (W : BitVec 64) : OrderImg where
  ob := W + BitVec.ofNat 64 M.order
  m := 0
  cells := List.replicate M.cDecl (0 : BitVec 32)

variable [XHost]

omit [XHost] in
theorem orderCells_of_entryJ (M : LMap) (W : BitVec 64) : orderPre M W ⊢ OrderCells W (orderGhostJ M W) := by
  rw [orderPre, word64_of_zbytes, words32_of_zbytes]
  simp only [OrderCells, orderGhostJ, ConLecheX86.Model.Layout.S_ORDER_BASE, ConLecheX86.Model.Layout.S_ORDER_N,
    BitVec.ofNat_eq_ofNat]
  xent

theorem stack_areaJ (a : CallArgs) (e : MachineData) (hb : BootOK a) (hok : ElOK a)
    (hs : SliceOk a.work a.wlen) (hsp : e.regs.rsp.toBitVec = top a - 8#64) :
    zbytes (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO) ⊢
      memRegion (ConLecheX86.Prove.F9.ClCheck.ELM.lo a)
        (e.regs.rsp.toBitVec.toNat - (ConLecheX86.Prove.F9.ClCheck.ELM.lo a).toNat) := by
  have hW := ConLecheX86.Prove.F9.ClEnvGeomM.wEnd_of_call hb hok hs
  have hM := mapOf_is hok
  have hsm := hM.stackOK.lt_small
  have hle := hM.small_le_endB
  obtain ⟨hsl, h8, -, -⟩ := stack_facts hok
  obtain ⟨-, er, -, el⟩ := stk_numsM (Wof a) (mapOf a).endB (mapOf a).stackHi hW (by omega) (by omega)
    (by omega)
  have hlen : e.regs.rsp.toBitVec.toNat - (ConLecheX86.Prove.F9.ClCheck.ELM.lo a).toNat =
      (mapOf a).stackHi - 8 - W_STACK_LO := by
    rw [hsp]
    simp only [top, ConLecheX86.Prove.F9.ClCheck.ELM.lo]
    rw [er, el]
    omega
  rw [hlen]
  exact zb_region _ _

/-! ## The six groups at the capped contract -/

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
    (hw4 : PW4 ⊢ ((W + 1416#64) ↦₆₄ x.pa) ∗ ((W + 1424#64) ↦₆₄ x.pl) ∗ ((W + 848#64) ↦₆₄ x.c0) ∗
      ((W + 856#64) ↦₆₄ x.d0)) :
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
    (hw4 : PW4 ⊢ ((W + 1416#64) ↦₆₄ x.pa) ∗ ((W + 1424#64) ↦₆₄ x.pl) ∗ ((W + 848#64) ↦₆₄ x.c0) ∗
      ((W + 856#64) ↦₆₄ x.d0))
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

/-! ## `Fixed` at the capped contract, over the map -/

theorem fixedC16_of {T : BiTabs} {H : HoistSpec} {cap : Nat} (a : CallArgs) (preB : List (BitVec 8))
    (x : Args T (lineFc cap) H) (htb : x.tb = at' (Wof a) (mapOf a).tail) (hpb : x.pb = (mapOf a).cPbuf)
    (hinA : x.inA = a.inp) (hinB : x.inB = bytesOf a.b) :
    FixOwn a ∗ ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗ RoFix preB ∗ (a.inp ↦ᵣ bytesOf a.b) ⊢
      Fixed preB x (Wof a) := by
  have hl : (BitVec.ofNat 64 a.b.size : BitVec 64) = BitVec.ofNat 64 x.inB.length := by
    rw [hinB, ConLecheX86.Prove.F9.ClCheck.Fix.bytesOf_length]
  simp only [FixOwn, RoFix, Fixed, htb, hpb, hinA, hinB, hl, ConLecheX86.Prove.F1.PgView.lineFc_ro,
    ConLecheX86.Prove.F1.PgView.lineF_ro, ConLecheX86.Prove.F10.FrMain.preA, ConLecheX86.Prove.F10.FrMain.preLenA,
    preA, preLenA]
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

/-! ## The assembly -/

end ConLecheX86.Compose.Bridge.FrPreJ

/-! ## The axioms of what this file adds -/
