import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.Bridge.FrPreRd
import ConLecheX86.F2.Compose.Bridge.FarPlace
import ConLecheX86.F2.Compose.Bridge.FrPreSplit12J
import ConLecheX86.F2.Compose.Bridge.StackMasks
import ConLecheX86.F2.Compose.Bridge.FrPreJ
import ConLecheX86.F2.Compose.Bridge.FrPreIdsM
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.F2.Compose.Bridge.FrPreSplit3M
import ConLecheX86.F2.Compose.Bridge.FrPreSplit4M
import ConLecheX86.F2.Compose.Bridge.FrPreSplitM
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.Values.FrPreDeclM
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.SideShare
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F9.ClEnvGeomM
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.FrPreLCellsM
import ConLecheX86.F2.Prove.F9.FrPreLokM
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO C_BIH W_SMALL_MIN S_STRBUF_BYTES)
open ConLecheX86.Check (CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F0.Layout (at' cellsAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof BootOK RO3)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK Hole top B mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiCells)
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Prove.F10.Prep (OrderCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (RestFam lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args frMainC Fixed)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Prove.F1.Apply (IdCells MaskScr)
open ConLecheX86.F2.Compose.Bridge.StackMasks (loR)
open ConLecheX86.Prove.F1.Decl (DeclCells)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16 (hiOf)
open ConLecheX86.F2.Compose.Values.FrPreDeclM (declImg0 declCells_init)
open ConLecheX86.F2.Compose.Bridge.FrPreSplitM (FixOwn)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 hPre declPre)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit3M (biPre biCells_of_split)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (orderPre)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit4M (viPre)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit12J (rest5WJ rest5ZJ rest5AJ fr_pre_split12J viOfLM vi_cellsLM
  rest5_cap)
open ConLecheX86.Compose.FrPost.FrameJ5 (LimbLay)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrLayoutJ5 FrFJ5 FrFJ5o)
open ConLecheX86.Compose.Bridge (withArea)

namespace ConLecheX86.F2.Compose.Bridge.FrPreJ5

variable [XHost]

omit [XHost] in
theorem cLimb_ofL2 (L : Nat) : (ConLecheX86.F2.Prove.F0.LayoutMap.ofL L).cLimb % 8 = 0 := by
  unfold ConLecheX86.F2.Prove.F0.LayoutMap.ofL
  split
  · decide
  · show ConLecheX86.F2.Model.Layout.C_LIMB_SM % 8 = 0
    decide

omit [XHost] in
theorem ac_split12J2 (LL L5 SL Own HP Id DP w0 w1 w2 w3 w4 FX BP OP P0 P1 P2 Zs Vi Rst AH RN Dp RC RO :
    SepProp) :
    (LL ∗ L5) ∗ SL ∗ (Own ∗ HP ∗ Id ∗ DP ∗ (w0 ∗ w1 ∗ w2 ∗ w3 ∗ w4) ∗ FX ∗ BP ∗ OP ∗
        ((P0 ∗ P1 ∗ P2 ∗ Zs) ∗ (Vi ∗ Rst))) ∗ AH ∗ (RN ∗ (Dp ∗ (RC ∗ RO))) =
      ((BP ∗ ((Vi ∗ LL) ∗ RC)) ∗ (Id ∗ (DP ∗ (Own ∗ P2))) ∗ ((FX ∗ P1) ∗ RO) ∗ w0 ∗
          (OP ∗ (P0 ∗ (HP ∗ Dp))) ∗ ((w1 ∗ w2 ∗ w3 ∗ w4) ∗ RN)) ∗
        (Zs ∗ (L5 ∗ (SL ∗ (Rst ∗ AH)))) := by
  ac_rfl

omit [XHost] in
/-- The word that holds `S_GAPS` in its two halves, with the words of a line's masks. -/
theorem gapZ_cells (W : BitVec 64) : ((W + 3696#64) ↦₆₄ 0#64) ∗ MaskScr W = ConLecheX86.F2.Prove.F1.Gap.GapCells W false := by
  unfold ConLecheX86.F2.Prove.F1.Gap.GapCells
  have e : W + 3696#64 + 4#64 = W + 3700#64 := by rw [BitVec.add_assoc]; rfl
  rw [pointsTo64_halves (W + 3696#64) 0#64, e, sepConj_assoc]
  rfl

omit [XHost] in
/-- `S_GAPS`' word (`GZ`) goes to the front, and out of the rest `S_SMALL` with the list's memory (`Far`); the zeros of the reader's masks (`Mk` out of the rest, `Mt` beside the reader's memory) go to the id maps
(`I`), which give the ids' cells (`I'`), the words of a line (`Sc`) and the masks beside the reader's tables (`Rm`); the stack's bytes `Zs` become the reader's stack (variables only). -/
theorem gap_out {Rst Far Mk Rst' I Mt I' Sc Rm Zs Zs' : SepProp} (h : Rst ⊢ (Far ∗ Mk) ∗ Rst') (hZ : Zs ⊢ Zs')
    (hI : I ∗ (Mk ∗ Mt) ⊢ I' ∗ (Sc ∗ Rm)) (A SL Own HP DP Wd FX BP OP P0 P1 P2 Vi GZ Cn Rd Ro : SepProp) :
    A ∗ SL ∗ (Own ∗ HP ∗ I ∗ DP ∗ Wd ∗ FX ∗ BP ∗ OP ∗ ((P0 ∗ P1 ∗ P2 ∗ Zs) ∗ (Vi ∗ (GZ ∗ Rst)))) ∗ (anyHeap ∗ Cn) ∗ ((Rd ∗ Mt) ∗ Ro) ⊢
      A ∗ SL ∗ (Own ∗ HP ∗ I' ∗ DP ∗ Wd ∗ FX ∗ BP ∗ OP ∗ ((P0 ∗ P1 ∗ P2 ∗ Zs') ∗ (Vi ∗ Rst'))) ∗ (anyHeap ∗ Cn) ∗ (((GZ ∗ Sc) ∗ ((Rd ∗ Rm) ∗ Far)) ∗ Ro) := by
  generalize anyHeap = H
  refine entails_trans (Entails.of_eq (by ac_rfl :
    _ = (Rst ∗ Zs) ∗ (I ∗ Mt ∗ (A ∗ SL ∗ (Own ∗ HP ∗ DP ∗ Wd ∗ FX ∗ BP ∗ OP ∗ ((P0 ∗ P1 ∗ P2) ∗ (Vi ∗ GZ))) ∗ (H ∗ Cn) ∗ (Rd ∗ Ro))))) ?_
  refine entails_trans (sepConj_mono_left (sepConj_mono h hZ)) ?_
  refine entails_trans (Entails.of_eq (by ac_rfl :
    _ = (I ∗ (Mk ∗ Mt)) ∗ (Far ∗ Rst' ∗ Zs' ∗ (A ∗ SL ∗ (Own ∗ HP ∗ DP ∗ Wd ∗ FX ∗ BP ∗ OP ∗ ((P0 ∗ P1 ∗ P2) ∗ (Vi ∗ GZ))) ∗ (H ∗ Cn) ∗ (Rd ∗ Ro))))) ?_
  refine entails_trans (sepConj_mono_left hI) (Entails.of_eq ?_)
  ac_rfl

omit [XHost] in
/-- The list's area at the entry is the one that `S_SMALL`'s bit names, all its words 0. -/
theorem farArea_zero {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) :
    zbytes (at' W M.far) (16 * 2 ^ M.farMaxLog) =
      (ConLecheX86.F2.Prove.F1.Gap.farPlace W (ConLecheX86.Compose.OuterCap.smallBit L) ↦₆₄*
        List.replicate (ConLecheX86.F2.Prove.F1.Gap.farWords (ConLecheX86.Compose.OuterCap.smallBit L)) 0#64) := by
  obtain ⟨e1, e2⟩ := ConLecheX86.F2.Compose.Bridge.FarPlace.far_place hM W
  rw [ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', e1, e2]
  rfl

omit [XHost] in
/-- **`S_SMALL`, the list's words and its area at the entry are the list's memory as a stream finds it.** -/
theorem farMem_zero {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) :
    ((W + 2184#64) ↦₆₄ ConLecheX86.Compose.OuterCap.smallBit L) ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.FarZ M W ⊢
      ConLecheX86.F2.Prove.F1.Gap.FarMem W (ConLecheX86.Compose.OuterCap.smallBit L) false := by
  unfold ConLecheX86.F2.Prove.F1.Gap.FarMem ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.FarZ
  rw [farArea_zero hM]
  exact sepConj_mono_right (ConLecheX86.F2.Prove.F1.Gap.farRest_zero W _)

omit [XHost] in
/-- **The counts' and the masks' tables' bytes are their share of the frame.** -/
theorem cntZ_lay (W : BitVec 64) : ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ W ⊢ ConLecheX86.F2.Compose.FrPost.FrameJ5.CntLay W := by
  unfold ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ ConLecheX86.F2.Compose.FrPost.FrameJ5.CntLay
  rw [ConLecheX86.Prove.F0.Layout.zeroAreas, ConLecheX86.Prove.F0.Layout.zeroAreas, ConLecheX86.Prove.F0.Layout.zeroAreas, sepConj_emp]
  have h := ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.zb_cut W 2785280 65536 262144 2850816 rfl
  exact Entails.of_eq h

omit [XHost] in
/-- The frame's factors with the cap words' share and the counts' table (`Cn`) in front and the side area after the layout
(variables only). -/
theorem ac_frJ62 (Cap Lay SL FR AH Rst Cn : SepProp) :
    (FR ∗ AH) ∗ (Lay ∗ (SL ∗ (((Cap ∗ AH) ∗ Rst) ∗ (AH ∗ Cn)))) =
      Cap ∗ (Cn ∗ (Lay ∗ (SL ∗ (FR ∗ (AH ∗ (AH ∗ (Rst ∗ AH))))))) := by
  ac_rfl

theorem fr_preJ5
    (hIdCells : ∀ (a : CallArgs), ElOK a →
      (ConLecheX86.Compose.Bridge.FrPreIdsM.idWords (mapOf a).toLMap (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (mapOf a) a.b.size) ∗
          ConLecheX86.Compose.Bridge.FrPreIdsM.idBytes (mapOf a).toLMap (Wof a)) ∗
          (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.MskZ (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size) ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.MtZ (Wof a)) ⊢
        IdCells (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)) ∗ (MaskScr (Wof a) ∗ zbytes (Wof a + 3112960#64) 20480))
    (hOrderCells : ∀ (M : LMap) (W : BitVec 64),
      orderPre M.toLMap W ⊢ OrderCells W (ConLecheX86.F2.Compose.Bridge.FrPreJ.orderGhostJ M W))
    (hStackArea : ∀ (a : CallArgs) (e : MachineData), BootOK a → ElOK a → SliceOk a.work a.wlen →
      e.regs.rsp.toBitVec = top a - 8#64 →
      zbytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO) ⊢
        memRegion (loR a) (e.regs.rsp.toBitVec.toNat - (loR a).toNat))
    (hFixed : ∀ {code ro : Program} {k0 k1 : Nat} {T : BiTabs} {H : HoistSpec} {cap : Nat}
      (a : CallArgs) (preB : List (BitVec 8)) (x : Args T (lineFc cap) H),
      (textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1) →
      x.tb = at' (Wof a) (mapOf a).tail → x.pb = (mapOf a).cPbuf →
      x.inA = a.inp → x.inB = bytesOf a.b →
      (FixOwn a ∗ ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf)) ∗ RO3 code ro k0 k1 a ⊢
        Fixed preB x (Wof a) ∗ RO3 code ro k0 k1 a)
    (hGroups : ∀ {T : BiTabs} {F : RestFam} {room : ConLecheX86.Model.Parse.Room} {H : HoistSpec}
      {preB : List (BitVec 8)}
      (W B lo : BitVec 64) (e : MachineData) (x : Args T F H) (Fr Q Rs Rf : SepProp),
      e.regs.r14.toBitVec = W → e.regs.r15.toBitVec = B →
      ∀ (PBi PId PDe PF PFx PW0 POH PW4 : SepProp),
      (PBi ⊢ BiCells T B W x.bi.img x.bi.vi x.bi.hs x.bi.bt x.bi.bf x.bi.ws x.bi.bs) →
      (PId ⊢ IdCells W x.ids) →
      (PDe ⊢ DeclCells W (F.d x.wi)) →
      (PF ⊢ F.cells W x.wi) →
      (PFx ⊢ Fixed preB x W ∗ Q) →
      (PW0 ⊢ (W + 1104#64) ↦₆₄ x.i0) →
      (POH ⊢ OrderCells W x.o ∗ H.cells W x.hi) →
      (PW4 ⊢ (((W + 1416#64) ↦₆₄ x.pa) ∗ ((W + 1424#64) ↦₆₄ x.pl) ∗ ((W + 848#64) ↦₆₄ x.c0) ∗
        ((W + 856#64) ↦₆₄ x.d0)) ∗ ConLecheX86.F2.Prove.F1.Gap.GapCells W false ∗
        ConLecheX86.F2.Prove.F1.PsLines2.RdMem W ∗ ConLecheX86.F2.Prove.F1.Gap.FarMem W x.sm false) →
      (Rs ⊢ memRegion lo (e.regs.rsp.toBitVec.toNat - lo.toNat)) →
      (Q ∗ Rf ⊢ Fr) →
      (PBi ∗ (PId ∗ (PDe ∗ PF)) ∗ PFx ∗ PW0 ∗ POH ∗ PW4) ∗ (Rs ∗ Rf) ⊢
        ((frMainC T F room H preB).pre x e ∗ memRegion lo (e.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ Fr)
    {code ro : Program} {k0 k1 : Nat} {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)}
    (D : Nat) (a : CallArgs) (e : MachineData)
    (x : Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV)
    (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen)
    (h14 : e.regs.r14.toBitVec = Wof a) (h15 : e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
    (hsp : e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64)
    (hids : x.ids = ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size))
    (hwi : x.wi = ConLecheX86.Prove.F9.FrPreLCellsM.wiOf (mapOf a).toLMap (Wof a)
      (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a)))
    (ho : x.o = ConLecheX86.F2.Compose.Bridge.FrPreJ.orderGhostJ (mapOf a) (Wof a))
    (hhi : x.hi = ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hiOf a)
    (hi0 : x.i0 = 0#64) (hpa : x.pa = 0#64) (hpl : x.pl = 0#64)
    (hc0 : x.c0 = 0#64) (hd0 : x.d0 = 0#64)
    (hbimg : x.bi.img = ConLecheX86.F2.Prove.F0.LayoutM.img0M (mapOf a) (Wof a) a.b.size)
    (hbhs : x.bi.hs = List.replicate C_BIH (0 : BitVec 32))
    (hbbt : x.bi.bt = 0#64) (hbbf : x.bi.bf = 0#64)
    (hbvi : x.bi.vi = viOfLM (mapOf a) (Wof a) a.b.size)
    (htb : x.tb = at' (Wof a) (mapOf a).tail) (hpbx : x.pb = (mapOf a).cPbuf)
    (hinA : x.inA = a.inp) (hinB : x.inB = bytesOf a.b)
    (hsm : x.sm = ConLecheX86.Compose.OuterCap.smallBit (Lof a))
    (hdup : textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1)
    (hrc : RO3 code ro k0 k1 a ⊢ RoCells x.bi.ws x.bi.bs ∗ RO3 code ro k0 k1 a)
    (hdeps : RO3 code ro k0 k1 a ⊢ (depsA ↦ᵣ depsBytes) ∗ RO3 code ro k0 k1 a)
    (hfrro : RO3 code ro k0 k1 a ⊢ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap) :
    ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗ zbytes (Wof a + 4096#64) 2093016 ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a ∗ RO3 code ro k0 k1 a ⊢
      (withArea (frMainC (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
          hoistV preB) D).pre (x, loR a) e ∗ FrFJ5 a := by
  rw [ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.hole_rn a hok, sepConj_assoc
    (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HoleR a), sepConj_assoc (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a))]
  refine entails_trans (fr_pre_split12J a hok (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a) ∗
    ((ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RdZ (Wof a) ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.MtZ (Wof a)) ∗ RO3 code ro k0 k1 a))) ?_
  rw [← sepConj_assoc anyHeap (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a))]
  refine entails_trans (gap_out (rest5_cap a) (hStackArea a e hb hok hs hsp) (hIdCells a hok) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  have hro3all : RO3 code ro k0 k1 a ⊢
      (depsA ↦ᵣ depsBytes) ∗ RoCells x.bi.ws x.bi.bs ∗ RO3 code ro k0 k1 a :=
    entails_trans hdeps (sepConj_mono_right hrc)
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right hro3all))))) ?_
  simp only [Words]
  have hbi : biPre (mapOf a) (Wof a) a.b.size ∗
      ((viPre (mapOf a) (Wof a) a.b.size ∗ LimbLay (mapOf a).toLMap (Wof a)) ∗ RoCells x.bi.ws x.bi.bs) ⊢
      BiCells (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (B a) (Wof a) x.bi.img x.bi.vi x.bi.hs
        x.bi.bt x.bi.bf x.bi.ws x.bi.bs := by
    rw [hbimg, hbhs, hbbt, hbbf, hbvi, vi_cellsLM (mapOf a) (Wof a) a.b.size (cLimb_ofL2 (Lof a))]
    exact biCells_of_split (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (mapOf a) (Wof a) a.b.size _
      x.bi.ws x.bi.bs
  have hid : IdCells (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)) ⊢ IdCells (Wof a) x.ids := by
    rw [hids]; exact entails_refl _
  have hde : declPre (mapOf a).toLMap (Wof a) ⊢ DeclCells (Wof a) ((lineFc (mapOf a).cStrbuf).d x.wi) := by
    rw [hwi]; exact declCells_init (mapOf a) (Wof a)
  have hf : ConLecheX86.Prove.F9.FrPreLCellsM.ownCells (mapOf a).toLMap (Wof a) ∗
      ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ⊢
      (lineFc (mapOf a).cStrbuf).cells (Wof a) x.wi := by
    rw [hwi, ConLecheX86.F2.Prove.F1.PgView.lineFc_cells]
    have h := ConLecheX86.F2.Prove.F9.FrPreLokM.own_lcellsC (mapOf_is hok) (Wof a)
      (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a))
      (ConLecheX86.F2.Prove.F9.ClEnvGeomM.wEnd_of_call hb hok hs)
    refine entails_trans (Entails.of_eq ?_) h
    (try simp only [ConLecheX86.F2.Prove.F9.FrPreLokM.ownCellsC, ConLecheX86.F2.Prove.F9.FrPreLokM.strWords,
      cellsAt, sepConj_emp, S_STRBUF_BYTES]) <;> (try rfl)
  have hfx := hFixed (code := code) (ro := ro) (k0 := k0) (k1 := k1) a preB x hdup htb hpbx hinA hinB
  have hw0 : ((Wof a + 1104#64) ↦₆₄ 0#64) ⊢ (Wof a + 1104#64) ↦₆₄ x.i0 := by
    rw [hi0]; exact entails_refl _
  have hoh : orderPre (mapOf a).toLMap (Wof a) ∗ (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).hoistBytes) ∗
      (hPre (mapOf a).toLMap (Wof a) ∗ (depsA ↦ᵣ depsBytes))) ⊢
      OrderCells (Wof a) x.o ∗ hoistV.cells (Wof a) x.hi := by
    rw [ho, hhi]
    refine sepConj_mono (hOrderCells (mapOf a) (Wof a)) ?_
    refine entails_trans (Entails.of_eq ?_) (ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hcells_of_layout a)
    rw [hPre, sepConj_assoc]
    exact sepConj_left_comm _ _ _
  have hw4 : (((Wof a + 1416#64) ↦₆₄ 0#64) ∗ ((Wof a + 1424#64) ↦₆₄ 0#64) ∗
      ((Wof a + 848#64) ↦₆₄ 0#64) ∗ ((Wof a + 856#64) ↦₆₄ 0#64)) ∗ ((((Wof a + 3696#64) ↦₆₄ 0#64) ∗ MaskScr (Wof a)) ∗
        ((ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RdZ (Wof a) ∗ zbytes (Wof a + 3112960#64) 20480) ∗ (((Wof a + 2184#64) ↦₆₄ ConLecheX86.Compose.OuterCap.smallBit (Lof a)) ∗
          ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.FarZ (mapOf a) (Wof a)))) ⊢
      (((Wof a + 1416#64) ↦₆₄ x.pa) ∗ ((Wof a + 1424#64) ↦₆₄ x.pl) ∗ ((Wof a + 848#64) ↦₆₄ x.c0) ∗
        ((Wof a + 856#64) ↦₆₄ x.d0)) ∗ ConLecheX86.F2.Prove.F1.Gap.GapCells (Wof a) false ∗
          ConLecheX86.F2.Prove.F1.PsLines2.RdMem (Wof a) ∗ ConLecheX86.F2.Prove.F1.Gap.FarMem (Wof a) x.sm false := by
    rw [hpa, hpl, hc0, hd0, hsm, gapZ_cells]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono (ConLecheX86.F2.Compose.Bridge.FrPreRd.rdZ_tab _)
      (farMem_zero (mapOf_is hok) (Wof a))))
  have hfr : RO3 code ro k0 k1 a ∗ (FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a) ∗
      (ConLecheX86.F2.Compose.FrPost.SideLay (mapOf a) (Wof a) a.b.size ∗
        (((ConLecheX86.F2.Compose.FrPost.FrameJ5.CapLay (mapOf a) (Wof a) a.b.size (Lof a) ∗ (ConLecheX86.F2.Compose.Again0 (Wof a) ∗ anyHeap)) ∗
            Cells3 (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6WJ a) ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6ZJ
              (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6AJ (mapOf a) a.b.size)) ∗
          (anyHeap ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a))))) ⊢ FrFJ5 a := by
    unfold FrFJ5 FrFJ5o
    refine entails_trans (sepConj_mono_left hfrro) ?_
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (entails_anyHeap _))))))) ?_
    rw [ac_frJ62]
    refine sepConj_mono_right (sepConj_mono ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (entails_anyHeap _)))))
    exact cntZ_lay (Wof a)
  have hgoal := hGroups (T := ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
    (F := lineFc (mapOf a).cStrbuf) (room := room) (H := hoistV) (preB := preB)
    (Wof a) (B a) (loR a) e x (FrFJ5 a)
    (RO3 code ro k0 k1 a)
    (memRegion (loR a) (e.regs.rsp.toBitVec.toNat - (loR a).toNat))
    (FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a) ∗
      (ConLecheX86.F2.Compose.FrPost.SideLay (mapOf a) (Wof a) a.b.size ∗
        (((ConLecheX86.F2.Compose.FrPost.FrameJ5.CapLay (mapOf a) (Wof a) a.b.size (Lof a) ∗ (ConLecheX86.F2.Compose.Again0 (Wof a) ∗ anyHeap)) ∗
            Cells3 (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6WJ a) ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6ZJ
              (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6AJ (mapOf a) a.b.size)) ∗
          (anyHeap ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a)))))
    h14 h15 (biPre (mapOf a) (Wof a) a.b.size ∗
      ((viPre (mapOf a) (Wof a) a.b.size ∗ LimbLay (mapOf a).toLMap (Wof a)) ∗ RoCells x.bi.ws x.bi.bs))
    (IdCells (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)))
    (declPre (mapOf a).toLMap (Wof a))
    (ConLecheX86.Prove.F9.FrPreLCellsM.ownCells (mapOf a).toLMap (Wof a) ∗
      ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf))
    ((FixOwn a ∗ ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf)) ∗ RO3 code ro k0 k1 a)
    ((Wof a + 1104#64) ↦₆₄ 0#64)
    (orderPre (mapOf a).toLMap (Wof a) ∗ (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).hoistBytes) ∗
      (hPre (mapOf a).toLMap (Wof a) ∗ (depsA ↦ᵣ depsBytes))))
    ((((Wof a + 1416#64) ↦₆₄ 0#64) ∗ ((Wof a + 1424#64) ↦₆₄ 0#64) ∗
      ((Wof a + 848#64) ↦₆₄ 0#64) ∗ ((Wof a + 856#64) ↦₆₄ 0#64)) ∗ ((((Wof a + 3696#64) ↦₆₄ 0#64) ∗ MaskScr (Wof a)) ∗
        ((ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RdZ (Wof a) ∗ zbytes (Wof a + 3112960#64) 20480) ∗ (((Wof a + 2184#64) ↦₆₄ ConLecheX86.Compose.OuterCap.smallBit (Lof a)) ∗
          ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.FarZ (mapOf a) (Wof a)))))
    hbi hid hde hf hfx hw0 hoh hw4 (entails_refl _) hfr
  exact entails_trans (Entails.of_eq
    (ac_split12J2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hgoal

end ConLecheX86.F2.Compose.Bridge.FrPreJ5

/-! ## The axioms of what this file adds -/
