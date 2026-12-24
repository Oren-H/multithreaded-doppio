import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.Bridge.FrPreJ5Closed
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M
import ConLecheX86.F2.Compose.PinsF2MFrPost2
import ConLecheX86.F2.Compose.Bridge.FrPreSplit12J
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

open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI_SM C_BIH)
open ConLecheX86.Check (Code CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ (biJ cPbuf_ofL)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5 xgJ5_ok xgJ5_vi)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit12J (viOfLM)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf mapAtOf_ok)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5M (sigC_pre_mk)

namespace ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep

open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit12J (rest6WJ rest6ZJ rest6AJ)

/-! ## Stage 7: `KeepR`'s five words out of stage 6's rest -/

/-- The offsets of `KeepR`'s five words: S_STACK_TOP, S_ARENA_B, S_PARSE_DONE, S_WBASE, S_WORK_LEN. -/
def T7 : List Nat := [1216, 2144, 4088, 512, 1208]

/-- `KeepR`'s four single words in stage 6's rest, in its order. -/
def keepW (a : CallArgs) : List (Nat × BitVec 64) :=
  [(1216, ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a), (2144, ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a),
    (512, Wof a), (1208, BitVec.ofNat 64 (Lof a))]

#kernel_rfl rest6WJ_T7_fn (fun (a : CallArgs) => (rest6WJ a).filter (fun p => inT T7 p.1)) (fun (a : CallArgs) => keepW a)

theorem rest6WJ_T7 (a : CallArgs) : (rest6WJ a).filter (fun p => inT T7 p.1) = keepW a := congrFun rest6WJ_T7_fn a

set_option maxRecDepth 100000 in
theorem rest6ZJ_T7 : rest6ZJ.filter (inT T7) = [4088] := by
  decide

#kernel_rfl rest6AJ_T7_fn (fun (M : LMap) (inl : Nat) => (rest6AJ M inl).filter (fun p => inT T7 p.1)) (fun (_ : LMap) (_ : Nat) => ([] : List (Nat × Nat × Nat)))

theorem rest6AJ_T7 (M : LMap) (inl : Nat) : (rest6AJ M inl).filter (fun p => inT T7 p.1) = [] := congrFun (congrFun rest6AJ_T7_fn M) inl

variable [XHost]

omit [XHost] in
/-- Stage 7's pick as cells is `KeepR a` (the S_PARSE_DONE word at any value). -/
theorem cells_keepR (a : CallArgs) :
    ConLecheX86.Compose.Bridge.FrPreSplitM.Cells3 (Wof a) (keepW a) [4088] [] ⊢ ConLecheX86.F2.Compose.PinsM.Keep.KeepW a := by
  have e : ConLecheX86.Compose.Bridge.FrPreSplitM.Cells3 (Wof a) (keepW a) [4088] [] =
      ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ((Wof a + 4088#64) ↦₆₄ 0#64) ∗ ((Wof a + 512#64) ↦₆₄ Wof a) ∗
        ((Wof a + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof a)) := by
    simp only [ConLecheX86.Compose.Bridge.FrPreSplitM.Cells3, keepW, cellsAt, List.map_cons, List.map_nil,
      ConLecheX86.Prove.F0.Layout.zeroAreas, sepConj_emp]
    ac_rfl
  rw [e]
  unfold ConLecheX86.F2.Compose.PinsM.Keep.KeepW
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (sepExists_intro (P := fun v : BitVec 64 => (Wof a + 4088#64) ↦₆₄ v) 0#64)))

/-- **Stage 7**: stage 6's rest gives `KeepR a` and what is left goes to `anyHeap`. -/
theorem rest6_keepR (a : CallArgs) :
    ConLecheX86.Compose.Bridge.FrPreSplitM.Cells3 (Wof a) (rest6WJ a) rest6ZJ (rest6AJ (mapOf a) a.b.size) ⊢
      ConLecheX86.F2.Compose.PinsM.Keep.KeepW a ∗ anyHeap := by
  rw [ConLecheX86.Compose.Bridge.FrPreSplitM.take (Wof a) (rest6WJ a) rest6ZJ (rest6AJ (mapOf a) a.b.size) T7,
    rest6WJ_T7, rest6ZJ_T7, rest6AJ_T7]
  exact sepConj_mono (cells_keepR a) (entails_anyHeap _)

omit [XHost] in
theorem ac_frJ62K (Cap Lay SL FR AH K Cn Ag : SepProp) :
    (FR ∗ AH) ∗ (Lay ∗ (SL ∗ (((Cap ∗ (Ag ∗ AH)) ∗ (K ∗ AH)) ∗ (AH ∗ Cn)))) =
      (Cap ∗ (Cn ∗ (Lay ∗ (SL ∗ (FR ∗ (AH ∗ (AH ∗ (AH ∗ AH)))))))) ∗ (K ∗ Ag) := by
  ac_rfl

end ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep

namespace ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep

variable [XHost]

def FrPreJ5KStmt : Prop :=
  ∀ {code ro : Program} {k0 k1 : Nat} {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)}
    (D : Nat) (a : CallArgs) (e : MachineData)
    (x : Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV),
    BootOK a → ElOK a → SliceOk a.work a.wlen →
    e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    x.ids = ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size) →
    x.wi = ConLecheX86.Prove.F9.FrPreLCellsM.wiOf (mapOf a).toLMap (Wof a)
      (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a)) →
    x.o = ConLecheX86.F2.Compose.Bridge.FrPreJ.orderGhostJ (mapOf a) (Wof a) →
    x.hi = ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hiOf a →
    x.i0 = 0#64 → x.pa = 0#64 → x.pl = 0#64 →
    x.c0 = 0#64 → x.d0 = 0#64 →
    x.bi.img = ConLecheX86.F2.Prove.F0.LayoutM.img0M (mapOf a) (Wof a) a.b.size →
    x.bi.hs = List.replicate C_BIH (0 : BitVec 32) →
    x.bi.bt = 0#64 → x.bi.bf = 0#64 →
    x.bi.vi = viOfLM (mapOf a) (Wof a) a.b.size →
    x.tb = at' (Wof a) (mapOf a).tail → x.pb = (mapOf a).cPbuf →
    x.inA = a.inp → x.inB = bytesOf a.b →
    x.sm = ConLecheX86.Compose.OuterCap.smallBit (ConLecheX86.Prove.F9.ClCheck.Lof a) →
    (textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1) →
    (RO3 code ro k0 k1 a ⊢ RoCells x.bi.ws x.bi.bs ∗ RO3 code ro k0 k1 a) →
    (RO3 code ro k0 k1 a ⊢ (depsA ↦ᵣ depsBytes) ∗ RO3 code ro k0 k1 a) →
    (RO3 code ro k0 k1 a ⊢ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap) →
    ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗ zbytes (Wof a + 4096#64) 2093016 ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a ∗ RO3 code ro k0 k1 a ⊢
      (withArea (frMainC (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
          hoistV preB) D).pre (x, loR a) e ∗ (FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a)

end ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep

namespace ConLecheX86.F2.Compose.Bridge.FrPreJ5

variable [XHost]

theorem fr_preJ5K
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
          hoistV preB) D).pre (x, loR a) e ∗ (FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a) := by
  rw [ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.hole_rn a hok, sepConj_assoc
    (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HoleR a), sepConj_assoc (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a))]
  refine entails_trans (fr_pre_split12J a hok (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a) ∗
    ((ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RdZ (Wof a) ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.MtZ (Wof a)) ∗ RO3 code ro k0 k1 a))) ?_
  rw [← sepConj_assoc anyHeap (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a))]
  refine entails_trans (ConLecheX86.F2.Compose.Bridge.FrPreJ5.gap_out (rest5_cap a) (hStackArea a e hb hok hs hsp) (hIdCells a hok) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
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
    rw [hpa, hpl, hc0, hd0, hsm, ConLecheX86.F2.Compose.Bridge.FrPreJ5.gapZ_cells]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono (ConLecheX86.F2.Compose.Bridge.FrPreRd.rdZ_tab _)
      (ConLecheX86.F2.Compose.Bridge.FrPreJ5.farMem_zero (mapOf_is hok) (Wof a))))
  have hfr : RO3 code ro k0 k1 a ∗ (FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a) ∗
      (ConLecheX86.F2.Compose.FrPost.SideLay (mapOf a) (Wof a) a.b.size ∗
        (((ConLecheX86.F2.Compose.FrPost.FrameJ5.CapLay (mapOf a) (Wof a) a.b.size (Lof a) ∗ (ConLecheX86.F2.Compose.Again0 (Wof a) ∗ anyHeap)) ∗
            Cells3 (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6WJ a) ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6ZJ
              (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.rest6AJ (mapOf a) a.b.size)) ∗
          (anyHeap ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.CntZ (Wof a))))) ⊢ FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a := by
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_right (ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep.rest6_keepR a)))))) ?_
    unfold FrFJ5 FrFJ5o ConLecheX86.F2.Compose.PinsM.Keep.KeepR
    refine entails_trans (sepConj_mono_left hfrro) ?_
    rw [ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep.ac_frJ62K]
    refine sepConj_mono_left (sepConj_mono_right (sepConj_mono ?_ (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (entails_anyHeap _))))))
    exact ConLecheX86.F2.Compose.Bridge.FrPreJ5.cntZ_lay (Wof a)
  have hgoal := hGroups (T := ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
    (F := lineFc (mapOf a).cStrbuf) (room := room) (H := hoistV) (preB := preB)
    (Wof a) (B a) (loR a) e x (FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a)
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

theorem fr_preJ5K_stmt : ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep.FrPreJ5KStmt := by
  unfold ConLecheX86.F2.Compose.Bridge.FrPreJ5Keep.FrPreJ5KStmt
  intro code ro k0 k1 room preB
  exact fr_preJ5K idCells_of_layout orderCells_of_entryJ stack_areaJ fixedC16_of_ro3 fr_pre_of_groupsQC16

end ConLecheX86.F2.Compose.Bridge.FrPreJ5

/-! ## The axioms of what this file adds -/
