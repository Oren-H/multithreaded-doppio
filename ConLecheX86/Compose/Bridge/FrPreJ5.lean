import ConLecheX86.Compose.Bridge.FrPreJ
import ConLecheX86.Compose.Bridge.FrPreSplit12J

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

open ConLecheX86.Compose.Bridge.FrPreSplit4M (viPre)
open ConLecheX86.Compose.Bridge.FrPreSplit12J (rest5WJ rest5ZJ rest5AJ fr_pre_split12J viOfLM vi_cellsLM
  rest5_cap instOK_capGJ lgSideM_le)
open ConLecheX86.Compose.FrPost.FrameJ5 (LimbLay FrLayoutJ5 FrFJ5 FrFJ5o cLimb_ofL)
open ConLecheX86.Compose.Bridge.FrPreJ (orderGhostJ orderCells_of_entryJ stack_areaJ fr_pre_of_groupsQC16
  fixedC16_of_ro3)

namespace ConLecheX86.Compose.Bridge.FrPreJ5

variable [XHost]

omit [XHost] in
/-- The factors after `fr_pre_split12J` and the read-only split, reassociated into `fr_pre_of_groupsQC16`'s left
side (variables only). -/
theorem ac_split12J (LL L5 Own HP IW IB DP w0 w1 w2 w3 w4 FX BP OP P0 P1 P2 Zs Vi Rst AH Dp RC RO : SepProp) :
    (LL ∗ L5) ∗ (Own ∗ HP ∗ (IW ∗ IB) ∗ DP ∗ (w0 ∗ w1 ∗ w2 ∗ w3 ∗ w4) ∗ FX ∗ BP ∗ OP ∗
        ((P0 ∗ P1 ∗ P2 ∗ Zs) ∗ (Vi ∗ Rst))) ∗ AH ∗ (Dp ∗ (RC ∗ RO)) =
      ((BP ∗ ((Vi ∗ LL) ∗ RC)) ∗ ((IW ∗ IB) ∗ (DP ∗ (Own ∗ P2))) ∗ ((FX ∗ P1) ∗ RO) ∗ w0 ∗
          (OP ∗ (P0 ∗ (HP ∗ Dp))) ∗ (w1 ∗ w2 ∗ w3 ∗ w4)) ∗
        (Zs ∗ (L5 ∗ (Rst ∗ AH))) := by
  ac_rfl

omit [XHost] in
/-- The frame's factors with the cap words' share in front (variables only). -/
theorem ac_frJ6 (Cap Lay FR AH Rst : SepProp) :
    (FR ∗ AH) ∗ (Lay ∗ (((Cap ∗ AH) ∗ Rst) ∗ AH)) = Cap ∗ (Lay ∗ (FR ∗ (AH ∗ (AH ∗ (Rst ∗ AH))))) := by
  ac_rfl

theorem fr_preJ5 {code ro : Program} {k0 k1 : Nat} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)} (D : Nat) (a : CallArgs) (e : MachineData)
    (x : Args (ConLecheX86.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV)
    (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen)
    (h14 : e.regs.r14.toBitVec = Wof a) (h15 : e.regs.r15.toBitVec = B a)
    (hsp : e.regs.rsp.toBitVec = top a - 8#64)
    (hids : x.ids = idsImg0 (mapOf a) (Wof a))
    (hwi : x.wi = wiOf (mapOf a) (Wof a) (declImg0 (mapOf a) (Wof a)))
    (ho : x.o = orderGhostJ (mapOf a) (Wof a)) (hhi : x.hi = hiOf a)
    (hi0 : x.i0 = 0#64) (hpa : x.pa = a.pins) (hpl : x.pl = BitVec.ofNat 64 a.pb.size)
    (hc0 : x.c0 = 0#64) (hd0 : x.d0 = 0#64)
    (hbimg : x.bi.img = ConLecheX86.Prove.F0.LayoutM.img0M (mapOf a) (Wof a) a.b.size)
    (hbhs : x.bi.hs = List.replicate C_BIH (0 : BitVec 32))
    (hbbt : x.bi.bt = 0#64) (hbbf : x.bi.bf = 0#64)
    (hbvi : x.bi.vi = viOfLM (mapOf a) (Wof a) a.b.size)
    (htb : x.tb = at' (Wof a) (mapOf a).tail) (hpbx : x.pb = (mapOf a).cPbuf)
    (hinA : x.inA = a.inp) (hinB : x.inB = bytesOf a.b)
    (hdup : textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1)
    (hrc : RO3 code ro k0 k1 a ⊢ RoCells x.bi.ws x.bi.bs ∗ RO3 code ro k0 k1 a)
    (hdeps : RO3 code ro k0 k1 a ⊢ (depsA ↦ᵣ depsBytes) ∗ RO3 code ro k0 k1 a)
    (hfrro : RO3 code ro k0 k1 a ⊢ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ConLecheX86.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ∗ RO3 code ro k0 k1 a ⊢
      (ConLecheX86.Compose.Bridge.withArea (frMainC (ConLecheX86.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV
          preB) D).pre (x, ConLecheX86.Prove.F9.ClCheck.ELM.lo a) e ∗ FrFJ5 a := by
  refine entails_trans (fr_pre_split12J a hok (RO3 code ro k0 k1 a)) ?_
  have hro3all : RO3 code ro k0 k1 a ⊢
      (depsA ↦ᵣ depsBytes) ∗ RoCells x.bi.ws x.bi.bs ∗ RO3 code ro k0 k1 a :=
    entails_trans hdeps (sepConj_mono_right hrc)
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hro3all))) ?_
  simp only [Words]
  have hbi : biPre (mapOf a) (Wof a) a.b.size ∗
      ((viPre (mapOf a) (Wof a) a.b.size ∗ LimbLay (mapOf a) (Wof a)) ∗ RoCells x.bi.ws x.bi.bs) ⊢
      BiCells (ConLecheX86.Compose.Bridge.FrontTM.frontT (mapOf a)) (B a) (Wof a) x.bi.img x.bi.vi x.bi.hs x.bi.bt x.bi.bf x.bi.ws x.bi.bs := by
    rw [hbimg, hbhs, hbbt, hbbf, hbvi,
      vi_cellsLM (mapOf a) (Wof a) a.b.size (cLimb_ofL (ConLecheX86.Prove.F9.ClCheck.Lof a))]
    exact biCells_of_split (ConLecheX86.Compose.Bridge.FrontTM.frontT (mapOf a)) (mapOf a) (Wof a) a.b.size _ x.bi.ws x.bi.bs
  have hid : idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a) ⊢ IdCells (Wof a) x.ids := by
    rw [hids]; exact idCells_of_layout a
  have hde : declPre (mapOf a) (Wof a) ⊢ DeclCells (Wof a) ((lineFc (mapOf a).cStrbuf).d x.wi) := by
    rw [hwi]; exact declCells_init (mapOf a) (Wof a)
  have hf : ownCells (mapOf a) (Wof a) ∗ ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ⊢
      (lineFc (mapOf a).cStrbuf).cells (Wof a) x.wi := by
    rw [hwi, ConLecheX86.Prove.F1.PgView.lineFc_cells]
    have h := ConLecheX86.Prove.F9.FrPreLokM.own_lcellsC (mapOf_is hok) (Wof a) (declImg0 (mapOf a) (Wof a))
      (ConLecheX86.Prove.F9.ClEnvGeomM.wEnd_of_call hb hok hs)
    refine entails_trans (Entails.of_eq ?_) h
    simp only [ConLecheX86.Prove.F9.FrPreLokM.ownCellsC, ConLecheX86.Prove.F9.FrPreLokM.strWords, cellsAt,
      sepConj_emp, S_STRBUF_BYTES]
  have hfx := fixedC16_of_ro3 (code := code) (ro := ro) (k0 := k0) (k1 := k1) a preB x hdup htb hpbx hinA hinB
  have hw0 : ((Wof a + 1104#64) ↦₆₄ 0#64) ⊢ (Wof a + 1104#64) ↦₆₄ x.i0 := by
    rw [hi0]; exact entails_refl _
  have hoh : orderPre (mapOf a) (Wof a) ∗ (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cHoistix) ∗
      (hPre (mapOf a) (Wof a) ∗ (depsA ↦ᵣ depsBytes))) ⊢
      OrderCells (Wof a) x.o ∗ hoistV.cells (Wof a) x.hi := by
    rw [ho, hhi]
    refine sepConj_mono (orderCells_of_entryJ (mapOf a) (Wof a)) ?_
    refine entails_trans (Entails.of_eq ?_) (ConLecheX86.Compose.Bridge.FrPreHcellsC16.hcells_of_layout a)
    rw [hPre, sepConj_assoc]
    exact sepConj_left_comm _ _ _
  have hw4 : (((Wof a + 1416#64) ↦₆₄ a.pins) ∗ ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size) ∗
      ((Wof a + 848#64) ↦₆₄ 0#64) ∗ ((Wof a + 856#64) ↦₆₄ 0#64)) ⊢
      ((Wof a + 1416#64) ↦₆₄ x.pa) ∗ ((Wof a + 1424#64) ↦₆₄ x.pl) ∗ ((Wof a + 848#64) ↦₆₄ x.c0) ∗
        ((Wof a + 856#64) ↦₆₄ x.d0) := by
    rw [hpa, hpl, hc0, hd0]; exact entails_refl _
  have hstk : zbytes (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO) ⊢
      memRegion (ConLecheX86.Prove.F9.ClCheck.ELM.lo a)
        (e.regs.rsp.toBitVec.toNat - (ConLecheX86.Prove.F9.ClCheck.ELM.lo a).toNat) :=
    stack_areaJ a e hb hok hs hsp
  have hfr : RO3 code ro k0 k1 a ∗ (FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a) ∗
      (Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) ∗ anyHeap)) ⊢ FrFJ5 a := by
    have hal : (Wof a).toNat % 8 = 0 := by
      have hp := ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work
      have hok' := hok
      simp only [ElOK, Lof, W_SMALL_MIN] at hok'
      have h2 := ConLecheX86.Prove.F9.ClCheck.wbase_aligned a.work a.wlen hs (by omega)
      have hwa : (Wof a).toNat % 2 ^ 21 = 0 := h2.2
      omega
    have hI := instOK_capGJ (mapOf a) (Lof a) (mapOf_is hok) (Wof a) a.b.size (Lof a) hal
      (ConLecheX86.Prove.F9.ClEnvGeomM.wEnd_of_call hb hok hs)
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (rest5_cap a hI (lgSideM_le (mapOf a) a.b.size))))) ?_
    unfold FrFJ5 FrFJ5o
    refine entails_trans (sepConj_mono_left hfrro) ?_
    rw [ac_frJ6]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _)))
  have hgoal := fr_pre_of_groupsQC16 (T := ConLecheX86.Compose.Bridge.FrontTM.frontT (mapOf a)) (F := lineFc (mapOf a).cStrbuf) (room := room)
    (H := hoistV) (preB := preB) (Wof a) (B a) (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) e x (FrFJ5 a)
    (RO3 code ro k0 k1 a)
    (zbytes (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO))
    (FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a) ∗
      (Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) ∗ anyHeap))
    h14 h15 (biPre (mapOf a) (Wof a) a.b.size ∗
      ((viPre (mapOf a) (Wof a) a.b.size ∗ LimbLay (mapOf a) (Wof a)) ∗ RoCells x.bi.ws x.bi.bs))
    (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) (declPre (mapOf a) (Wof a))
    (ownCells (mapOf a) (Wof a) ∗ ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf))
    ((FixOwn a ∗ ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf)) ∗ RO3 code ro k0 k1 a)
    ((Wof a + 1104#64) ↦₆₄ 0#64)
    (orderPre (mapOf a) (Wof a) ∗ (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cHoistix) ∗
      (hPre (mapOf a) (Wof a) ∗ (depsA ↦ᵣ depsBytes))))
    (((Wof a + 1416#64) ↦₆₄ a.pins) ∗ ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size) ∗
      ((Wof a + 848#64) ↦₆₄ 0#64) ∗ ((Wof a + 856#64) ↦₆₄ 0#64))
    hbi hid hde hf hfx hw0 hoh hw4 hstk hfr
  exact entails_trans (Entails.of_eq
    (ac_split12J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hgoal

end ConLecheX86.Compose.Bridge.FrPreJ5

/-! ## The axioms of what this file adds -/
