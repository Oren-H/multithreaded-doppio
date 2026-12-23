import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.Hand.Prove.F5c.ILPXPut2
import ConLecheX86.Hand.Lx.ModelG
import ConLecheX86.Hand.Prove.F5c.GxFacts2
import ConLecheX86.F2.Prove.F5c.ILPGoFacts
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F5c.ILPGoOut
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (WalkCells StackCells StackFit u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 stackCells_below)
open ConLecheX86.Prove.F5c.ILPGo.Out (fr_addr region7)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Out

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx
open ConLecheX86.Hand.Prove.F5c.ILPX.Put2

/-! ## The memory at the cut, from the block's own stack pointer -/

theorem lxTCells_eq (S lxb : BitVec 64) (ws : List (BitVec 64)) :
    LxTCells S lxb ws = ((S + 3632#64) ↦₆₄ lxb) ∗ (lxb ↦₆₄* ws) := rfl

theorem mem7_eq {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ lxAddr x (keyOf t)) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
        ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
        (((t.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ (x.lxb ↦₆₄* ls.lxws))) ∗ R) := rfl

theorem lpMem_eq {V : Tables2} (x : GXArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32)
    (ws : List (BitVec 64)) :
    LPMem x.toLPArgs B S r img vi gen ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗
      WalkCells S gen x.wbase ws ∗ StackCells x.lo r) := rfl

/-- **The memory at the cut in the block's terms**: the frame from the block's stack pointer `r`, the slot `j` of the
table at the text's address `A` as its TAG, KS and R cells, the other slots with the rest. -/
theorem mem7_out {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r S A : BitVec 64} {j : Nat} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hS : S = t.regs.r14.toBitVec) (hA' : lxAddr x (keyOf t) = A) (hA : A = x.lxb + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ls.lxws.length) :
    Mem7 x R ra t ls w0 w1 w2 w3 ⊢
      ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ A) ∗
      ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗
      ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0) ∗ (A ↦₆₄ lxTag ls.lxws j) ∗ ((A + 8#64) ↦₃₂ lxKS ls.lxws j) ∗
      ((A + 12#64) ↦₃₂ lxR ls.lxws j) ∗
      (StackCells x.lo r ∗ StoreCells2 t.regs.r15.toBitVec S ls.img ∗ V.cells S ls.vi ∗ x.L.cells ∗
        LimitCell S x.lim ∗ WalkCells S x.gen x.wbase x.ws ∗ ((S + 3632#64) ↦₆₄ x.lxb) ∗
        LxRest2 x.lxb ls.lxws j ∗ R) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  rw [mem7_eq, e1, e2, e3, e4, e5, e6, e7, e0, ← hS, hA', lxslot2_cells x.lxb A ls.lxws j hA hj]
  xent

/-- The visited handle back as a word. -/
theorem ofNat_hOf (t : MachineData) : BitVec.ofNat 64 (hOf t) = t.regs.rdi.toBitVec := by
  unfold hOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end ConLecheX86.Hand.Prove.F5c.ILPX.Out

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Lx
open ConLecheX86.Hand.Prove.F5c.ILPX.Put2 ConLecheX86.Hand.Prove.F5c.ILPX.Out

variable [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The region of `inst_lparams_gx__out`**: from the cut `.out r ls w0 w1 w2 w3` every run returns with the walk's
post: the model's answer `r`, the ghost store `ls.st`, the table after the three stores of the visit's slot, whose
image is the model's state after the walk. -/
theorem r_out {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.out r ls w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hpreX, hpairs, hsh, hdec0, hlxb, hrbx, hrbp, hr12, hrdi, hdec, hlp, hfit⟩, hN⟩,
    ⟨⟨hsacc, hvacc0, hlacc, hwA, hsa⟩, hlxacc⟩, hal⟩ := id hF
  obtain ⟨hxb, hks, hvs, hvus, hpok, hpa1, hrec, hrecN, hus0, hus, hn1, hn⟩ := hpairs
  have hslack : cStackSlack = 1048576 := rfl
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by have := hfit.1; omega
  obtain ⟨hrs, hws⟩ := StackArea.guard hsa (slack := 56) hlo56
  rw [← hsp] at hrs hws
  have hh : hOf t < 2 ^ 32 := hrdi
  have hkey : keyOf t = keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t) := by
    show t.regs.r12.toBitVec ^^^ t.regs.rdi.toBitVec = _
    rw [hr12, ofNat_hOf]
  have hjeq : slotX (keyOf t) = slOf x.key (hOf t) := by
    show lxSlot (keyOf t) = lxSlot (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t))
    rw [hkey]
  have hjlt : slOf x.key (hOf t) < 2 ^ 20 := ConLecheX86.Hand.Prove.F5c.GxFacts.lxSlot_lt _
  have hlen : ls.lxws.length = lxTblWordsN := hls.shape.1
  have hj : 2 * slOf x.key (hOf t) + 1 < ls.lxws.length := by
    rw [hlen]; show _ < 2097152; omega
  have hA : lxAddr x (keyOf t) = x.lxb + BitVec.ofNat 64 (16 * slOf x.key (hOf t)) := by
    show x.lxb + BitVec.ofNat 64 (16 * slotX (keyOf t)) = _
    rw [hjeq]
  have hpa : 4 * x.pa < 2 ^ 32 := pa_lt_of_rec hpok hrec
  have hks0 : (x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 ≠ 0#32 := ks_ne_of_rec hpa1 hrec
  have hNc : u32Of x.L.xws (x.pa - 1) = x.n := by rw [← recN_cell]; exact hrecN
  have hnv : x.n ≤ x.L.vsL.length := by have := hpreX.2.2.1.1; omega
  have hKS : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * x.pa) := by
    rw [hbx, hrbx, hks]; rfl
  have hr' : (BitVec.ofNat 32 r).toNat = r := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hr32
  have himg : lxImg x.L.xb (lxPutW2 ls.lxws (slOf x.key (hOf t)) (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t))
      ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32) (BitVec.ofNat 32 r)) x.L.xws =
      lxPut (slOf x.key) x.key (lxImg x.L.xb ls.lxws x.L.xws) (hOf t) r := by
    have e := lxImg_put2 (pb := x.L.xb) (tws := ls.lxws) (pws := x.L.xws) (us := x.us) (n := x.n) (pa := x.pa)
      (h := hOf t) hlen hus hn hh hpa hks0 hNc (BitVec.ofNat 32 r)
    rw [hr'] at e
    exact e
  have hfinal : goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (r, { st := ls.st, lx := (lxImg x.L.xb
      (lxPutW2 ls.lxws (slOf x.key (hOf t)) (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t))
        ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32) (BitVec.ofNat 32 r)) x.L.xws) }) := by
    rw [himg]; exact hrun
  have hshape' : LxShape ls.st x.L.xb (lxPutW2 ls.lxws (slOf x.key (hOf t))
      (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
      (BitVec.ofNat 32 r)) x.L.xws :=
    LxShape.put2 (pa := x.pa) hls.shape hus hus0 hn hn1 hh hpa hpa1 hrec hNc
      (ConLecheX86.Hand.Prove.F5c.ILPX.viewLs_ext hls.ext hvus) hnv (BitVec.ofNat 32 r)
  have hd0 : (x.st.decodeE (hOf t)).isSome := by
    obtain ⟨E, hE⟩ := hdec
    show (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
    rw [hE]; rfl
  have hl0 : ConLecheX86.Prove.F5c.LvOK x.L.ksL x.L.vsL x.st = true :=
    ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hpreX.2.2.1
  have hdec' : LxDec ls.st (lxImg x.L.xb (lxPutW2 ls.lxws (slOf x.key (hOf t))
      (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
      (BitVec.ofNat 32 r)) x.L.xws) := by
    rw [himg]
    exact (gxGo_grows (hOf t) (LS.msX x (LS.ofArgs x)) r (putX x (LS.msX x ls) (hOf t) r) hpreX.1.wf2 hl0 hd0
      hdec0 hrun).2.2.2
  have hwA' : WrOK (lxAddr x (keyOf t)) 16 := by
    rw [hA]; exact hlxacc.1.sub (16 * slOf x.key (hOf t)) 16 (by show _ ≤ 8 * 4194304; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Out.wpS_ent
    (mem7_out hsp (congrArg UInt64.toBitVec h14) rfl hA hj) ?_
  have e0 := (fr_addr hsp).1
  rw [hkey] at hA hwA' ⊢
  generalize lxAddr x (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t)) = A at hwA' hA ⊢
  as_aux_lemma =>
    xrunH hk
    xend
    have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    rw [hres, hKS] at hm
    refine go_ret ls.st ls.img ls.vi (lxPutW2 ls.lxws (slOf x.key (hOf t))
        (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
        (BitVec.ofNat 32 r))
      (by show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; bv_omega)
      hdf ⟨hbx, hbp, h12, rfl, h14, h15⟩ hkept
      ⟨by rw [hrax]; exact hfinal, hls.img, hls.vok, hls.vacc, hls.step, hshape', hdec'⟩ ?_
    rw [lxTCells_eq, lpMem_eq, stackCells_below (n := 56) hlo56,
      ← lxslot2_join x.lxb A ls.lxws (slOf x.key (hOf t)) hA hj, ← hsp, region7, ← congrArg UInt64.toBitVec h14, e0]
    xsep hm

end ConLecheX86.Hand.Prove.F5c.ILPX
