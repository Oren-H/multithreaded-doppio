import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.Hand.Lx.ModelG
import ConLecheX86.Prove.F5c.ILPGoLet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split stackCells_room)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Let

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx

/-! ## The memory of a cut at its stack pointer -/

/-- The store's cells besides the arena units. -/
def SRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

theorem sc_eq (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = X86WP.Heap.pointsToWords32 B img.us ∗ SRest S img := rfl

variable [XHost]

/-- `Mem7` at the cut's stack pointer `r` (`r + 56` = the entry's), arena `B`, state block `S`, the arena units
apart. -/
def M7 {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (B S r : BitVec 64) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ (((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗
    ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0)) ∗ StackCells x.lo r ∗
    (((X86WP.Heap.pointsToWords32 B ls.img.us ∗ SRest S ls.img) ∗ V.cells S ls.vi ∗ x.L.cells ∗
      LimitCell S x.lim ∗ WalkCells S x.gen x.wbase x.ws ∗ LxTCells S x.lxb ls.lxws) ∗ R)

/-- The frame a call keeps (the return cell, the pushed words, the caller's frame). -/
def Fr {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r w0 w1 w2 w3 : BitVec 64) :
    SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ (((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗
    ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0)) ∗ R

omit [XHost] in
theorem mem7_eq {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) {r : BitVec 64} (hr : t.regs.rsp.toBitVec = r + 56#64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = M7 x R ra t t.regs.r15.toBitVec t.regs.r14.toBitVec r ls w0 w1 w2 w3 := by
  have e8 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show _ ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ _) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ _) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ _) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
    ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
      LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R) = _
  rw [hr, e8, e16, e24, e32, e40, e48, e56, sc_eq]
  rfl

omit [XHost] in
/-- A cut's memory from the stepped form (the frame's registers as the entry's). -/
theorem mem7_of {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 B S r : BitVec 64} {m : DataMem} (hr : t.regs.rsp.toBitVec = r + 56#64)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec)
    (hm : m ⊨ M7 x R ra t B S r ls w0 w1 w2 w3) : m ⊨ Mem7 x R ra t ls w0 w1 w2 w3 := by
  rw [mem7_eq x R ra t ls w0 w1 w2 w3 hr, ← hB, ← hS]; exact hm

/-! ## The header bit -/

omit [XHost] in
/-- `testl $512` on a 32-bit unit: zero iff bit 9 of the unit is clear. -/
theorem lp_zero32 (u : BitVec 32) : (u &&& 512#32 = 0#32) ↔ ConLecheX86.Prove.Store.fld (u.setWidth 64) 9 1 = 0 := by
  have e : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
    apply BitVec.eq_of_toNat_eq
    have := u.isLt
    simp only [BitVec.toNat_setWidth]
    lia
  have := ConLecheX86.Prove.F5c.ILPGo.Let.lp_zero (u.setWidth 64)
  rwa [e] at this

omit [XHost] in
theorem lp_ne32 (u : BitVec 32) : ((u &&& 512#32 == 0#32) = false) ↔ ConLecheX86.Prove.Store.fld (u.setWidth 64) 9 1 = 1 := by
  rw [beq_eq_false_iff_ne, ne_eq, lp_zero32]
  unfold ConLecheX86.Prove.Store.fld
  lia

omit [XHost] in
/-- The header bit of a node of the image (bit 9 of its header unit) is the model's `hasLP`. -/
theorem lp_of_hdr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle}
    (hd : (st.decodeE c).isSome) :
    (ConLecheX86.Prove.Store.fld (hdrAt img.us c) 9 1 = 1) = (st.hasLP c = true) := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  obtain ⟨⟨res, hh⟩, -⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  rw [ConLecheX86.Prove.F5c.ILPGo.Let.hasLP_eq]; exact hh.lp

omit [XHost] in
/-- `testl $512` zero: the child is at its cutoff. -/
theorem lp_false {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle}
    (hd : (st.decodeE c).isSome) (hz : img.us.getD c 0#32 &&& 512#32 = 0#32) :
    st.hasLP c = false := by
  have h1 : ConLecheX86.Prove.Store.fld (hdrAt img.us c) 9 1 = 0 := (lp_zero32 _).mp hz
  have h2 := lp_of_hdr hok hd
  cases hh : st.hasLP c with
  | false => rfl
  | true => rw [hh] at h2; have h3 : ConLecheX86.Prove.Store.fld (hdrAt img.us c) 9 1 = 1 := Eq.mpr h2 rfl; lia

omit [XHost] in
/-- `testl $512` not zero: the child is walked. -/
theorem lp_true {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle}
    (hd : (st.decodeE c).isSome) (hz : (img.us.getD c 0#32 &&& 512#32 == 0#32) = false) :
    st.hasLP c = true :=
  Eq.mp (lp_of_hdr hok hd) ((lp_ne32 _).mp hz)

/-! ## The recursive call -/

set_option maxHeartbeats 4000000 in
/-- **The recursive call at a child** (`callq inst_lparams_gx`, the child in `rdi`, past its cutoff): the walk at
the bound `N' = (s.rsp - 8 - lo) + 1 < N` (`Hyps.go`), the callee's ghost `LXArgs.at x ls`; after it the child's
walk from the model state `LS.msX x ls` (`Child`; the store's growth and the answer's decoding by
`gxGo_grows`), the frame's memory at the new ghost state. A give-up passes to `hE`. -/
theorem go_call {V : Tables2} {dm N : Nat} (H : Hyps V dm N) {x : GXArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {ls : LS V} {B S r w0 w1 w2 w3 : BitVec 64}
    (htgt : ∀ m, SepProp.Satisfies (M7 x R ra t B S r ls w0 w1 w2 w3) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "inst_lparams_ask").toBitVec)
    (hA : Frame V N x t 56 s) (hB : s.regs.r15.toBitVec = B) (hS : s.regs.r14.toBitVec = S)
    (hr : s.regs.rsp.toBitVec = r) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hc32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : (ls.st.decodeE s.regs.rdi.toBitVec.toNat).isSome)
    (hlp : ls.st.hasLP s.regs.rdi.toBitVec.toNat = true)
    (hE : ∀ (a' : Int64) (s'' : MachineData), GiveUp a' → s''.regs.r14 = t.regs.r14 → s''.regs.r15 = t.regs.r15 →
      s''.df = false → Kept t s'' → s''.dmem ⊨ anyHeap ∗ R → E a' s'')
    (hret : ∀ (s' : MachineData) (ls' : LS V),
      Child x t.regs.r14.toBitVec s.regs.rdi.toBitVec.toNat (LS.msX x ls) (afterCall s s').regs.rax.toBitVec.toNat
        ls' →
      Ext ls.st ls'.st → wpS rest Q E (afterCall s s') (SepProp.Satisfies (M7 x R ra t B S r ls' w0 w1 w2 w3))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s
      (SepProp.Satisfies (M7 x R ra t B S r ls w0 w1 w2 w3)) := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, ⟨tdf, ⟨hargs, hN⟩, hacc, hal⟩, hlim⟩ := hA
  obtain ⟨hpre, hpairs, hsh, hdx, hlxb, hrbx, hrbp, hr12, hrdi32, hdec0, hlp0, hfit⟩ := hargs
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := hacc
  have hsl : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have htl := t.regs.rsp.toBitVec.isLt
  have hlo := harea.1
  have hrn : r.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [← hr, hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hN' : (r - 8#64).toNat - x.lo.toNat + 1 < N := by lia
  have hc := H.go _ hN'
  have h8 : x.lo.toNat + 8 ≤ r.toNat := by lia
  have harea' : StackArea x.lo (r - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = r - 8#64 by rw [← hr, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrsp8 : s.regs.get64 .rsp - 8 = r - 8#64 := by rw [← hr]; rfl
  refine wpS_callR' htgt hc (x := LXArgs.at x ls) (F := Fr x R ra t r w0 w1 w2 w3) (D := 8) (by lia) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    rw [askCbX_pre]
    simp only [LPMem, LXArgs.at, M7, Fr, ConLecheX86.Prove.F5c.ILPGo.Let.ce_r15,
      ConLecheX86.Prove.F5c.ILPGo.Let.ce_r14, ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsp, sc_eq]
    rw [hB, hS, show s.regs.get64 .rsp = r from hr, hr, stackCells_split h8]
    xent
  ·
    rw [hr]; lia
  ·
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12⟩ := hpairs
    refine ⟨⟨⟨hls.img, hls.vok, ConLecheX86.F2.Prove.F5c.ILPGo.LPLists.OK.step hpre.2.2.1 hls.step.1 hls.ext,
      hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2⟩,
      ⟨hp1, hp2, hp3, viewLs_ext hls.ext hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12⟩, hls.shape, hls.dec, hlxb,
      ?_, ?_, ?_, hc32, Option.isSome_iff_exists.mp hdec, hlp, ⟨hfit1, ?_⟩⟩, ?_⟩
    · show s.regs.rbx.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb
      rw [hbx, h15]; exact hrbx
    · show s.regs.rbp.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb
      rw [hbp, h15]; exact hrbp
    · show s.regs.r12.toBitVec = keyW x.us x.n
      rw [h12]; exact hr12
    · show x.lo.toNat + 0 ≤ (callEntry s 0).regs.rsp.toBitVec.toNat
      rw [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsp, hr, hr8]; lia
    · show (callEntry s 0).regs.rsp.toBitVec.toNat < x.lo.toNat + ((r - 8#64).toNat - x.lo.toNat + 1)
      rw [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsp, hr]; lia
  ·
    intro s' _ mm hmm
    obtain ⟨st', hmm⟩ := ConLecheX86.Prove.F5c.ILPGo.Let.open_post hmm
    obtain ⟨img', hmm⟩ := ConLecheX86.Prove.F5c.ILPGo.Let.open_post hmm
    obtain ⟨vi', hmm⟩ := ConLecheX86.Prove.F5c.ILPGo.Let.open_post hmm
    obtain ⟨ws', hmm⟩ := ConLecheX86.Prove.F5c.ILPGo.Let.open_post hmm
    obtain ⟨⟨hrun, hok', hvok', hvacc', hstep', hsh', hdec''⟩, hmm⟩ :=
      ConLecheX86.Prove.F5c.ILPGo.Let.open_pure hmm
    have hrun' : goM x s.regs.rdi.toBitVec.toNat (LS.msX x ls) =
        some ((afterCall s s').regs.rax.toBitVec.toNat, LS.msX x ⟨st', img', vi', ws'⟩) := hrun
    obtain ⟨-, hext', hdec', -⟩ := gxGo_grows _ _ _ _ hls.img.wf2
      (ConLecheX86.Prove.F5c.lvOK_ext hls.ext (ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hpre.2.2.1)) hdec hls.dec hrun'
    have hext'' : Ext ls.st st' := hext'
    have hdecR : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome := hdec'
    have hvacc'' : V.acc s.regs.r14.toBitVec vi' := hvacc'
    rw [h14] at hvacc''
    have hls' := LS.OK.ofGo (ws' := ws') hls hext'' hok' hvok' hvacc'' hstep' hsh' hdec''
    refine hret s' ⟨st', img', vi', ws'⟩ ⟨?_, (kid_facts2 hok' hdecR).2.2, hls', hdecR⟩ hext'' mm ?_
    · show gxEnter (slOf x.key) x.key x.L.ksL x.L.vsL s.regs.rdi.toBitVec.toNat (LS.msX x ls) = _
      rw [gx_enter_go (s := LS.msX x ls) hlp]; exact hrun'
    · simp only [LPMem, LXArgs.at, M7, Fr, ConLecheX86.Prove.F5c.ILPGo.Let.ce_r15,
        ConLecheX86.Prove.F5c.ILPGo.Let.ce_r14, ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsp, sc_eq] at hmm ⊢
      rw [hB, hS, show s.regs.get64 .rsp = r from hr, hr] at hmm
      rw [stackCells_split h8]
      xsep hmm
  ·
    intro ra' a' s'' hg hm''
    obtain ⟨hg, hg14, hg15, hgdf, hgk⟩ := hg
    refine hE a' s'' hg (hg14.trans h14) (hg15.trans h15) hgdf
      (ConLecheX86.Prove.Exit.kept_trans hkept (hgk : Kept s s'')) ?_
    exact any_absorb (any_absorb hm'')
  ·
    refine ⟨⟨?_, ?_, hlacc, hwW, ?_⟩, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
      rw [h15, h14]; exact hsacc.of_grow hls.step.1
    · show V.acc s.regs.r14.toBitVec ls.vi
      rw [h14]; exact hls.vacc
    · show StackArea x.lo (callEntry s 0).regs.rsp.toBitVec
      rw [ConLecheX86.Prove.F5c.ILPGo.Let.ce_rsp, hr]; exact harea'
    · show LxAcc s.regs.r14.toBitVec x.lxb
      rw [h14]; exact hlxacc
  ·
    rw [hrsp8]
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)

/-! ## The children -/

omit [XHost] in
/-- A child at its cutoff (`F_LPARAM` clear): the model returns it unchanged, the model state too. -/
theorem child_cut {V : Tables2} {x : GXArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls) {c : Nat}
    (hc32 : c < 2 ^ 32) (hd : (ls.st.decodeE c).isSome) (hlp : ls.st.hasLP c = false) :
    Child x S c (LS.msX x ls) c ls :=
  ⟨gx_enter_cut (s := LS.msX x ls) hlp, hc32, hls, hd⟩

end ConLecheX86.Hand.Prove.F5c.ILPX.Let
