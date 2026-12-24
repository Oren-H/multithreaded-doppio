import ConLecheX86.Hand.Prove.F5c.ILPXApp2
import ConLecheX86.Hand.Prove.F5c.ILPXPut2
import ConLecheX86.Hand.Prove.F5c.GxOut2
import ConLecheX86.Hand.Prove.F5c.ILPXLoop2
import ConLecheX86.F2.Prove.Walk.GoMAppLem
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.Hand.Prove.F5c.ILPXSort2
import ConLecheX86.F2.Prove.F5c.ILPTopIdl
import ConLecheX86.Prove.F5c.ILPGoConst
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.Hand.Lx.ModelG
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.App3

open ConLecheX86.Hand.Lx
open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ILPX.App
open ConLecheX86.Hand.Prove.F5c.ILPX.Put2
open ConLecheX86.Hand.Prove.F5c.ILPX.Out (lxTCells_eq lpMem_eq ofNat_hOf)
open ConLecheX86.F2.Prove.F5c.ILPTop (setW64 rdNameU rdTagU)
open ConLecheX86.Prove.F5c.ILPGo.Const (wpS_rd_intro drop_of ofNat_toNat_of_lt)

/-- `Mem3` with the ghost state's cells written out (the store's cells as one). -/
theorem mem3_eq' {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    Mem3 x R ra t ls = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R) := rfl

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The question at a child** from the application's arm (24 bytes below the entry): `go_call`, over the three words. -/
theorem go_call3 {V : Tables2} {dm N n : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {c : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp}
    (H : Hyps V dm N)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "inst_lparams_ask").toBitVec)
    (hF : Frame V N x t 24 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hc32 : c < 2 ^ 32) (hd : (ls.st.decodeE c).isSome)
    (hlp : ls.st.hasLP c = true) (hP : P ⊢ Mem3 x R ra t ls)
    (hret : ∀ (s' : MachineData) (ls' : LS V),
        Child x t.regs.r14.toBitVec c (LS.msX x ls) (afterCall s s').regs.rax.toBitVec.toNat ls' →
        Ext ls.st ls'.st →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem3 x R ra t ls'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, ⟨htdf, ⟨⟨hpx, hpairs, hsh, hmemo, hlxb, hrbx, hrbp, hr12, hdi32, hdec, hlp0,
    hfit⟩, hN⟩, ⟨⟨hsacc, hvacc, hlacc, hwacc, harea⟩, hlxacc⟩, hal⟩, hlim⟩ := hF
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 331776 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    rw [BitVec.toNat_sub, hs24]; simp only [BitVec.toNat_ofNat]; lia
  have hN' : (s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat + 1 < N := by lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) :=
    stackCells_split (by lia)
  have hlv : LvOK x.L.ksL x.L.vsL ls.st = true :=
    ConLecheX86.Prove.F5c.lvOK_ext hls.ext (ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hpx.2.2.1)
  refine wpS_callR' htgt (H.go _ hN') (x := LXArgs.at x ls)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ R) (D := 8) (by lia) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((LxTCells s.regs.r14.toBitVec x.lxb ls.lxws ∗ LPMem (LXArgs.at x ls).toLPArgs s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) ls.img ls.vi x.gen x.ws) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ R))
    rw [mem3_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    lia
  ·
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12⟩ := hpairs
    refine ⟨⟨⟨hls.img, hls.vok, ConLecheX86.F2.Prove.F5c.ILPGo.LPLists.OK.step hpx.2.2.1 hls.step.1 hls.ext,
      hpx.2.2.2.1, hpx.2.2.2.2.1, hpx.2.2.2.2.2⟩,
      ⟨hp1, hp2, hp3, viewLs_ext hls.ext hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12⟩, hls.shape, hls.dec, hlxb,
      ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hslack, by show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia⟩⟩, ?_⟩
    · show s.regs.rbx.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.ks
      rw [hbx, h15]; exact hrbx
    · show s.regs.rbp.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.vs
      rw [hbp, h15]; exact hrbp
    · show s.regs.r12.toBitVec = keyW x.us x.n
      rw [h12]; exact hr12
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact hc32
    · show ∃ E, ls.st.decodeE s.regs.rdi.toBitVec.toNat = some E
      rw [hdi]; exact Option.isSome_iff_exists.1 hd
    · show ls.st.hasLP s.regs.rdi.toBitVec.toNat = true
      rw [hdi]; exact hlp
    · show (s.regs.rsp.toBitVec - 8#64).toNat < x.lo.toNat + ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat + 1)
      lia
  ·
    intro s' _
    refine wpS_open fun st' => wpS_open fun img' => wpS_open fun vi' => wpS_open fun ws' => wpS_pure ?_
    rintro ⟨hrun, hok', hvok', hvacc', hstep', hshp', hdecp'⟩
    have hrun' : goM x c (LS.msX x ls) =
        some ((afterCall s s').regs.rax.toBitVec.toNat, LS.msX x ⟨st', img', vi', ws'⟩) := by
      rw [← hdi]; exact hrun
    obtain ⟨-, hext, hdec', -⟩ := gxGo_grows _ _ _ _ hls.img.wf2 hlv hd hls.dec hrun'
    have hext' : Ext ls.st st' := hext
    have hdec'' : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome := hdec'
    have hvacc'' : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hvacc'
    have hOK := LS.OK.ofGo (ws' := ws') hls hext' hok' hvok' hvacc'' hstep' hshp' hdecp'
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec'').2.2
    have hch : Child x t.regs.r14.toBitVec c (LS.msX x ls) (afterCall s s').regs.rax.toBitVec.toNat
        ⟨st', img', vi', ws'⟩ := by
      refine ⟨?_, h32, hOK, hdec''⟩
      show gxEnter (slOf x.key) x.key x.L.ksL x.L.vsL c (LS.msX x ls) = _
      rw [gx_enter_go (s := LS.msX x ls) hlp]; exact hrun'
    refine wpS_ent ?_ (hret s' ⟨st', img', vi', ws'⟩ hch hext')
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((LxTCells s.regs.r14.toBitVec x.lxb ws' ∗
      LPMem (LXArgs.at x ls).toLPArgs s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) img' vi' x.gen x.ws) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ R)) ⊢ _
    rw [mem3_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨hg, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hkept')
      (any_absorb (any_absorb hm'))))
  ·
    refine ⟨⟨?_, ?_, hlacc, hwacc, harea'⟩, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
      rw [h15, h14]; exact hsacc.of_grow hls.step.1
    · show V.acc s.regs.r14.toBitVec ls.vi
      rw [h14]; exact hls.vacc
    · show LxAcc s.regs.r14.toBitVec x.lxb
      rw [h14]; exact hlxacc
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)

/-! ## The memory from the arm's own stack pointer -/

omit [XHost] in
theorem fr3 {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 24) : t = r + 24#64 ∧ t - 8#64 = r + 16#64 ∧ t - 16#64 = r + 8#64 ∧ t - 24#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem mem3_fr {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V} {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 24) :
    Mem3 x R ra t ls = ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ keyOf t) ∗ ((r + 8#64) ↦₆₄ lxOff x (keyOf t)) ∗ (r ↦₆₄ t.regs.r13.toBitVec) ∗ StackCells x.lo r ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R) := by
  obtain ⟨e0, e1, e2, e3⟩ := fr3 hr
  rw [mem3_eq', Pushed3, e1, e2, e3, e0, sepConj_assoc, sepConj_assoc]

omit [XHost] in
/-- The three words given back to the stack area. -/
theorem stack3 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ (r + 24#64).toNat) (hr : r.toNat + 24 < 2 ^ 64) {a b c : BitVec 64} :
    ((r + 16#64) ↦₆₄ a) ∗ ((r + 8#64) ↦₆₄ b) ∗ (r ↦₆₄ c) ∗ StackCells lo r ⊢ StackCells lo (r + 24#64) := by
  rw [ConLecheX86.Prove.F5c.ILPGo.stackCells_below (n := 24) h]
  rw [show r + 24#64 - BitVec.ofNat 64 24 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (24 : Nat) = 8 + 16 from rfl, memRegion_split r 8 16 (by decide), show (16 : Nat) = 8 + 8 from rfl,
    memRegion_split (r + BitVec.ofNat 64 8) 8 8 (by decide), show r + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-! ## The end of a visit: LX's entry written -/

set_option maxHeartbeats 4000000 in
/-- **The three stores and the return**, behind the three pops: the walk's answer. -/
theorem put_tail {V : Tables2} {N n k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) {x : GXArgs V} {R : SepProp} {ra : Int64} {t u : MachineData} {ls : LS V} {r : Nat} {Q : MachineData → Prop} {P : SepProp}
    (hsp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hbx : u.regs.rbx = t.regs.rbx) (hbp : u.regs.rbp = t.regs.rbp) (h12 : u.regs.r12 = t.regs.r12)
    (h13 : u.regs.r13 = t.regs.r13) (h14 : u.regs.r14 = t.regs.r14) (h15 : u.regs.r15 = t.regs.r15) (hdf : u.df = false) (hF : Facts V N x t)
    (hdx : u.regs.rdx.toBitVec = keyOf t) (hcx : u.regs.rcx.toBitVec = lxOff x (keyOf t))
    (hrun : goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (r, putX x (LS.msX x ls) (hOf t) r)) (hrax : u.regs.rax.toBitVec.toNat = r) (hr32 : r < 2 ^ 32)
    (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ StackCells x.lo t.regs.rsp.toBitVec ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)) :
    wpS (⸨prog|
      movq %rdx, 301989888(%r14,%rcx)
      movl %ebx, 301989896(%r14,%rcx)
      movl %eax, 301989900(%r14,%rcx)
      retq⸩) Q (fun a s' => Runs a s' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n)) u (SepProp.Satisfies P) := by
  obtain ⟨hdf0, ⟨⟨hpreX, hpairs, hsh, hdec0, hlxb, hrbx, hrbp, hr12, hrdi, hdec, hlp, hfit⟩, hN⟩,
    ⟨⟨hsacc, hvacc0, hlacc, hwA, hsa⟩, hlxacc⟩, hal⟩ := id hF
  obtain ⟨hxb, hks, hvs, hvus, hpok, hpa1, hrec, hrecN, hus0, hus, hn1, hn⟩ := hpairs
  have hrs : RdOK u.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard hsa (slack := 0) (by have := hsa.1; lia)).1
    rw [hsp]; rwa [BitVec.sub_zero] at this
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
    rw [hlen]; show _ < 2097152; lia
  have hO : lxOff x (keyOf t) = BitVec.ofNat 64 (16 * slOf x.key (hOf t)) := by
    show BitVec.ofNat 64 (16 * slotX (keyOf t)) = _
    rw [hjeq]
  have hlx : x.lxb = u.regs.r14.toBitVec + oLxTab := by rw [h14]; exact hlxacc.2.2
  have ea0 : u.regs.r14.toBitVec + lxOff x (keyOf t) + 301989888#64 = x.lxb + BitVec.ofNat 64 (16 * slOf x.key (hOf t)) := by
    rw [hO]; exact ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad0 hlx _
  have ea8 : u.regs.r14.toBitVec + lxOff x (keyOf t) + 301989896#64 = x.lxb + BitVec.ofNat 64 (16 * slOf x.key (hOf t)) + 8#64 := by
    rw [hO]; exact ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad8 hlx _
  have ea12 : u.regs.r14.toBitVec + lxOff x (keyOf t) + 301989900#64 = x.lxb + BitVec.ofNat 64 (16 * slOf x.key (hOf t)) + 12#64 := by
    rw [hO]; exact ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad12 hlx _
  have hpa : 4 * x.pa < 2 ^ 32 := pa_lt_of_rec hpok hrec
  have hks0 : (x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 ≠ 0#32 := ks_ne_of_rec hpa1 hrec
  have hNc : u32Of x.L.xws (x.pa - 1) = x.n := by rw [← recN_cell]; exact hrecN
  have hnv : x.n ≤ x.L.vsL.length := by have := hpreX.2.2.1.1; lia
  have hKS : u.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * x.pa) := by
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
  have hwA : WrOK (x.lxb + BitVec.ofNat 64 (16 * slOf x.key (hOf t))) 16 :=
    hlxacc.1.sub (16 * slOf x.key (hOf t)) 16 (by show _ ≤ 8 * 4194304; lia)
  have hw0 : WrOK (u.regs.r14.toBitVec + lxOff x (keyOf t) + 301989888#64) 8 := by rw [ea0]; exact hwA.within (by simp)
  have hw8 : WrOK (u.regs.r14.toBitVec + lxOff x (keyOf t) + 301989896#64) 4 := by rw [ea8]; exact hwA.sub 8 4 (by decide)
  have hw12 : WrOK (u.regs.r14.toBitVec + lxOff x (keyOf t) + 301989900#64) 4 := by rw [ea12]; exact hwA.sub 12 4 (by decide)
  refine wpS_ent hP ?_
  rw [lxTCells_eq, lxslot2_cells x.lxb _ ls.lxws (slOf x.key (hOf t)) rfl hj, ← ea8, ← ea12, ← ea0]
  have hO' : u.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * slOf x.key (hOf t)) := by rw [hcx, hO]
  rw [hO] at ea0 ea8 ea12 hw0 hw8 hw12 ⊢
  rw [← hO'] at ea0 ea8 ea12 hw0 hw8 hw12 ⊢
  rw [← hsp]
  as_aux_lemma =>
    xrunH hk
    xend
    have hres : BitVec.setWidth 32 u.regs.rax.toBitVec = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    rw [hres, hKS, ea0, ea8, ea12, hdx, hkey] at hm
    refine go_ret ls.st ls.img ls.vi (lxPutW2 ls.lxws (slOf x.key (hOf t))
        (keyW x.us x.n ^^^ BitVec.ofNat 64 (hOf t)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
        (BitVec.ofNat 32 r))
      (by show u.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ Kept.intro
      ⟨by rw [hrax]; exact hfinal, hls.img, hls.vok, hls.vacc, hls.step, hshape', hdec'⟩ ?_
    rw [lxTCells_eq, lpMem_eq, ← lxslot2_join x.lxb _ ls.lxws (slOf x.key (hOf t)) rfl hj, ← hsp, ← hO']
    xsep hm

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- **`aout`**: the three words popped, LX's entry written, the return. -/
theorem r_aout {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (_H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.aout r ls) := by
  xenter hk
  obtain ⟨hF, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, -, hfa, hlim⟩ := hF
  have hsa := hfa.2.2.1.1.2.2.2.2
  have hfit := hfa.2.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hcs : cStackSlack = 331776 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hrs, -⟩ := StackArea.guard hsa (slack := 24) h24
  rw [← hsp] at hrs
  have et := (fr3 hsp).1
  have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hstk : ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf t) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ lxOff x (keyOf t)) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
      StackCells x.lo s.regs.rsp.toBitVec ⊢ StackCells x.lo (s.regs.rsp.toBitVec + 24#64) := stack3 (by rw [← et]; exact h24) (by lia)
  obtain ⟨Kv, hKv⟩ : ∃ Kv, keyOf t = Kv := ⟨_, rfl⟩
  obtain ⟨Yv, hYv⟩ : ∃ Yv, lxOff x (keyOf t) = Yv := ⟨_, rfl⟩
  rw [mem3_fr hsp]
  rw [hYv, hKv] at hstk ⊢
  xstep 4
  refine put_tail hk (ls := ls) (r := r) et.symm hbx hbp h12 rfl h14 h15 hdf hfa hKv.symm hYv.symm hrun hrax hr32 hls ?_
  rw [et]
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left hstk))
  xent

set_option maxHeartbeats 4000000 in
/-- **`app_f`**: the first child's answer goes to `r13`, the second child is asked. -/
theorem r_appF {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appF f a ls) := by
  xenter hk
  obtain ⟨hF, h13, hmiss, hv, hfh, hah, ⟨hen, hr32, hls, hdr⟩⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, ⟨⟨hpx, -⟩, -⟩, ⟨⟨hsacc, -⟩, -⟩, -⟩, -⟩ := hF
  have hB : RdOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by
    rw [h15]; exact (hsacc.of_grow hls.step.1).arena
  have hrb := hB
  have hv' := hls.ext.viewE? hv
  obtain ⟨-, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hls.img hv'
  have hspan' : hOf t + 3 ≤ ls.img.us.length := hspan
  have hfld' : ls.img.us.getD (hOf t + 1) 0#32 = BitVec.ofNat 32 f ∧
      ls.img.us.getD (hOf t + 2) 0#32 = BitVec.ofNat 32 a := hfld
  have hr13 : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have ha32 : a < 2 ^ 32 := Nat.lt_trans hah hh32
  obtain ⟨-, ka⟩ := kids_app hpx.1.wf hv
  have ka' := isSome_ext hls.ext ka
  have hal := (ConLecheX86.Prove.Store.kid_facts2 hls.img ka').2.1
  have hg1 : GrowsTo x.st s.regs.rax.toBitVec.toNat ls.st := ⟨hls.img.wf, hls.ext, hdr⟩
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = s.regs.rax.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hBl := s.regs.r15.toBitVec.isLt
  have hh' : hOf t < 2 ^ 32 := hh32
  rw [mem3_fr hsp, storeCells_eq, ← h15, ← h14]
  have heaN : (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat = 4 * hOf t + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr13]; lia
  have hokN : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
  refine wpS_rd_intro (a := s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 a)
    (rdNameU (F := ?_) (by xent) hr13 (by lia) (by lia) hfld'.2) (fun hrdN => ?_)
  xstep 4
  clear hrdN hokN heaN
  rw [setW64 ha32]
  have hw9 : (BitVec.ofNat 64 a).toNat = a := ofNat_toNat_of_lt ha32
  have heaT : (s.regs.r15.toBitVec + BitVec.ofNat 64 a * 4#64 - s.regs.r15.toBitVec).toNat = 4 * a := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, hw9, BitVec.toNat_ofNat]; lia
  have hokT : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 a * 4#64) 4 := hrb.within (by rw [heaT]; lia)
  refine wpS_rd_intro (a := s.regs.r15.toBitVec + BitVec.ofNat 64 a * 4#64) (w := .W32) (v := ls.img.us.getD a 0#32)
    (ConLecheX86.Hand.Prove.F5c.ILPX.Loop.rdHdr (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
  xstep 2
  all_goals clear hrdT hokT heaT
  ·
    rename_i hz
    have hcut : ls.st.hasLP a = false := (lp_iff hls.img ka').1 hz
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.appA f a s.regs.rax.toBitVec.toNat (LS.msX x ls) ls) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre =>
      refine ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, hmiss, hv, hfh, hah, hzx, hen, hr32, hg1, ⟨?_, ?_, hls, ?_⟩, Ext.refl _⟩
      · show enterM x a (LS.msX x ls) = some ((BitVec.ofNat 64 a).toNat, LS.msX x ls)
        rw [hw9]; exact gx_enter_cut (s := LS.msX x ls) hcut
      · show (BitVec.ofNat 64 a).toNat < 2 ^ 32
        rw [hw9]; exact ha32
      · show (ls.st.decodeE (BitVec.ofNat 64 a).toNat).isSome
        rw [hw9]; exact ka'
    case mem => show SepProp.Satisfies (Mem3 x R ra t ls) m; rw [mem3_fr hsp, storeCells_eq, ← h15, ← h14]; exact hm
    case meas => show 24 < 25; decide
  ·
    rename_i hz
    have hne : ¬ (ls.img.us.getD a 0#32 &&& 512#32 = 0#32) := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have hlpa : ls.st.hasLP a = true := by
      cases hb : ls.st.hasLP a
      · exact absurd ((lp_iff hls.img ka').2 hb) hne
      · rfl
    refine go_call3 (ls := ls) H X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hls hw9 ha32 ka' hlpa
      (by rw [mem3_fr hsp, storeCells_eq, ← h15, ← h14]; exact Entails.refl _) ?_
    intro s' ls' hch hext
    xrun hk
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.appA f a s.regs.rax.toBitVec.toNat (LS.msX x ls) ls') rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hmiss, hv, hfh, hah, hzx, hen, hr32, hg1, hch, hext⟩
    case mem => exact hm
    case meas => show 24 < 25; decide

end ConLecheX86.Hand.Prove.F5c.ILPX.App3
