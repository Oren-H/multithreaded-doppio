import ConLecheX86.F2.Prove.F1.PsLines2MaskSel
import ConLecheX86.F2.Prove.F1.PsLines2Ahead
import ConLecheX86.F2.Prove.F1.PsLines2Keep
import ConLecheX86.F2.Prove.F1.PsLines2Next
import ConLecheX86.F2.Prove.F1.PsLines2Open
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)
open ConLeche.Frontend (ExprRec lineRecord)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- A line keeps the parse state's invariant. -/
theorem line_inv {room : Room} {p p' : PState} {l : List UInt8} (hp : ConLecheX86.Link.Parse.Grow.Inv p)
    (h : lineStep room p l = .ok p') : ConLecheX86.Link.Parse.Grow.Inv p' := by
  unfold lineStep at h
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact (ConLecheX86.Link.Parse.Grow.applyLineM_growsF2 hp h).1

/-- The image with the made node `v` in the map of expressions and its mask `k` beside it. -/
abbrev exPush (q : PImg V (withTab W)) (v k : BitVec 32) : PImg V (withTab W) :=
  { q with ids := { q.ids with ex := ⟨q.ids.ex.base, q.ids.ex.cells.set q.ids.ne v⟩, exm := q.ids.exm.set q.ids.ne k, ne := q.ids.ne + 1 } }

omit [XHost] in
/-- Byte `k` of a word as the code takes it. -/
theorem byte_shift (r : BitVec 64) (k : Nat) :
    (BitVec.setWidth 8 (r >>> (8 * k))).toNat = byteAt r k := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, byteAt]

omit [XHost] in
theorem byte_eq57 {r : BitVec 64} {k n : Nat} (hn : n = 8 * k) (h : BitVec.setWidth 8 (r >>> n) = 57#8) : byteAt r k = 57 := by
  subst hn
  rw [← byte_shift, h]; rfl

omit [XHost] in
theorem byte_ne57 {r : BitVec 64} {k n : Nat} (hn : n = 8 * k) (h : (BitVec.setWidth 8 (r >>> n) == 57#8) = false) :
    byteAt r k ≠ 57 := by
  subst hn
  intro h0
  rw [← byte_shift] at h0
  rw [BitVec.eq_of_toNat_eq (y := 57#8) h0] at h
  simp at h

/-- **The state behind a line that made an expression**, for every pair of images that is right for the next id. -/
theorem MadeOK.core {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData} {e : ExprRec} {h : Handle}
    {p' : PState} {q' : PImg V (withTab W)} (hC : LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → LG p' T t v n k) room dc x t j p q g s)
    (hM : MadeOK room x t.regs.r14.toBitVec j p q e h p' q') (hnc : q.ids.ne < q.ids.cap) {v k : BitVec 32} (hv : v.toNat = h)
    (hc : MCov q.ids p'.st k h) (f i : BitVec 64) (o : BitVec 32) (c : BitVec 64) (a : BitVec 32)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hk : Kept s s') (hbp : s'.regs.rbp.toBitVec = i) :
    LoopCore LG room dc x t (j + 1) p' (exPush q' v k) { g with fn := f, ie := i, off := o, cnt := c, macc := a } s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13, h14', h15', h16, h17, h18, h19, h20⟩ := hC
  have hj := hM.lt
  have hsz := h10.1.ex.size
  have hlen := h10.1.ex.len
  have hcap : p.exprs.size < q.ids.cap := by omega
  have hstep : lineStep room p x.ls[j] = .ok p' := (hM.step hj).trans (hM.entry hcap)
  have hinv := line_inv (POK.inv h10) hstep
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  have hids := hM.ids
  have hX := lineStep_store (POK.inv h10) hstep
  have hkp : ConLecheX86.Prove.Twin.IdKeep q.ids (exPush q' v k).ids := by
    show ConLecheX86.Prove.Twin.IdKeep q.ids { q'.ids with ex := _, exm := _, ne := _ }
    rw [hids]; exact ⟨rfl, rfl, rfl, rfl, .refl _, rfl⟩
  have hI : ImgOK p' q'.img (exPush q' v k).ids := by
    show ImgOK p' q'.img { q'.ids with ex := _, exm := _, ne := _ }
    rw [hids]
    refine ⟨hM.img, ?_, ?_, ?_, h10.1.room.setE _ _ _ _, hinv.names, hinv.levels, hinv.exprs, masks_made h10.1 hX (by rw [hv]; exact hc)⟩
    · rw [hM.names]; exact h10.1.nm
    · rw [hM.levels]; exact h10.1.lv
    · rw [hM.exprs]; exact ConLecheX86.Prove.F1.Apply.MapOK.push h10.1.ex hnc hv
  have hE : ∀ m, exAt (exPush q' v k).ids m = (q.ids.ex.cells.set q.ids.ne v).getD m 0#32 := fun m => by
    show (q'.ids.ex.cells.set q'.ids.ne v).getD m 0#32 = _
    rw [hids]
  have hN : (exPush q' v k).ids.nm = q.ids.nm := by show q'.ids.nm = _; rw [hids]
  refine ⟨by rw [hrsp]; exact h1, by rw [hrsp]; exact h2, h14.trans h3, h15.trans h4, hdf.trans h5, Kept.trans' h6 hk, hbp, hj,
    ConLecheX86.F2.Prove.F1.PsLines.linesM_take_succ hj h9 hstep,
    ⟨hI, hM.vok, ?_⟩, ⟨StoreAcc2.of_grow h11.1 hM.grow, ?_, ?_, ?_⟩, h12.trans hM.grow, ?_, ?_, h15', h16, h17, h18, h19, ?_⟩
  · show (withTab W).ok p' q'.wi
    rw [hM.wi]; exact (withTab W).keepE h10.2.2 (hM.entry hcap)
  · exact hM.vacc
  · show IdAcc { q'.ids with ex := _, exm := _, ne := _ }
    rw [hids]; exact h11.2.2.1
  · show (withTab W).acc _ q'.wi
    rw [hM.wi]; exact h11.2.2.2
  · show W.keep x.q.wi q'.wi
    rw [hM.wi]; exact h13
  · exact ConLecheX86.Prove.Twin.IdKeepW.trans' h14' hkp.wide
  · refine ⟨?_, fun h0 => ?_, ?_, ?_, ?_, h20.lim, h20.bare⟩
    · rw [hM.names]; exact h20.name
    · rw [hM.names]
      refine ⟨(h20.pnam h0).1, (h20.pnam h0).2.trans ?_⟩
      show q.ids.nm.cells.getD _ 0#32 = (exPush q' v k).ids.nm.cells.getD _ 0#32
      rw [hN]
    · refine h20.num.mono fun t' v' n' k' hg => hg.grow hX (POK.inv h10).wf hkp.wide h10.1.ex h10.1.exDec (by omega) ?_
      intro m hm
      rw [hE, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    · have e' : nmAt (exPush q' v k).ids = nmAt q.ids := by funext m; show (exPush q' v k).ids.nm.cells.getD m 0#32 = _; rw [hN]
      rw [hM.names, e']; exact h20.nam
    · show MTab (LG p' q'.ids.tab) 10 g.kl g.vl g.ml
      rw [hids]; exact h20.lst.mono fun _ _ _ _ hg => hg hcap

omit [XHost] in
/-- The kept texts, whatever is known. -/
theorem MidSt.texts {N : Nat} {r13 : BitVec 64} {o : BitVec 32} {ie fn : BitVec 64} (h : MidSt N r13 o ie fn) :
    ∃ d1 d2, ie = ieW d1 ∧ fn = fnW d1 d2 := by
  cases h with
  | none h13 ho hi hf => exact ⟨_, _, hi, hf⟩
  | live n d1 d2 h3 h9 ho hi hf hd h1 => exact ⟨_, _, hi, hf⟩

omit [XHost] in
/-- The byte 255 written behind `},"ie":`. -/
theorem putW_ie (d1 : BitVec 8) : putW (ieW d1) 7 .W8 255#8 = ieW 255#8 := by
  apply BitVec.eq_of_toNat_eq
  have h := d1.isLt
  rw [toNat_putW _ _ _ _ (by decide), ieW, ieW, ConLecheX86.Prove.F1.Swar.wob_toNat _ rfl,
    ConLecheX86.Prove.F1.Swar.wob_toNat _ rfl]
  simp only [List.map_cons, List.map_nil, ConLecheX86.Prove.F1.Swar.hor, Width.bytes, Width.bits, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The two bytes 255 written behind `,"fn":`. -/
theorem putW_fn (d1 d2 : BitVec 8) : putW (fnW d1 d2) 6 .W16 65535#16 = fnW 255#8 255#8 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := d1.isLt
  have h2 := d2.isLt
  rw [toNat_putW _ _ _ _ (by decide), fnW, fnW, ConLecheX86.Prove.F1.Swar.wob_toNat _ rfl,
    ConLecheX86.Prove.F1.Swar.wob_toNat _ rfl]
  simp only [List.map_cons, List.map_nil, ConLecheX86.Prove.F1.Swar.hor, Width.bytes, Width.bits, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem nextImg_one {r : BitVec 64} (h : r.ult 4107282860161892352#64 = true) :
    nextImg r = some (r + 72057594037927936#64) := by
  unfold nextImg; rw [ite_eq_left (by simpa [BitVec.ult] using h)]

omit [XHost] in
theorem nextImg_nine {r : BitVec 64} (h : r.ult 4107282860161892352#64 = false) :
    nextImg r = if byteAt r 6 ≠ 57 then some (r + cSum1) else if byteAt r 5 ≠ 57 then some (r + cSum2)
      else if byteAt r 4 ≠ 57 then some (r + cSum3) else none := by
  unfold nextImg; rw [ite_eq_right (by simpa [BitVec.ult] using h)]

set_option maxHeartbeats 4000000 in
/-- **`ps_lines__made`**, with the step of the images. -/
theorem r_made {k : Nat} (hk : XInfixAt code k) (LG : LGT) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
    (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.made j p q g e h p' q') := by
  xenter hk
  obtain ⟨hC, hM, hcv, hbx, hrax, hmid, hcn0⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  have hj := hM.lt
  have hsz := hok.1.ex.size
  have hlen := hok.1.ex.len
  have hle := hok.1.ex.le
  have hcap := hok.1.cap
  have hids := hM.ids
  have hcn : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q'.ids.ne + 1) (min q'.ids.cap q'.ids.xl) (g.cnt - 3#64) := by
    rw [hids]; exact hcn0
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := acc_ex hacc
  have hXA := acc_xm hacc
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hxl := xlen2 hok.1
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  obtain ⟨d1, d2, hie, hfn⟩ := hmid.texts
  have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = h := by
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hM.img hM.dec).2.2
    rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt h32]
  simp only [LoopMem, PCells, IdCells, rdCells_mk, toW]
  rw [← h14, ← h15, hids]
  xstep 5
  · xend
    exact ps_end2 h14 h15 hkept ⟨ConLecheX86.Prove.Exit.GiveUp.decline, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ (by
      have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm; xdrop_s h0)
  rename_i hnc0
  have hnc : q.ids.ne < q.ids.cap := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hnc0; omega
  have hix := at4 q.ids.ex.base (i := q.ids.ne) (by omega)
  have k1 : WrOK (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64) 4 := hEx.within (by rw [hix]; omega)
  have hne64 : (BitVec.ofNat 64 q.ids.ne).toNat = q.ids.ne := by rw [BitVec.toNat_ofNat]; omega
  have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by rw [BitVec.ofNat_add]
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  have h11 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) =
      (exAt (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec) g.macc).ids (p'.exprs.size - 1)).setWidth 64 := by
    show _ = BitVec.setWidth 64 ((q'.ids.ex.cells.set q'.ids.ne _).getD _ 0#32)
    rw [hids, hsz', Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  refine wpS_get (xl_rd (S := s.regs.r14.toBitVec) (by xent)) fun rx => ?_
  xstep 2
  clear rx
  refine wpS_jae_r8 rfl (Satisfies (LoopMem dc x R ra t (q'.ahead q.ids.ne g.macc) { g with cnt := g.cnt - 3#64 } s.regs.rsp.toBitVec)) (fun hge m hm => ?_) (fun h hlt => ?_) fun v => ?_
  · have hge' : q.ids.xl ≤ q.ids.ne := ult_ge hne64 hxl.2 hge
    simp only [LoopMem, PCells, IdCells, rdCells_mk, RdTs, toW, PImg.ahead]
    rw [← h14, ← h15, hids, List.set_eq_of_length_le (by omega)]
    simp only [RdTs] at hm
    xsep hm
  · have hlt' : q.ids.ne < q.ids.xl := ult_lt hne64 hxl.2 hlt
    refine wpS_get (mk_acc_rd (S := s.regs.r14.toBitVec) (by xent)) fun r1 => ?_
    xstep 1
    clear r1
    have k2 := xm_ok (idx := BitVec.ofNat 64 q.ids.ne) hXA hxl.2 (by omega)
    refine wpS_put (xm_wr (S := s.regs.r14.toBitVec) (e := q.ids.ex.base) (idx := BitVec.ofNat 64 q.ids.ne) (k := g.macc) (by xent) hxl (by omega)) fun w1 => ?_
    xrun hk stops ["ps_lines__xmask2"]
    clear w1 k2
    refine exitS_mono (h _) fun m hm => ?_
    simp only [LoopMem, PCells, IdCells, rdCells_mk, RdTs, toW, PImg.ahead]
    rw [← h14, ← h15, hids]
    rw [hne64] at hm
    simp only [RdTs] at hm
    xsep hm
  clear hTA
  simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, toW, PImg.ahead]
  rw [← h14, ← h15, hids]
  xrun hk stops ["ps_lines__next"]
  xcut (.step (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec) g.macc)
    { g with fn := g.fn, ie := g.ie, off := g.off, cnt := g.cnt - 3#64, macc := 0#32 })
  · refine ⟨⟨MadeOK.core hC0 hM hnc hv hcv g.fn g.ie g.off (g.cnt - 3#64) 0#32 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hbp, hbx,
      ⟨by omega, h11⟩, ?_⟩, hcn⟩
    rw [hsz', Nat.add_sub_cancel]; exact hmid
  · simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, RdTs, toW]
    rw [← h14, ← h15, hids]
    rw [i4, i1] at hm
    simp only [RdTs] at hm
    xsep hm
  · show 10 * (x.ls.length - (j + 1)) + 1011 < _
    omega

end ConLecheX86.F2.Prove.F1.PsLines2
