import ConLecheX86.Plain.F2.Prove.F1.PsLines2Keep
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Next
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Open
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)
open ConLeche.Frontend (ExprRec lineRecord)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- A line keeps the parse state's invariant. -/
theorem line_inv {room : Room} {p p' : PState} {l : List UInt8} (hp : ConLecheX86.Link.Parse.Grow.Inv p)
    (h : lineStep room p l = .ok p') : ConLecheX86.Link.Parse.Grow.Inv p' := by
  unfold lineStep at h
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact (ConLecheX86.Link.Parse.Grow.applyLineM_growsF2 hp h).1

/-- The store of a line's end is the old one with nodes behind it. -/
theorem line_store {room : Room} {p p' : PState} {l : List UInt8} (hp : ConLecheX86.Link.Parse.Grow.Inv p) (h : lineStep room p l = .ok p') :
    ConLecheX86.Model.Store.Ext p.st p'.st := by
  unfold lineStep at h
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact (ConLecheX86.Link.Parse.Grow.applyLineM_growsF2 hp h).2.ext

theorem linesM_exprs {room : Room} : ∀ {ls : List (List UInt8)} {p p' : PState}, linesM room p ls = .ok p' → p.exprs.size ≤ p'.exprs.size
  | [], p, p', h => by rw [ConLecheX86.F2.Prove.F1.Lines.linesM_nil] at h; cases h; exact Nat.le_refl _
  | l :: ls, p, p', h => by
    rw [ConLecheX86.F2.Prove.F1.Lines.linesM_cons] at h
    cases h1 : lineStep room p l with
    | error e => rw [h1] at h; cases h
    | ok p1 => rw [h1] at h; exact Nat.le_trans (lineStep_ext h1).2.size.1 (linesM_exprs h)

/-- The image with the made node in the map of expressions. -/
abbrev exPush (q : PImg V (withTab W)) (v : BitVec 32) : PImg V (withTab W) :=
  { q with ids := { q.ids with ex := ⟨q.ids.ex.base, q.ids.ex.cells.set q.ids.ne v⟩, ne := q.ids.ne + 1 } }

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
theorem MadeOK.core {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData} {e : ExprRec} {h : Handle}
    {p' : PState} {q' : PImg V (withTab W)} (hC : LoopCore (fun _ t v n => p.exprs.size < q.ids.cap → LG p' t v n) room dc x t j p q g s)
    (hM : MadeOK room x t.regs.r14.toBitVec j p q e h p' q') (hnc : q.ids.ne < q.ids.cap) {v : BitVec 32} (hv : v.toNat = h)
    (f i : BitVec 64) (o : BitVec 32) (c : BitVec 64)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hk : Kept s s') (hbp : s'.regs.rbp.toBitVec = i) :
    LoopCore LG room dc x t (j + 1) p' (exPush q' v) { g with fn := f, ie := i, off := o, cnt := c } s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13, h14', h15', h16, h17, h18, h19, h20⟩ := hC
  have hj := hM.lt
  have hsz := h10.1.ex.size
  have hlen := h10.1.ex.len
  have hcap : p.exprs.size < q.ids.cap := by lia
  have hstep : lineStep room p x.ls[j] = .ok p' := (hM.step hj).trans (hM.entry hcap)
  have hinv := line_inv (POK.inv h10) hstep
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  have hids := hM.ids
  have hxn : q.ids.xl ≤ q.ids.ne := by have h1 := linesM_exprs h9; have h2 := h14'.x0; have h3 := h14'.room.xl_le; rw [hsz]; lia
  have hI : ImgOK p' q'.img { q'.ids with ex := ⟨q'.ids.ex.base, q'.ids.ex.cells.set q'.ids.ne v⟩, ne := q'.ids.ne + 1 } := by
    rw [hids]
    refine ⟨hM.img, ?_, ?_, ?_, h10.1.room.setE _ _ _ _, hinv.names, hinv.levels, hinv.exprs, masks0 h10.1 hxn (line_store (POK.inv h10) hstep) v⟩
    · rw [hM.names]; exact h10.1.nm
    · rw [hM.levels]; exact h10.1.lv
    · rw [hM.exprs]; exact ConLecheX86.Prove.F1.Apply.MapOK.push h10.1.ex hnc hv
  have hE : ∀ m, exAt (exPush q' v).ids m = (q.ids.ex.cells.set q.ids.ne v).getD m 0#32 := fun m => by
    show (q'.ids.ex.cells.set q'.ids.ne v).getD m 0#32 = _
    rw [hids]
  have hN : (exPush q' v).ids.nm = q.ids.nm := by show q'.ids.nm = _; rw [hids]
  refine ⟨by rw [hrsp]; exact h1, by rw [hrsp]; exact h2, h14.trans h3, h15.trans h4, hdf.trans h5, Kept.trans' h6 hk, hbp, hj,
    ConLecheX86.F2.Prove.F1.PsLines.linesM_take_succ hj h9 hstep,
    ⟨hI, hM.vok, ?_⟩, ⟨StoreAcc2.of_grow h11.1 hM.grow, ?_, ?_, ?_⟩, h12.trans hM.grow, ?_, ?_, h15', h16, h17, h18, h19, ?_⟩
  · show (withTab W).ok p' q'.wi
    rw [hM.wi]; exact (withTab W).keepE h10.2.2 (hM.entry hcap)
  · exact hM.vacc
  · show IdAcc { q'.ids with ex := ⟨q'.ids.ex.base, q'.ids.ex.cells.set q'.ids.ne v⟩, ne := q'.ids.ne + 1 }
    rw [hids]
    exact h11.2.2.1
  · show (withTab W).acc _ q'.wi
    rw [hM.wi]; exact h11.2.2.2
  · show W.keep x.q.wi q'.wi
    rw [hM.wi]; exact h13
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h14'.x0⟩
    · show q'.ids.nm.base = _; rw [hids]; exact h14'.nm
    · show q'.ids.lv.base = _; rw [hids]; exact h14'.lv
    · show q'.ids.ex.base = _; rw [hids]; exact h14'.ex
    · show x.q.ids.tab.Le q'.ids.tab; rw [hids]; exact h14'.tab
    · show ConLecheX86.Prove.F1.Apply.XlKeep x.q.ids q'.ids; rw [hids]; exact h14'.room
  · refine ⟨?_, fun h0 => ?_, ?_, ?_, h20.lst.mono (fun _ _ _ hg => hg hcap), h20.lim, h20.bare⟩
    · rw [hM.names]; exact h20.name
    · rw [hM.names]
      refine ⟨(h20.pnam h0).1, (h20.pnam h0).2.trans ?_⟩
      show q.ids.nm.cells.getD _ 0#32 = (exPush q' v).ids.nm.cells.getD _ 0#32
      rw [hN]
    · refine h20.num.mono fun t' v' n' hg => hg.mono (by lia) ?_
      intro m hm
      rw [hE, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD]
    · have e' : nmAt (exPush q' v).ids = nmAt q.ids := by funext m; show (exPush q' v).ids.nm.cells.getD m 0#32 = _; rw [hN]
      rw [hM.names, e']; exact h20.nam

omit [XHost] in
/-- The kept texts, whatever is known. -/
theorem _root_.ConLecheX86.F2.Prove.F1.PsLines2.MidSt.textsPlain {N : Nat} {r13 : BitVec 64} {o : BitVec 32} {ie fn : BitVec 64} (h : MidSt N r13 o ie fn) :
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
  lia

omit [XHost] in
/-- The two bytes 255 written behind `,"fn":`. -/
theorem putW_fn (d1 d2 : BitVec 8) : putW (fnW d1 d2) 6 .W16 65535#16 = fnW 255#8 255#8 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := d1.isLt
  have h2 := d2.isLt
  rw [toNat_putW _ _ _ _ (by decide), fnW, fnW, ConLecheX86.Prove.F1.Swar.wob_toNat _ rfl,
    ConLecheX86.Prove.F1.Swar.wob_toNat _ rfl]
  simp only [List.map_cons, List.map_nil, ConLecheX86.Prove.F1.Swar.hor, Width.bytes, Width.bits, BitVec.toNat_ofNat]
  lia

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
/-- **`ps_plain__made`**, with the step of the images. -/
theorem r_made {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
    (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.made j p q g e h p' q') := by
  xenter hk
  obtain ⟨hC, hM, hbx, hrax, hmid, hcn0⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  have hj := hM.lt
  have hsz := hok.1.ex.size
  have hlen := hok.1.ex.len
  have hle := hok.1.ex.le
  have hcap := hok.1.cap
  have hids := hM.ids
  have hcn : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q'.ids.ne + 1) q'.ids.cap (g.cnt - 3#64) := by
    rw [hids]; exact hcn0
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := hacc.2.2.1.2.2.1
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  obtain ⟨d1, d2, hie, hfn⟩ := hmid.textsPlain
  have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = h := by
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hM.img hM.dec).2.2
    rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt h32]
  simp only [LoopMem, PCells, IdCells, toW]
  rw [← h14, ← h15, hids]
  xrun hk stops ["ps_plain__next"]
  · xend
    exact ps_end2 h14 h15 hkept ⟨ConLecheX86.Prove.Exit.GiveUp.decline, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ (by
      have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm; xdrop_s h0)
  rename_i hnc0
  have hnc : q.ids.ne < q.ids.cap := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hnc0; lia
  have hix : (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64 - q.ids.ex.base).toNat = 4 * q.ids.ne := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have k1 : WrOK (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64) 4 := hEx.within (by rw [hix]; lia)
  have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by rw [BitVec.ofNat_add]
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  have h11 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) =
      (exAt (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)).ids (p'.exprs.size - 1)).setWidth 64 := by
    show _ = BitVec.setWidth 64 ((q'.ids.ex.cells.set q'.ids.ne _).getD _ 0#32)
    rw [hids, hsz', Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by lia)]; rfl
  xrun hk stops ["ps_plain__next"]
  xcut (.step (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec))
    { g with fn := g.fn, ie := g.ie, off := g.off, cnt := g.cnt - 3#64 })
  · refine ⟨⟨MadeOK.core hC0 hM hnc hv g.fn g.ie g.off (g.cnt - 3#64) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hbp, hbx,
      ⟨by lia, h11⟩, ?_⟩, hcn⟩
    rw [hsz', Nat.add_sub_cancel]; exact hmid
  · simp only [LoopMem, PCells, IdCells, toW, RdCells]
    rw [← h14, ← h15, hids]
    rw [i4, i1] at hm
    simp only [RdCells] at hm
    xsep hm
  · show 10 * (x.ls.length - (j + 1)) + 1011 < _
    lia

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
