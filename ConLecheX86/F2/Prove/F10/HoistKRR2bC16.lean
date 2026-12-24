import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

omit [XHost] in
private theorem r2b_offK (a : BitVec 64) (n : Nat) (h : n < 2 ^ 64) : (a + BitVec.ofNat 64 n - a).toNat = n := by
  rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem r2b_R0_leK (x : HArgs hoistV) (g : Geo) : R0Of x g ≤ 2 ^ 32 := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  unfold R0Of r10Of; omega

omit [XHost] in
private theorem r2b_getD_set_neK (l : List (BitVec 64)) {i j : Nat} (v : BitVec 64) {d : BitVec 64} (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- Frame words that agree but at ROOM (17), WCNT (22) and the root state (24-29). -/
private def r2b_AgK (fw fw' : List (BitVec 64)) : Prop :=
  fw'.length = fw.length ∧ ∀ j, j ≠ 17 → j ≠ 22 → (j < 24 ∨ 29 < j) → fw'.getD j 0 = fw.getD j 0

omit [XHost] in
private theorem r2b_Ag_reflK (fw : List (BitVec 64)) : r2b_AgK fw fw := ⟨rfl, fun _ _ _ _ => rfl⟩

omit [XHost] in
private theorem r2b_Ag_setK {fw fw' : List (BitVec 64)} (h : r2b_AgK fw fw') {i : Nat} (v : BitVec 64)
    (hi : i = 17 ∨ i = 22 ∨ (24 ≤ i ∧ i ≤ 29)) : r2b_AgK fw (fw'.set i v) :=
  ⟨by rw [List.length_set, h.1], fun j h1 h2 h3 => by
    rw [r2b_getD_set_neK _ _ (by omega)]; exact h.2 j h1 h2 h3⟩

private theorem r2b_fixCK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (ha : r2b_AgK fw fw') : FixC x g fw' := by
  obtain ⟨hl, hj⟩ := ha
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, ⟨l1, l2, l3⟩, f5, f10, f11, f12, f13, f14, f15, f16, f78⟩ := h
  refine ⟨⟨by rw [hl, h0], ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hj _ (by omega) (by omega) (by omega)]; assumption)

private theorem r2b_h2tK {x : HArgs hoistV} {g : Geo} {im : FImg} {fw' : List (BitVec 64)} (h : H2T x g im)
    (ha : r2b_AgK im.fw fw') : H2T x g { im with fw := fw' } := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨⟨cnt, hc, hcl, hix, hnz⟩, hfp, ⟨hol, ho18, hos⟩⟩ := h
  refine ⟨⟨cnt, ?_, hcl, hix, hnz⟩, ?_, ⟨hol, ?_, ?_⟩⟩
  · show fw'.getD 8 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact hc
  · intro j hj15
    show fw'.getD (33 + j) 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact hfp j hj15
  · show fw'.getD 18 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact ho18
  · intro j hjl
    obtain ⟨a, b⟩ := hos j hjl
    have : j < 15 := by omega
    exact ⟨by rw [hj _ (by omega) (by omega) (by omega)]; exact a,
      by rw [hj _ (by omega) (by omega) (by omega)]; exact b⟩

private theorem r2b_opAtK {x : HArgs hoistV} {im : FImg} {og : OpG} {fw' : List (BitVec 64)} (h : OpAt x im og)
    (ha : r2b_AgK im.fw fw') : OpAt x { im with fw := fw' } og := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, ?_, h4⟩
  · show fw'.getD 30 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact h2
  · show fw'.getD 31 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact h3

private theorem r2b_tgAtK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob : Nat}
    {fw' : List (BitVec 64)} (h : TgAt x im tg ob) (ha : r2b_AgK im.fw fw') : TgAt x { im with fw := fw' } tg ob := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨h1, h2, ⟨has, hh, hb⟩, h4⟩ := h
  refine ⟨h1, h2, ⟨has, ?_, hb⟩, ?_⟩
  · show fw'.getD 20 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact hh
  · show fw'.getD 19 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact h4

private theorem r2b_rootStK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {k : Nat} {rest : List Handle}
    (h : RootSt x fw k rest) (hr : ∀ j, 24 ≤ j → j ≤ 29 → fw'.getD j 0 = fw.getD j 0) : RootSt x fw' k rest := by
  unfold RootSt at h ⊢
  rw [hr 24 (by omega) (by omega), hr 25 (by omega) (by omega), hr 26 (by omega) (by omega),
    hr 27 (by omega) (by omega), hr 28 (by omega) (by omega), hr 29 (by omega) (by omega)]
  exact h

/-- The walk cut after a pop of the walk stack. -/
private theorem r2b_wk_popK {x : HArgs hoistV} {g : Geo} {im : FImg} {og : OpG} {w : WalkG} {s s' : MachineData}
    {fw' : List (BitVec 64)} {e : Nat} {ws' : List Nat}
    (hw : WkAt x g im og w s) (hws : w.ws = e :: ws') (ha : r2b_AgK im.fw fw')
    (hr : ∀ j, 24 ≤ j → j ≤ 29 → fw'.getD j 0 = im.fw.getD j 0)
    (h22 : fw'.getD 22 0 = BitVec.ofNat 64 ws'.length)
    (h17 : fw'.getD 17 0 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - ws'.length))
    (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13.toBitVec = aS x g + BitVec.ofNat 64 (4 * (R0Of x g - ws'.length)))
    (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp) :
    WkAt x g { im with fw := fw' } og { w with ws := ws' } s' := by
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, -, -, hr12, -, hvis, h23, hvc, hrs, hrbx, hrbp,
    hcs⟩ := hw
  rw [hws] at hstk
  obtain ⟨hstk', -⟩ := stk_popW hstk
  refine ⟨r2b_opAtK hop ha, hgi, r2b_tgAtK htg ha, hkM, hik, htgk, hds0, hdg, hstk', ?_, h22, h17, ?_, h13, hvis, ?_,
    hvc, r2b_rootStK hrs hr, ?_, ?_, hcs⟩
  · show fw'.getD 21 0 = _
    rw [ha.2 _ (by omega) (by omega) (by omega)]; exact h21
  · rw [h12]; exact hr12
  · show fw'.getD 23 0 = _
    rw [ha.2 _ (by omega) (by omega) (by omega)]; exact h23
  · rw [hbx]; exact hrbx
  · rw [hbp]; exact hrbp

omit [XHost] in
private theorem r2b_addr_subK (a : BitVec 64) (o n : Nat) (h : o + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 o + BitVec.ofNat 64 n - a).toNat = o + n := by
  rw [BitVec.add_assoc, bv_add_sub_cancel_left, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The walk stack's top cell is in the hoist area. -/
private theorem r2b_stk_wrK {x : HArgs hoistV} {g : Geo} {r13 : BitVec 64} {n : Nat} (hgeo : GeoOK x g)
    (hHw : WrOK (hiOf x).hb (hxOf x)) (hn : 1 ≤ n) (hnR : n ≤ R0Of x g)
    (h13 : r13 = aS x g + BitVec.ofNat 64 (4 * (R0Of x g - n))) : WrOK r13 4 := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  refine hHw.within ?_
  rw [h13]
  have hg := hgeo.2.2.2
  have hR := r2b_R0_leK x g
  have e : (aS x g + BitVec.ofNat 64 (4 * (R0Of x g - n)) - (hiOf x).hb).toNat =
      sOff x.o.m g + 4 * (R0Of x g - n) :=
    r2b_addr_subK _ _ _ (by simp only [sOff] at hg ⊢; omega)
  rw [e]
  simp only [sOff, R0Of, r10Of] at hg hnR ⊢
  omega

omit [XHost] in
private theorem r2b_walkM_eqK (g : Geo) (w w' : WalkG) (hv : w'.vcnt = w.vcnt)
    (hl : 2 * w'.rest.length + w'.ws.length + 1 = 2 * w.rest.length + w.ws.length) :
    walkM g w' 0 + 2 ^ 100 = walkM g w 0 := by
  unfold walkM
  rw [hv]
  omega

omit [XHost] in
private theorem r2b_getD_set_eqK (l : List (BitVec 64)) {i : Nat} (v : BitVec 64) {d : BitVec 64}
    (h : i < l.length) : (l.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
private theorem r2b_succ64K (n : Nat) (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem r2b_pred64K (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem r2b_add4K (a : BitVec 64) (n : Nat) (h : 4 * n + 4 < 2 ^ 64) :
    a + BitVec.ofNat 64 (4 * n) + 4#64 = a + BitVec.ofNat 64 (4 * n + 4) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The VIS home: the hash of `e` shifted by `64 - vlg`. -/
private theorem r2b_homeK (vlg e : Nat) (h10 : 10 ≤ vlg) (h26 : vlg ≤ 26) :
    (11400714819323198485#64 * BitVec.setWidth 64 (BitVec.ofNat 32 e)) >>>
        ((BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (64 - vlg))).toNat &&& 63) =
      BitVec.ofNat 64 (homeOf vlg (e % 2 ^ 32)) := by
  have hs : (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (64 - vlg))).toNat &&& 63 = 64 - vlg := by
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.shiftRight_zero]
    omega
  have hw : BitVec.setWidth 64 (BitVec.ofNat 32 e) = BitVec.ofNat 64 (e % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega
  rw [hs, hw]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, homeOf, HC]
  have hlt : (11400714819323198485#64 * BitVec.ofNat 64 (e % 2 ^ 32)).toNat / 2 ^ (64 - vlg) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _)
  rw [Nat.mod_eq_of_lt hlt]

set_option maxHeartbeats 4000000 in
theorem r_wlK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.wl g im og w) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2, hwk, hweq⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := id hcom
  have hfl79 : im.fw.length = 79 := hfix.1.1
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, hr12, hr13, hvis, h23, hvc, hrs,
    hrbx, hrbp, hcs⟩ := id hwk
  have hR0 := r2b_R0_leK x g
  have hsklen : im.sk.length = R0Of x g := hstk.len
  have hroom := hstk.room
  have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
  have hHw : WrOK (hiOf x).hb (hxOf x) := by
    have := hacc.2.2.2.1; rw [hzero, List.length_replicate] at this; exact this
  simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
  rcases hws : w.ws with _ | ⟨e, ws'⟩
  · have e22 : im.fw.getD 22 0#64 = 0#64 := by have h := h22; rw [hws] at h; exact h
    xrunH hk
    all_goals first
      | (exfalso; have h' : (im.fw.getD 22 0#64 == 0#64) = false := by assumption
         rw [e22] at h'; simp at h'; done)
      | skip
    rw [hws, List.nil_append] at hweq
    xcut (.root g im og w)
    · exact ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2, hwk, hws, hweq⟩
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      xsep hm
    · show _ < _
      omega
  · have hws1 := hws
    rw [hws] at hr13 h22 h17 hroom
    simp only [List.length_cons] at hr13 h22 h17 hroom
    have n22 : im.fw.getD 22 0 ≠ 0#64 := by
      rw [h22]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
    have a13 : (s.regs.r13.toBitVec - aS x g).toNat = 4 * (R0Of x g - (ws'.length + 1)) := by
      rw [hr13]; exact r2b_offK _ _ (by omega)
    have hR13 : WrOK s.regs.r13.toBitVec 4 := r2b_stk_wrK hgeo hHw (by omega) (by omega) hr13
    xrunH hk
    have hpop := stk_popW (hws ▸ hstk)
    have he32 : e < 2 ^ 32 := hstk.wlt e (by rw [hws]; exact List.mem_cons_self)
    have i13 : (s.regs.r13.toBitVec - aS x g).toNat / 4 = R0Of x g - ws'.length - 1 := by
      rw [a13]; omega
    have hsk : im.sk.getD ((s.regs.r13.toBitVec - aS x g).toNat / 4) 0#32 = BitVec.ofNat 32 e := by
      rw [i13]; exact hpop.2
    have hag : r2b_AgK im.fw ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
        ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)) :=
      r2b_Ag_setK (r2b_Ag_setK (r2b_Ag_reflK _) _ (by omega)) _ (by omega)
    have hfw : ∀ j, j ≠ 17 → j ≠ 22 → ∀ d : BitVec 64, ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
        ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD j d = im.fw.getD j d := by
      intro j h1 h2 d
      rw [r2b_getD_set_neK _ _ (Ne.symm h1), r2b_getD_set_neK _ _ (Ne.symm h2)]
    have hfw22 : ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
        ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 22 0 =
        BitVec.ofNat 64 ws'.length := by
      have h22' : im.fw.getD 22 0#64 = _ := h22
      rw [r2b_getD_set_neK _ _ (by omega), r2b_getD_set_eqK _ _ (by omega), h22',
        r2b_pred64K _ (by omega) (by omega), Nat.add_sub_cancel]
    have hfw17 : ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
        ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 17 0 =
        BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - ws'.length) := by
      have h17' : im.fw.getD 17 0#64 = _ := h17
      rw [r2b_getD_set_eqK _ _ (by rw [List.length_set]; omega), r2b_getD_set_neK _ _ (by omega), h17',
        r2b_succ64K _ (by omega)]
      congr 1
      omega
    have hgen : im.fw.getD 19 0#64 = _ := htg.2.2.2
    have hv10 : im.fw.getD 10 0#64 = _ := hfix.2.2.2.1
    have hv12 : im.fw.getD 12 0#64 = _ := hfix.2.2.2.2.2.1
    have hwk' := r2b_wk_popK (s' := { s with regs := { s.regs with r13 := ⟨s.regs.r13.toBitVec + 4#64⟩ } })
      hwk hws hag (fun j h1 h2 => hfw j (by omega) (by omega) 0) hfw22 hfw17 rfl
      (by
        show s.regs.r13.toBitVec + 4#64 = _
        rw [hr13, r2b_add4K _ _ (by omega)]
        congr 2
        omega) rfl rfl
    xcut (.vprobe g { im with fw := ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
        ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)) } og { w with ws := ws' } e 0)
    · refine ⟨⟨hcom, r2b_fixCK hfix hag, hgeo, hlen⟩, r2b_h2tK hh2 hag, hwk', ?_, he32, ?_, ?_, ?_, ?_, ?_,
        Nat.two_pow_pos _, fun d' hd' => absurd hd' (Nat.not_lt_zero _)⟩
      · rw [hws] at hweq; exact hweq
      · show BitVec.setWidth 64 (im.sk.getD ((s.regs.r13.toBitVec - aS x g).toNat / 4) 0#32) = _
        rw [hsk]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt he32]
      · show (11400714819323198485#64 *
            BitVec.setWidth 64 (im.sk.getD ((s.regs.r13.toBitVec - aS x g).toNat / 4) 0#32)) >>>
            ((BitVec.extractLsb' 0 8 (((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
              ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 12 0#64)).toNat &&& 63) = _
        rw [hsk, hfw 12 (by omega) (by omega), hv12, r2b_homeK _ _ hgeo.2.1 hgeo.2.2.1,
          Nat.mod_eq_of_lt he32, probeAt_zero g.vlg _ (by have := hgeo.2.2.1; omega)]
      · show 11400714819323198485#64 *
            BitVec.setWidth 64 (im.sk.getD ((s.regs.r13.toBitVec - aS x g).toNat / 4) 0#32) ||| 1#64 = _
        rw [hsk, show BitVec.setWidth 64 (BitVec.ofNat 32 e) = BitVec.ofNat 64 e by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt he32]]
        rfl
      · show ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
            ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 10 0#64 = _
        rw [hfw 10 (by omega) (by omega), hv10]
      · show ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).set 17
            ((im.fw.set 22 (im.fw.getD 22 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 19 0#64 = _
        rw [hfw 19 (by omega) (by omega), hgen]
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      xsep hm
    · have hW := r2b_walkM_eqK g w { w with ws := ws' } rfl (by simp only [hws1, List.length_cons]; omega)
      have hd : (dsCur x og { w with ws := ws' }).length = (dsCur x og w).length := rfl
      show _ < _
      rw [hd, ← hW]
      omega

end ConLecheX86.F2.Prove.F10.HoistC16
