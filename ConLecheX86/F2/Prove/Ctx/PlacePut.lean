import ConLecheX86.F2.Prove.Ctx.PlaceCuts
import ConLecheX86.F2.Prove.Walk.ClMemo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB)

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells numW numW_toNat key_reg)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.F2.Prove.Walk.Wn (keyP keyP_of aMark_ansW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (wkOK_put)
open ConLecheX86.Hand.Kept.SlotTab (kW aW ansW putKA)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff wkFront wkArea oWk1 oWk)

namespace ConLecheX86.F2.Prove.Ctx.Place

section Words

variable {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}

/-- A load of a word of a list, with the word's number named. -/
theorem rdA (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = 8 * j) (hb : j < ws.length) : X86WP.MemRd (Satisfies P) ea .W64 (ws.getD j 0#64) := by
  have := X86WP.Heap.MemRd.of_words64_in h hk (by lia) (by lia)
  rwa [show 8 * j / 8 = j by lia] at this

/-- The slot's first word from its two halves. -/
theorem two_halves (z : BitVec 64) (u v : BitVec 32) : (putW (putW z 0 .W32 u) 4 .W32 v).toNat = u.toNat + v.toNat * 2 ^ 32 := by
  have hu := u.isLt; have hv := v.isLt; have hz := z.isLt
  simp only [putW, BitVec.toNat_ofNat, Width.bytes] at *
  lia

/-- The three stores into a slot, as two words: the term with the place, and the number. -/
theorem slot_put {tab : List (BitVec 64)} {a0 a4 a8 i : Nat} (h0 : a0 = 16 * i) (h4 : a4 = 16 * i + 4) (h8 : a8 = 16 * i + 8) (hl : 2 * i < tab.length) (u v : BitVec 32) (n : BitVec 64) :
    ((tab.set (a0 / 8) (putW (tab.getD (a0 / 8) 0#64) (a0 % 8) .W32 u)).set (a4 / 8)
      (putW ((tab.set (a0 / 8) (putW (tab.getD (a0 / 8) 0#64) (a0 % 8) .W32 u)).getD (a4 / 8) 0#64) (a4 % 8) .W32 v)).set (a8 / 8) n =
      (tab.set (2 * i) (putW (putW (tab.getD (2 * i) 0#64) 0 .W32 u) 4 .W32 v)).set (2 * i + 1) n := by
  rw [show a0 / 8 = 2 * i by lia, show a0 % 8 = 0 by lia, show a4 / 8 = 2 * i by lia, show a4 % 8 = 4 by lia, show a8 / 8 = 2 * i + 1 by lia, List.set_set,
    getD_set64_at _ _ _ _ hl, ite_eq_left rfl]

end Words

variable [XHost]

/-- A load that the proof states itself: the stepper finds it among the hypotheses. -/
theorem rdIn {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : X86WP.MemRd (Satisfies P) a w v) (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

omit [XHost] in
/-- The two words of the frame go back to the stack's area. -/
theorem frame_back {lo r a b : BitVec 64} (h : lo.toNat ≤ r.toNat) (hr : r.toNat + 24 < 2 ^ 64) :
    (r ↦₆₄ a) ∗ ((r + 8#64) ↦₆₄ b) ∗ memRegion lo (r.toNat - lo.toNat) ⊢ memRegion lo ((r + 16#64).toNat - lo.toNat) := by
  have e8 : (r + 8#64).toNat = r.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [show r + 16#64 = r + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl, ConLecheX86.F2.Prove.Lvl.Nf.area_up (r := r + 8#64) (by lia) (by lia),
    ConLecheX86.F2.Prove.Lvl.Nf.area_up h (by lia)]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))) (Entails.of_eq ?_)
  ac_rfl

omit [XHost] in
theorem offP_ge (e : Nat) : (offP e).ult 18446744073708503040#64 = false := by
  have h := slotOf_lt e
  unfold offP
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem wkOff_lt {j : Nat} (h : WkPlace j) : (wkOff j).ult 18446744073708503040#64 = true := by
  have h' : j < wkFront + wkArea := h
  unfold wkFront wkArea at h'
  unfold wkOff wkFront
  rw [BitVec.ult_eq_decide, decide_eq_true_eq]
  split
  · rw [show BitVec.ofNat 64 (2 * j) - 27581936#64 = BitVec.ofNat 64 (2 * j) + 18446744073681969680#64 by generalize BitVec.ofNat 64 (2 * j) = A; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia

structure PutAt (x : PlaceArgs) (lo : BitVec 64) (t s : MachineData) : Prop where
  h14 : s.regs.r14.toBitVec = x.S
  hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64
  hT8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 8#64
  hT16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec
  r0 : RdOK s.regs.rsp.toBitVec 8
  r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8
  r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8
  hup : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64

theorem put_at {x : PlaceArgs} {lo z : BitVec 64} {y : PlaceRes} {t s : MachineData} (E : Env x lo t) (Fm : Fr x z y t s) : PutAt x lo t s := by
  have K := Fm.toKp
  have hfr := E.frame Fm.lim
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [Fm.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hT16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec := Fm.rsp.symm
  have hrd := (E.area.guard (slack := 16) (by lia)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec from hT16] at hrd
  exact ⟨by rw [K.keep.2.2.1]; exact E.r14, hT, by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hT16, hrd.within (by rw [BitVec.sub_self]; decide), hrd.within (by rw [X86WP.bv_add_sub_cancel_left]; decide),
    hrd.within (by rw [X86WP.bv_add_sub_cancel_left]; decide), by rw [hT, BitVec.add_assoc]; rfl⟩

theorem put_back {x : PlaceArgs} {lo z : BitVec 64} {y : PlaceRes} {t s : MachineData} {R : SepProp} {ra : Int64} (E : Env x lo t) (Fm : Fr x z y t s) (A : PutAt x lo t s) (m : DataMem)
    (y' : PlaceRes) (h : m ⊨ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.e) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ z) ∗
        memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ ((X86WP.Heap.pointsToWords32 x.B x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗ PlaceFl s.regs.r14.toBitVec x.lim x.first x.left y'.ser y'.sers y'.tab ∗ NumCells s.regs.r14.toBitVec (setWk x.c y'.w)) ∗ R))) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y' ∗ R)) := by
  have hfr := E.frame Fm.lim
  unfold Cells
  rw [A.hT, ← A.h14]
  have h1 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [Fm.rsp]; exact sub16 (by lia)
  exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (frame_back (by lia) (by have := E.hi; lia)))) h

set_option maxHeartbeats 4000000 in
theorem r_put_tab {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (q : Nat)
    (y : PlaceRes) : (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.put (offP x.e) q y) := by
  xenter hk
  obtain ⟨E, Fm, hax, hq, hp⟩ := hpre
  subst hax
  have K := Fm.toKp
  have A := put_at E Fm
  have back := put_back (R := R) (ra := ra) E Fm A
  obtain ⟨h14, hT, hT8, hT16, r0, r8, r16, hup⟩ := A
  obtain ⟨hS8, hS16⟩ := E.acc
  have hls := K.tab.tab.lenS
  have hlt := K.tab.tab.lenT
  obtain ⟨i, hi⟩ : ∃ i, slotOf x.e = i := ⟨_, rfl⟩
  have hge := offP_ge x.e
  obtain ⟨Z, hZ⟩ : ∃ Z, offP x.e = Z := ⟨_, rfl⟩
  have hi64 : i < 65536 := hi ▸ slotOf_lt x.e
  have o0 := slot_off0 s.regs.r14.toBitVec x.e
  have o4 := slot_off4 s.regs.r14.toBitVec x.e
  have o8 := slot_off8 s.regs.r14.toBitVec x.e
  have oq := ser_off s.regs.r14.toBitVec s.regs.rax.toBitVec (by lia)
  rw [hZ, hi] at o0 o4 o8
  rw [hZ] at back hge
  rw [← h14] at hS8 hS16
  have w0 : WrOK (s.regs.r14.toBitVec + Z + 56098816#64) 4 := hS16.within (by lia)
  have w4 : WrOK (s.regs.r14.toBitVec + Z + 56098820#64) 4 := hS16.within (by lia)
  have w8 : WrOK (s.regs.r14.toBitVec + Z + 56098824#64) 8 := hS16.within (by lia)
  have wq : WrOK (s.regs.r14.toBitVec + s.regs.rax.toBitVec * 8#64 + 54525952#64) 8 := hS8.within (by lia)
  have rq := RdOK.of_wr wq
  have wS : WrOK (s.regs.r14.toBitVec + 3664#64) 8 := by rw [h14]; exact E.wrS.sub 3664 8 (by decide)
  have rS := RdOK.of_wr wS
  have rN : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := by rw [h14]; exact RdOK.of_wr (E.wrS.sub 3640 4 (by decide))
  have hN16 := E.num.num
  obtain ⟨NR, hNR⟩ : ∃ NR, NumCells s.regs.r14.toBitVec (setWk x.c y.w) = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.c.num) ∗ NR := ⟨_, rfl⟩
  simp only [FrMem, Cells, PlaceFl]
  rw [hT8, hT16, hT, hZ, ← h14, hNR]
  xstep 5
  · rename_i h; rw [hge] at h; cases h
  refine rdIn (rdA (a := s.regs.r14.toBitVec + 54525952#64) (ws := y.sers) (j := s.regs.rax.toBitVec.toNat) (by xent) oq (by lia)) fun hrdq => ?_
  clear hS8 hS16
  have he32 := E.e32
  obtain ⟨V, hV⟩ : ∃ V, BitVec.setWidth 32 (s.regs.rax.toBitVec + BitVec.setWidth 64 (numW x.c.num)) = V := ⟨_, rfl⟩
  have hVn : V.toNat % 65536 = s.regs.rax.toBitVec.toNat := by
    rw [← hV, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, numW_toNat hN16]; lia
  have hw : (putW (putW (y.tab.getD (2 * i) 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.ofNat 64 x.e))) 4 .W32 V).toNat = x.e + V.toNat * 2 ^ 32 := by
    rw [two_halves, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  have hw0 : (putW (putW (y.tab.getD (2 * i) 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.ofNat 64 x.e))) 4 .W32 V).toNat % 2 ^ 32 = x.e := by rw [hw]; lia
  have hw1 : (putW (putW (y.tab.getD (2 * i) 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.ofNat 64 x.e))) 4 .W32 V).toNat / 2 ^ 32 % 65536 = s.regs.rax.toBitVec.toNat := by
    rw [hw]; lia
  xrun hk
  ·
    xrun hkK
    ·
      xrun hk
      xend
      refine out_none (y := y) E ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ hup rfl (back _ y ?_)
      simp only [PlaceFl]
      rw [hNR]
      xsep hm
    ·
      have hcar : decide (18446744073709551616 ≤ 1 + y.ser.toNat) = false := by with_reducible assumption
      have hlt1 : y.ser.toNat + 1 < 2 ^ 64 := by have := of_decide_eq_false hcar; lia
      have hs1 : (y.ser + 1#64).toNat = y.ser.toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hN := K.tab.tab.number hq hlt1
      have hg : (y.sers.set s.regs.rax.toBitVec.toNat (y.ser + 1#64)).getD s.regs.rax.toBitVec.toNat 0#64 = y.ser + 1#64 := by rw [getD_set64_at _ _ _ _ (by lia), ite_eq_left rfl]
      have hP := hN.put (i := i) hi64 he32 hq hw0 hw1 (by rw [hg]; intro h; rw [h] at hs1; simp at hs1) hp
      rw [hg] at hP
      xrun hk
      xend
      rw [hV, slot_put o0 o4 o8 (by lia), oq, show 8 * s.regs.rax.toBitVec.toNat / 8 = s.regs.rax.toBitVec.toNat by lia] at hm
      refine out_some (y := ⟨y.ser + 1#64, y.sers.set s.regs.rax.toBitVec.toNat (y.ser + 1#64), _, y.w⟩) E ⟨K.keep, K.r12, K.r13, K.df, ⟨hP, K.tab.ok, K.tab.inv, K.tab.mark⟩⟩ hup rfl hq hp (back _ _ ?_)
      simp only [PlaceFl]
      rw [hNR]
      xsep hm
  ·
    have hne : (y.sers.getD s.regs.rax.toBitVec.toNat 0#64 == 0#64) = false := by with_reducible assumption
    have hP := K.tab.tab.put (i := i) hi64 he32 hq hw0 hw1 (by simpa using hne) hp
    xend
    rw [hV, slot_put o0 o4 o8 (by lia)] at hm
    obtain ⟨T', hT'⟩ : ∃ T', (y.tab.set (2 * i) (putW (putW (y.tab.getD (2 * i) 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.ofNat 64 x.e))) 4 .W32 V)).set (2 * i + 1)
      (y.sers.getD s.regs.rax.toBitVec.toNat 0#64) = T' := ⟨_, rfl⟩
    rw [hT'] at hP hm
    refine out_some (y := ⟨y.ser, y.sers, T', y.w⟩) E ⟨K.keep, K.r12, K.r13, K.df, ⟨hP, K.tab.ok, K.tab.inv, K.tab.mark⟩⟩ hup rfl hq hp (back _ _ ?_)
    simp only [PlaceFl]
    rw [hNR]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_put_far {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (q : Nat)
    (y : PlaceRes) (j : Nat) (hj : WkPlace j) : (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.put (wkOff j) q y) := by
  xenter hk
  obtain ⟨E, Fm, hax, hq, hp⟩ := hpre
  subst hax
  have K := Fm.toKp
  have A := put_at E Fm
  have back := put_back (R := R) (ra := ra) E Fm A
  obtain ⟨h14, hT, hT8, hT16, r0, r8, r16, hup⟩ := A
  have hlt := wkOff_lt hj
  have he32 := E.e32
  have hN16 := E.num.num
  have hslot := WkPlace.slot hj K.tab.ok
  have hwacc := E.wacc
  rw [← h14] at hwacc
  obtain ⟨w0, w8⟩ := hwacc.slot hj
  have w8' : WrOK (s.regs.r14.toBitVec + wkOff j * 8#64 + 278921224#64) 4 := w8.within (by rw [BitVec.sub_self]; decide)
  have rN : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := by rw [h14]; exact RdOK.of_wr (E.wrS.sub 3640 4 (by decide))
  obtain ⟨NR, hNR, hNP⟩ : ∃ NR, NumCells s.regs.r14.toBitVec (setWk x.c y.w) = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.c.num) ∗
      ((s.regs.r14.toBitVec + wkOff j * 8#64 + 278921216#64) ↦₆₄ kW y.w.tab j) ∗ ((s.regs.r14.toBitVec + wkOff j * 8#64 + 278921224#64) ↦₆₄ aW y.w.tab j) ∗ NR ∧
      ∀ key a, NumCells s.regs.r14.toBitVec (setWk x.c { y.w with tab := putKA y.w.tab j key a }) = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.c.num) ∗
        ((s.regs.r14.toBitVec + wkOff j * 8#64 + 278921216#64) ↦₆₄ key) ∗ ((s.regs.r14.toBitVec + wkOff j * 8#64 + 278921224#64) ↦₆₄ a) ∗ NR := by
    refine ⟨((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
      ((s.regs.r14.toBitVec + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* x.c.wn) ∗ ConLecheX86.Hand.Kept.WkTab.wkRest s.regs.r14.toBitVec y.w j, ?_, fun key a => ?_⟩
    · rw [NumCells, ConLecheX86.Hand.Kept.WkTab.wkCells_open _ hslot]; ac_rfl
    · rw [NumCells, ConLecheX86.Hand.Kept.WkTab.wkCells_put _ hslot]; ac_rfl
  simp only [FrMem, Cells]
  rw [hT8, hT16, hT, ← h14, hNR]
  obtain ⟨Z, hZ⟩ : ∃ Z, wkOff j = Z := ⟨_, rfl⟩
  rw [hZ] at back hlt w0 w8' hNP ⊢
  xrun hk
  · xrun hkK
    have hkey := (BitVec.add_comm _ _).trans (key_reg (c := 65534) (e := x.e) (r := 65534#64) (rdi := BitVec.ofNat 64 x.e) E.pos hN16 (Nat.le_refl _) he32 rfl (by rw [BitVec.toNat_ofNat]; lia))
    obtain ⟨r, hr⟩ : ∃ r, BitVec.setWidth 32 (s.regs.rax.toBitVec + 1#64) = r := ⟨_, rfl⟩
    have hrn : r.toNat = s.regs.rax.toBitVec.toNat + 1 := by rw [← hr, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    xend
    rw [hkey, hr] at hm
    refine out_some (y := ⟨y.ser, y.sers, y.tab, { y.w with tab := putKA y.w.tab j (keyP x.e 65534 x.c.num) (ansW (aW y.w.tab j) r) }⟩) E
      ⟨K.keep, K.r12, K.r13, K.df, ⟨K.tab.tab, wkOK_put K.tab.ok hslot (keyP_of he32 (by decide) E.pos hN16).1 (by rw [aMark_ansW]; exact K.tab.ok.turns _ hslot),
        K.tab.inv.put hslot ((E.says x.e r he32).mpr ⟨_, hrn, hq, hp⟩), K.tab.mark⟩⟩ hup rfl hq hp (back _ _ ?_)
    simp only []
    rw [hNP]
    unfold ansW
    xsep hm
  · rename_i h; rw [hlt] at h; cases h

theorem r_put {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (z : BitVec 64)
    (q : Nat) (y : PlaceRes) : (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.put z q y) := by
  intro s hpre m hm
  rcases hpre.2.1.slot with rfl | ⟨j, hj, rfl⟩
  · exact r_put_tab hk hkK x lo R ra t q y s hpre m hm
  · exact r_put_far hk hkK x lo R ra t q y j hj s hpre m hm

end ConLecheX86.F2.Prove.Ctx.Place
