import ConLecheX86.F2.Prove.Ctx.PlaceCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB)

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

set_option maxHeartbeats 4000000 in
theorem r_put {k : Nat} (hk : XInfixAt PlaceCode.code k) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (q : Nat) (y : PlaceRes) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.put q y) := by
  xenter hk
  obtain ⟨E, Fm, hax, hq, hp⟩ := hpre
  subst hax
  have K := Fm.toKp
  have hfr := E.frame Fm.lim
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [Fm.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hT8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hT16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec := Fm.rsp.symm
  have hrd := (E.area.guard (slack := 16) (by lia)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec from hT16] at hrd
  have r0 : RdOK s.regs.rsp.toBitVec 8 := hrd.within (by rw [BitVec.sub_self]; decide)
  have r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrd.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  have r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hrd.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  obtain ⟨hS8, hS16⟩ := E.acc
  have hls := K.tab.lenS
  have hlt := K.tab.lenT
  obtain ⟨i, hi⟩ : ∃ i, slotOf x.e = i := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, slotAd x.S x.e = Z := ⟨_, rfl⟩
  have hi64 : i < 65536 := hi ▸ slotOf_lt x.e
  have o0 := slot_off0 x.S x.e
  have o4 := slot_off4 x.S x.e
  have o8 := slot_off8 x.S x.e
  have oq := ser_off s.regs.r14.toBitVec s.regs.rax.toBitVec (by lia)
  rw [hZ, hi, ← h14] at o0 o4 o8
  rw [← h14] at hS8 hS16
  have w0 : WrOK (Z + 55050240#64) 4 := hS16.within (by lia)
  have w4 : WrOK (Z + 55050244#64) 4 := hS16.within (by lia)
  have w8 : WrOK (Z + 55050248#64) 8 := hS16.within (by lia)
  have wq : WrOK (s.regs.r14.toBitVec + s.regs.rax.toBitVec * 8#64 + 54525952#64) 8 := hS8.within (by lia)
  have rq := RdOK.of_wr wq
  have wS : WrOK (s.regs.r14.toBitVec + 3664#64) 8 := by rw [h14]; exact E.wrS.sub 3664 8 (by decide)
  have rS := RdOK.of_wr wS
  simp only [FrMem, Cells, PlaceCells]
  rw [hT8, hT16, hT, hZ, ← h14]
  xstep 3
  refine rdIn (rdA (a := s.regs.r14.toBitVec + 54525952#64) (ws := y.sers) (j := s.regs.rax.toBitVec.toNat) (by xent) oq (by lia)) fun hrdq => ?_
  clear hS8 hS16
  have he32 := E.e32
  have hw : (putW (putW (y.tab.getD (2 * i) 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.ofNat 64 x.e))) 4 .W32 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat =
      x.e + s.regs.rax.toBitVec.toNat * 2 ^ 32 := by
    rw [two_halves, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  have back : ∀ (m : DataMem) (y' : PlaceRes),
      m ⊨ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.e) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ Z) ∗
        memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ ((X86WP.Heap.pointsToWords32 x.B x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗ PlaceCells s.regs.r14.toBitVec x.first x.left y'.ser y'.sers y'.tab) ∗ R)) →
      m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y' ∗ R)) := by
    intro m y' h
    unfold Cells
    rw [hT, ← h14]
    have h1 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [Fm.rsp]; exact sub16 (by lia)
    exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (frame_back (by lia) (by have := E.hi; lia)))) h
  have hup : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hT, BitVec.add_assoc]; rfl
  xrun hk
  ·
    xend
    refine out_none E ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ hup rfl (back _ y ?_)
    simp only [PlaceCells]
    xsep hm
  ·
    have hcar : decide (18446744073709551616 ≤ 1 + y.ser.toNat) = false := by with_reducible assumption
    have hlt1 : y.ser.toNat + 1 < 2 ^ 64 := by have := of_decide_eq_false hcar; lia
    have hs1 : (y.ser + 1#64).toNat = y.ser.toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hN := K.tab.number hq hlt1
    have hg : (y.sers.set s.regs.rax.toBitVec.toNat (y.ser + 1#64)).getD s.regs.rax.toBitVec.toNat 0#64 = y.ser + 1#64 := by rw [getD_set64_at _ _ _ _ (by lia), ite_eq_left rfl]
    have hP := hN.put (i := i) hi64 he32 hq hw (by rw [hg]; intro h; rw [h] at hs1; simp at hs1) hp
    rw [hg] at hP
    xend
    rw [slot_put o0 o4 o8 (by lia), oq, show 8 * s.regs.rax.toBitVec.toNat / 8 = s.regs.rax.toBitVec.toNat by lia] at hm
    refine out_some (y := ⟨y.ser + 1#64, y.sers.set s.regs.rax.toBitVec.toNat (y.ser + 1#64), _⟩) E ⟨K.keep, K.r12, K.r13, K.df, hP⟩ hup rfl hq hp (back _ _ ?_)
    simp only [PlaceCells]
    xsep hm
  ·
    have hne : (y.sers.getD s.regs.rax.toBitVec.toNat 0#64 == 0#64) = false := by with_reducible assumption
    have hP := K.tab.put (i := i) hi64 he32 hq hw (by simpa using hne) hp
    xend
    rw [slot_put o0 o4 o8 (by lia)] at hm
    obtain ⟨T', hT'⟩ : ∃ T', (y.tab.set (2 * i) (putW (putW (y.tab.getD (2 * i) 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.ofNat 64 x.e))) 4 .W32
      (BitVec.setWidth 32 s.regs.rax.toBitVec))).set (2 * i + 1) (y.sers.getD s.regs.rax.toBitVec.toNat 0#64) = T' := ⟨_, rfl⟩
    rw [hT'] at hP hm
    refine out_some (y := ⟨y.ser, y.sers, T'⟩) E ⟨K.keep, K.r12, K.r13, K.df, hP⟩ hup rfl hq hp (back _ _ ?_)
    simp only [PlaceCells]
    xsep hm

end ConLecheX86.F2.Prove.Ctx.Place
