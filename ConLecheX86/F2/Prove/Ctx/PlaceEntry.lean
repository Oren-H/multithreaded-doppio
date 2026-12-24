import ConLecheX86.F2.Prove.Ctx.PlaceCuts
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Walk.AbsGoREntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff)

namespace ConLecheX86.F2.Prove.Ctx.Place

variable [XHost]

omit [XHost] in
/-- The slot's index, as the code computes it. -/
theorem slot_reg {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) :
    BitVec.setWidth 64 ((BitVec.setWidth 32 r * 2654435761#32) >>> 16) <<< 4 = BitVec.ofNat 64 (16 * slotOf e) := by
  have h1 : BitVec.setWidth 32 r = BitVec.ofNat 32 e := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr]
  rw [h1]
  unfold slotOf
  generalize BitVec.ofNat 32 e * 2654435761#32 = p
  have hp := p.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  lia

omit [XHost] in
/-- A place's entry, by bytes. -/
theorem ent_off (S : BitVec 64) {p : BitVec 32} (hp : p.toNat < 65536) :
    (S + BitVec.setWidth 64 p <<< 4 + 277872640#64 - (S + 277872640#64)).toNat = 16 * p.toNat := by
  rw [BitVec.add_comm S, BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  lia

omit [XHost] in
/-- The tag byte of a header, compared with a number. -/
theorem tag8 {us : List (BitVec 32)} {j c : Nat} (h : fld (hdrAt us j) 0 8 = c) (hc : c < 256) (d : Nat) (hd : d < 256) :
    BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 d ↔ c = d := by
  have e : (BitVec.setWidth 8 (us.getD j 0#32)).toNat = c := by rw [← h]; exact toNat_unit_lowU us j 8
  constructor
  · intro h'
    have := congrArg BitVec.toNat h'
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at this
    exact this
  · intro h'
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, h']

/-- The call's memory, from the registers of a state. -/
theorem cells_back {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} (hsp : s.regs.rsp = t.regs.rsp)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
        PlaceFl s.regs.r14.toBitVec x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells s.regs.r14.toBitVec (setWk x.c y.w)) ∗ R))) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y ∗ R)) := by
  unfold Cells
  rw [← hsp, ← h14, ← h15]
  exact hm

/-- The same memory, as the cuts before the frame have it. -/
theorem cells_mem {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {R : SepProp} {ra : Int64} {s : MachineData} {m : DataMem}
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
        PlaceFl s.regs.r14.toBitVec x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells s.regs.r14.toBitVec (setWk x.c y.w)) ∗ R))) :
    m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y ∗ R)) := by
  unfold Cells
  rw [← h14, ← h15]
  exact hm

/-- A load that the proof states itself. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : X86WP.MemRd (Satisfies P) a w v) (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt PlaceCode.code k) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) .entry := by
  xenter hk
  obtain ⟨E, K, hsp, hdi⟩ := hpre
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome E.live
  have hE := E
  obtain ⟨hok, hlive, hfv, hct, hcp, hwS, hrB, hrE, hacc, hwacc, hnum, hpos, hsays, h24, h14t, h15t, hdit, har, hneed, hhi, hroom⟩ := E
  obtain ⟨hw8, hw16⟩ := hacc
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact h15t
  have hrdi : s.regs.rdi.toBitVec.toNat = x.e := by rw [hdi]; exact hdit
  obtain ⟨-, -, hspan, he32⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have hupos := Node.units_pos (Node.e v)
  replace hspan : @HAdd.hAdd Nat Nat Nat instHAdd x.e (Node.e v).units ≤ x.img.us.length := hspan
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hrdi]; lia
  have hlo : lo.toNat ≤ t.regs.rsp.toBitVec.toNat := har.1
  have hrr := (har.guard (slack := 0) (by lia)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [← hsp] at hrr
  rw [← h15] at hrB
  simp only [Cells, PlaceArgs.res0, CtxCells, PlaceFl]
  rw [← h14] at hrE hw8 hw16 hwS
  rw [← h14, ← h15]
  obtain ⟨⟨res, hh⟩, hfo, -, -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have htl : tagOf (.e v) < 256 := by cases v <;> simp only [tagOf] <;> lia
  have htag := tag8 hh.tag htl 2 (by decide)
  rw [← hrdi] at htag
  by_cases hf : ∃ i T, v = .fvar i T
  ·
    obtain ⟨i, T, rfl⟩ := hf
    have ht2 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := htag.mpr rfl
    have hu6 : x.e + 6 ≤ x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hspan
    have hj5 : s.regs.rdi.toBitVec.toNat + 5 < x.img.us.length := by lia
    have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
    xstep 4
    · have h5 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32 = x.img.us.getD (x.e + 5) 0#32 := by rw [hrdi]
      have h2 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = x.img.us.getD (x.e + 2) 0#32 := by rw [hrdi]
      have htop := hct.top
      have hle := hct.le
      have hwl := hct.len
      xrun hk
      ·
        xcut .num
        · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, i, T, hv⟩
        · exact cells_mem h14 h15 hm
      ·
        have hpl : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32)).ult x.top = true := by with_reducible assumption
        rw [h5]
        generalize hp : x.img.us.getD (x.e + 5) 0#32 = p at h5
        rw [h5, BitVec.ult_eq_decide, decide_eq_true_eq, htop, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p.isLt (by decide))] at hpl
        have ho := ent_off s.regs.r14.toBitVec (p := p) (by lia)
        have rE : RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 p <<< 4 + 277872640#64) 4 := hrE.within (by rw [ho]; lia)
        have hpe : x.opened[p.toNat]? = some x.e ↔ (x.ws.getD (4 * p.toNat) 0#32).toNat = x.e := by
          have hg := List.getElem?_eq_getElem hpl
          have hn := hct.node p.toNat _ hg
          unfold cwd at hn
          rw [Nat.add_zero] at hn
          rw [hg, hn]
          exact ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩
        refine wpS_rd (v := x.ws.getD (4 * p.toNat) 0#32) (by
          rw [show 4 * p.toNat = 16 * p.toNat / 4 by lia]
          exact X86WP.Heap.MemRd.of_words32_in (a := s.regs.r14.toBitVec + 277872640#64) (vs := x.ws) (by xent) ho (by lia) (by lia)) (fun hr => ?_)
        have hdi32 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = x.e := by rw [BitVec.toNat_setWidth, hrdi]; exact Nat.mod_eq_of_lt he32
        xrun hk
        ·
          xcut .num
          · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, i, T, hv⟩
          · exact cells_mem h14 h15 hm
        ·
          have he : x.ws.getD (4 * p.toNat) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec := by with_reducible assumption
          have hq := hpe.mpr (by rw [he]; exact hdi32)
          xend
          exact out_some (q := p.toNat) hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) (by
            show (BitVec.setWidth 64 p).toNat = p.toNat
            rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p.isLt (by decide))) (by lia) (Part.here hok.wf hv hq) (cells_back hsp h14 h15 hm)
    · rename_i hne; rw [ht2] at hne; exact absurd hne (by decide)
  ·
    have ht2 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) ≠ 2#8 := fun h => hf (by
      have := htag.mp h
      cases v <;> simp only [tagOf] at this <;> first | lia | exact ⟨_, _, rfl⟩)
    xstep 4
    · rename_i he; exact absurd he ht2
    · xstep 4
      rw [slot_reg hrdi he32, show BitVec.ofNat 64 (16 * slotOf x.e) - 1048576#64 = offP x.e from rfl]
      have o0 := slot_off0 s.regs.r14.toBitVec x.e
      have o4 := slot_off4 s.regs.r14.toBitVec x.e
      have o8 := slot_off8 s.regs.r14.toBitVec x.e
      have hil := slotOf_lt x.e
      have hTl : x.tab.length = 131072 := K.tab.tab.lenT
      have hSl : x.sers.length = 65536 := K.tab.tab.lenS
      generalize hi : slotOf x.e = i at o0 o4 o8 hil
      generalize hA : offP x.e = A at o0 o4 o8 ⊢
      have r0 : RdOK (s.regs.r14.toBitVec + A + 56098816#64) 4 := RdOK.within_wr hw16 (by rw [o0]; lia)
      have r4 : RdOK (s.regs.r14.toBitVec + A + 56098820#64) 2 := RdOK.within_wr hw16 (by rw [o4]; lia)
      have r8 : RdOK (s.regs.r14.toBitVec + A + 56098824#64) 8 := RdOK.within_wr hw16 (by rw [o8]; lia)
      have hT : PlaceTab x.st x.opened x.ser x.sers x.tab := K.tab.tab
      have hnf : ∀ i T, x.st.viewE? x.e ≠ some (.fvar i T) := fun i T h => hf ⟨i, T, by rw [hv] at h; exact Option.some.inj h⟩
      have he0 : 0 < x.e := ConLecheX86.Link.viewE_pos hok.wf hv
      have hd0 : (s.regs.r14.toBitVec + A + 56098816#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8 = 2 * i := by rw [o0]; lia
      have hd4 : (s.regs.r14.toBitVec + A + 56098820#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8 = 2 * i := by rw [o4]; lia
      have hm4 : (s.regs.r14.toBitVec + A + 56098820#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat % 8 = 4 := by rw [o4]; lia
      have hd8 : (s.regs.r14.toBitVec + A + 56098824#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8 = 2 * i + 1 := by rw [o8]; lia
      have hax : BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = BitVec.setWidth 64 (x.img.us.getD x.e 0#32) := by rw [hrdi]
      xstep 3
      ·
        xcut (.miss (offP x.e) (PlaceArgs.res0 x))
        · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, by show A = _; rw [← hA], Or.inl rfl, hax, hnf⟩
        · exact cells_mem h14 h15 hm
      ·
        xcut .over
        · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, by show A = _; rw [← hA], hax, hnf⟩
        · exact cells_mem h14 h15 hm
      ·
        have hkey : BitVec.setWidth 32 (x.tab.getD ((s.regs.r14.toBitVec + A + 56098816#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64) = BitVec.setWidth 32 s.regs.rdi.toBitVec := by
          rename_i h1 h2
          rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at h1 h2
          exact BitVec.eq_of_toNat_eq (by lia)
        rw [hd0] at hkey
        have hk1 : pKey x.tab i = x.e := by
          have h := congrArg BitVec.toNat hkey
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdi, Nat.mod_eq_of_lt he32] at h
          exact h
        obtain ⟨hpq, hn0, -⟩ := hT.slot i hil (by rw [hk1]; lia)
        xstep 1
        have hQn : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.tab.getD ((s.regs.r14.toBitVec + A + 56098820#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64 >>>
            (8 * ((s.regs.r14.toBitVec + A + 56098820#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat % 8)))))).toNat = pPlc x.tab i := by
          rw [hd4, hm4]
          have := (x.tab.getD (2 * i) 0#64).isLt
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pPlc]
          lia
        obtain ⟨Q, hQ⟩ : ∃ Q, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.tab.getD ((s.regs.r14.toBitVec + A + 56098820#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64 >>>
            (8 * ((s.regs.r14.toBitVec + A + 56098820#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat % 8))))) = Q := ⟨_, rfl⟩
        rw [hQ] at hQn ⊢
        clear hQ
        have hso := ser_off s.regs.r14.toBitVec Q (by rw [hQn]; exact hpq)
        have rs : RdOK (s.regs.r14.toBitVec + Q * 8#64 + 54525952#64) 8 := RdOK.within_wr hw8 (by rw [hso, hQn]; lia)
        xrun hk
        ·
          have hnn : x.sers.getD ((s.regs.r14.toBitVec + Q * 8#64 + 54525952#64 - (s.regs.r14.toBitVec + 54525952#64)).toNat / 8) 0#64 =
              x.tab.getD ((s.regs.r14.toBitVec + A + 56098824#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64 := by with_reducible assumption
          rw [hso, hQn, hd8, show 8 * pPlc x.tab i / 8 = pPlc x.tab i by lia] at hnn
          xend
          refine out_some (q := pPlc x.tab i) hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) hQn hpq (fun hq => ?_) (cells_back hsp h14 h15 hm)
          have := hT.claim i hil (by rw [hk1]; lia) hq (congrArg BitVec.toNat hnn)
          rw [hk1] at this
          exact this
        ·
          xcut (.miss (offP x.e) (PlaceArgs.res0 x))
          · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, by show A = _; rw [← hA], Or.inl rfl, hax, hnf⟩
          · exact cells_mem h14 h15 hm

end ConLecheX86.F2.Prove.Ctx.Place
