import ConLecheX86.F2.Prove.Ctx.PlaceCuts
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Walk.AbsGoREntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)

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
  omega

omit [XHost] in
/-- A place's entry, by bytes. -/
theorem ent_off (S : BitVec 64) {p : BitVec 32} (hp : p.toNat < 65536) :
    (S + BitVec.setWidth 64 p <<< 4 + 277872640#64 - (S + 277872640#64)).toNat = 16 * p.toNat := by
  rw [BitVec.add_comm S, BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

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
        PlaceCells s.regs.r14.toBitVec x.first x.left y.ser y.sers y.tab) ∗ R))) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y ∗ R)) := by
  unfold Cells
  rw [← hsp, ← h14, ← h15]
  exact hm

/-- The same memory, as the cuts before the frame have it. -/
theorem cells_mem {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {R : SepProp} {ra : Int64} {s : MachineData} {m : DataMem}
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
        PlaceCells s.regs.r14.toBitVec x.first x.left y.ser y.sers y.tab) ∗ R))) :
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
  obtain ⟨hok, hlive, hfv, hct, hcp, hwS, hrB, hrE, hacc, h14t, h15t, hdit, har, hneed, hhi, hroom⟩ := E
  obtain ⟨hw8, hw16⟩ := hacc
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact h15t
  have hrdi : s.regs.rdi.toBitVec.toNat = x.e := by rw [hdi]; exact hdit
  obtain ⟨-, -, hspan, he32⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have hupos := Node.units_pos (Node.e v)
  replace hspan : @HAdd.hAdd Nat Nat Nat instHAdd x.e (Node.e v).units ≤ x.img.us.length := hspan
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hrdi]; omega
  have hlo : lo.toNat ≤ t.regs.rsp.toBitVec.toNat := har.1
  have hrr := (har.guard (slack := 0) (by omega)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [← hsp] at hrr
  rw [← h15] at hrB
  simp only [Cells, PlaceArgs.res0, CtxCells, PlaceCells]
  rw [← h14] at hrE hw8 hw16 hwS
  rw [← h14, ← h15]
  obtain ⟨⟨res, hh⟩, hfo, -, -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have htl : tagOf (.e v) < 256 := by cases v <;> simp only [tagOf] <;> omega
  have htag := tag8 hh.tag htl 2 (by decide)
  rw [← hrdi] at htag
  by_cases hf : ∃ i T, v = .fvar i T
  ·
    obtain ⟨i, T, rfl⟩ := hf
    have ht2 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := htag.mpr rfl
    have hu6 : x.e + 6 ≤ x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hspan
    have hj5 : s.regs.rdi.toBitVec.toNat + 5 < x.img.us.length := by omega
    have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
    xstep 4
    · have h5 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32 = x.img.us.getD (x.e + 5) 0#32 := by rw [hrdi]
      have h2 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = x.img.us.getD (x.e + 2) 0#32 := by rw [hrdi]
      have htop := hct.top
      have hle := hct.le
      have hwl := hct.len
      have hi32 := ConLecheX86.Prove.Walk.AbsGo.rFvar_idx_lt hok.wf hv
      have hi2 : (x.img.us.getD (x.e + 2) 0#32).toNat = i := by
        have h := u64At_low x.img.us (x.e + 2)
        rw [show u64At x.img.us (x.e + 2) = pack i T from hfo] at h
        simp only [pack, BitVec.toNat_ofNat] at h
        rw [show (0#32 : BitVec 32) = 0 from rfl, ← h]
        omega
      have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
      have hnum : ∀ {b : Bool}, (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).ult 65536#32 = b → (b = true ↔ i < 65536) := by
        intro b h
        rw [h2, BitVec.ult_eq_decide, hi2] at h
        rw [← h, decide_eq_true_eq]
        exact Iff.rfl
      have e0 : ∀ (st : MachineData), st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → Kp x (PlaceArgs.res0 x) t st → st.regs.rax.toBitVec = 0#64 → i < 65536 →
          st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x (PlaceArgs.res0 x) ∗ R)) →
          ctxPlaceP.Out x lo R ra t ⟨st, ra⟩ := fun st h1 h2 h3 h4 h5 =>
        out_some (q := 0) hE h2 (by rw [h1, hsp]) (by rw [h3]; rfl) (by decide) (Part.num hok.wf hv h4 0) h5
      have e1 : ∀ (st : MachineData), st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → Kp x (PlaceArgs.res0 x) t st → st.regs.rax.toBitVec = 4294967295#64 →
          st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x (PlaceArgs.res0 x) ∗ R)) →
          ctxPlaceP.Out x lo R ra t ⟨st, ra⟩ := fun st h1 h2 h3 h5 =>
        out_none hE h2 (by rw [h1, hsp]) (by rw [h3]; rfl) h5
      xrun hk
      ·
        have hpl : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32)).ult x.top = true := by with_reducible assumption
        rw [h5]
        generalize hp : x.img.us.getD (x.e + 5) 0#32 = p at h5
        rw [h5, BitVec.ult_eq_decide, decide_eq_true_eq, htop, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p.isLt (by decide))] at hpl
        have ho := ent_off s.regs.r14.toBitVec (p := p) (by omega)
        have rE : RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 p <<< 4 + 277872640#64) 4 := hrE.within (by rw [ho]; omega)
        have hpe : x.opened[p.toNat]? = some x.e ↔ (x.ws.getD (4 * p.toNat) 0#32).toNat = x.e := by
          have hg := List.getElem?_eq_getElem hpl
          have hn := hct.node p.toNat _ hg
          unfold cwd at hn
          rw [Nat.add_zero] at hn
          rw [hg, hn]
          exact ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩
        refine wpS_rd (v := x.ws.getD (4 * p.toNat) 0#32) (by
          rw [show 4 * p.toNat = 16 * p.toNat / 4 by omega]
          exact X86WP.Heap.MemRd.of_words32_in (a := s.regs.r14.toBitVec + 277872640#64) (vs := x.ws) (by xent) ho (by omega) (by omega)) (fun hr => ?_)
        have hdi32 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = x.e := by rw [BitVec.toNat_setWidth, hrdi]; exact Nat.mod_eq_of_lt he32
        xrun hk
        ·
          have he : x.ws.getD (4 * p.toNat) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec := by with_reducible assumption
          have hq := hpe.mpr (by rw [he]; exact hdi32)
          xend
          exact out_some (q := p.toNat) hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) (by
            show (BitVec.setWidth 64 p).toNat = p.toNat
            rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p.isLt (by decide))) (by omega) (Part.here hok.wf hv hq) (cells_back hsp h14 h15 hm)
        ·
          have hb : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).ult 65536#32 = true := by with_reducible assumption
          have hi := (hnum hb).mp rfl
          xend
          exact e0 _ rfl ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ rfl hi (cells_back hsp h14 h15 hm)
        ·
          xend
          exact e1 _ rfl ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ rfl (cells_back hsp h14 h15 hm)
      ·
        have hb : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).ult 65536#32 = true := by with_reducible assumption
        have hi := (hnum hb).mp rfl
        xend
        exact e0 _ rfl ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ rfl hi (cells_back hsp h14 h15 hm)
      ·
        xend
        exact e1 _ rfl ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ rfl (cells_back hsp h14 h15 hm)
    · rename_i hne; rw [ht2] at hne; exact absurd hne (by decide)
  ·
    have ht2 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) ≠ 2#8 := fun h => hf (by
      have := htag.mp h
      cases v <;> simp only [tagOf] at this <;> first | omega | exact ⟨_, _, rfl⟩)
    xstep 4
    · rename_i he; exact absurd he ht2
    · xstep 4
      rw [slot_reg hrdi he32, show s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * slotOf x.e) = slotAd s.regs.r14.toBitVec x.e from rfl]
      have o0 := slot_off0 s.regs.r14.toBitVec x.e
      have o4 := slot_off4 s.regs.r14.toBitVec x.e
      have o8 := slot_off8 s.regs.r14.toBitVec x.e
      have hil := slotOf_lt x.e
      have hTl : x.tab.length = 131072 := K.tab.lenT
      have hSl : x.sers.length = 65536 := K.tab.lenS
      generalize hi : slotOf x.e = i at o0 o4 o8 hil
      generalize hA : slotAd s.regs.r14.toBitVec x.e = A at o0 o4 o8 ⊢
      have r0 : RdOK (A + 55050240#64) 4 := RdOK.within_wr hw16 (by rw [o0]; omega)
      have r4 : RdOK (A + 55050244#64) 4 := RdOK.within_wr hw16 (by rw [o4]; omega)
      have r8 : RdOK (A + 55050248#64) 8 := RdOK.within_wr hw16 (by rw [o8]; omega)
      have hT : PlaceTab x.st x.opened x.ser x.sers x.tab := K.tab
      have hnf : ∀ i T, x.st.viewE? x.e ≠ some (.fvar i T) := fun i T h => hf ⟨i, T, by rw [hv] at h; exact Option.some.inj h⟩
      have he0 : 0 < x.e := ConLecheX86.Link.viewE_pos hok.wf hv
      have hd0 : (A + 55050240#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8 = 2 * i := by rw [o0]; omega
      have hd4 : (A + 55050244#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8 = 2 * i := by rw [o4]; omega
      have hm4 : (A + 55050244#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat % 8 = 4 := by rw [o4]; omega
      have hd8 : (A + 55050248#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8 = 2 * i + 1 := by rw [o8]; omega
      have hax : BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = BitVec.setWidth 64 (x.img.us.getD x.e 0#32) := by rw [hrdi]
      xstep 3
      ·
        xcut .miss
        · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, by show A = _; rw [← hA, h14], hax, hnf⟩
        · exact cells_mem h14 h15 hm
      ·
        have hkey : BitVec.setWidth 32 (x.tab.getD ((A + 55050240#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64) = BitVec.setWidth 32 s.regs.rdi.toBitVec := by with_reducible assumption
        rw [hd0] at hkey
        have hk1 : pKey x.tab i = x.e := by
          have h := congrArg BitVec.toNat hkey
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdi, Nat.mod_eq_of_lt he32] at h
          exact h
        obtain ⟨hpq, hn0, -⟩ := hT.slot i hil (by rw [hk1]; omega)
        have hQn : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.tab.getD ((A + 55050244#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64 >>>
            (8 * ((A + 55050244#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat % 8))))).toNat = pPlc x.tab i := by
          rw [hd4, hm4]
          have := (x.tab.getD (2 * i) 0#64).isLt
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pPlc]
          omega
        obtain ⟨Q, hQ⟩ : ∃ Q, BitVec.setWidth 64 (BitVec.setWidth 32 (x.tab.getD ((A + 55050244#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64 >>>
            (8 * ((A + 55050244#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat % 8)))) = Q := ⟨_, rfl⟩
        rw [hQ] at hQn ⊢
        clear hQ
        have hso := ser_off s.regs.r14.toBitVec Q (by rw [hQn]; exact hpq)
        have rs : RdOK (s.regs.r14.toBitVec + Q * 8#64 + 54525952#64) 8 := RdOK.within_wr hw8 (by rw [hso, hQn]; omega)
        xrun hk
        ·
          have hnn : x.sers.getD ((s.regs.r14.toBitVec + Q * 8#64 + 54525952#64 - (s.regs.r14.toBitVec + 54525952#64)).toNat / 8) 0#64 =
              x.tab.getD ((A + 55050248#64 - (s.regs.r14.toBitVec + 55050240#64)).toNat / 8) 0#64 := by with_reducible assumption
          rw [hso, hQn, hd8, show 8 * pPlc x.tab i / 8 = pPlc x.tab i by omega] at hnn
          xend
          refine out_some (q := pPlc x.tab i) hE ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) hQn hpq (fun hq => ?_) (cells_back hsp h14 h15 hm)
          have := hT.claim i hil (by rw [hk1]; omega) hq (congrArg BitVec.toNat hnn)
          rw [hk1] at this
          exact this
        ·
          xcut .miss
          · exact ⟨hE, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, by show A = _; rw [← hA, h14], hax, hnf⟩
          · exact cells_mem h14 h15 hm

end ConLecheX86.F2.Prove.Ctx.Place
