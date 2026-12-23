import ConLecheX86.F2.Prove.F7.ProjFieldCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

section
variable [XHost] {V : KView} {n : Nat} {x : KArgs V PA} {t s : MachineData} {q : Pf} {g : St V}

/-- The frame's facts at another state of the machine. -/
theorem PreF.same (h : PreF V n x t q g s) {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (hdf : s'.df = false := by first | rfl | assumption)
    (hk : Kept t s' := by first | assumption | exact ⟨rfl, rfl, rfl, rfl⟩) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl)
    (h12 : s'.regs.r12 = s.regs.r12 := by rfl) : PreF V n x t q g s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  exact ⟨by rw [hrsp]; exact a1, hdf, hk, h14.trans a4, h15.trans a5, by rw [h14]; exact a6, by rw [h15]; exact a7, by rw [h12]; exact a8, by rw [hrsp]; exact a9,
    by rw [hrsp]; exact a10, by rw [hrsp]; exact a11, by rw [hrsp]; exact a12, by rw [hrsp]; exact a13, a14, a15⟩

/-- The access facts at the frame's image. -/
theorem PreF.kacc (h : PreF V n x t q g s) : KAcc V x.S x.B g.xi := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hacc, hG, -⟩ := h
  exact hacc.of_geom hG

omit [XHost] in
theorem zx {r : BitVec 64} {v : Nat} (h : r.toNat = v) (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]; omega

omit [XHost] in
theorem zx32 (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  have := w.isLt
  rw [BitVec.toNat_setWidth]; omega

omit [XHost] in
/-- An argument of the list is live. -/
theorem live_getD {st st' : Store} {L : List Handle} (h : ∀ v ∈ L, LiveE st v) (hX : st.Ext st') {m i : Nat} (hi : i < (L.drop m).length) :
    LiveE st' ((L.drop m).getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact (h _ (List.mem_of_mem_drop (List.getElem_mem hi))).ext hX

/-- The frame's facts behind a call: the model state has gone on. -/
theorem PreF.step (h : PreF V n x t q g s) {σ' : RState} {xi' : KImg V} {φ' : Nat} (hrep : KRep V x.fe xi' σ') (hG : KGeom V g.xi xi')
    (hX : g.σ.store.Ext σ'.store) (hφ : φ' ≤ g.φ) (hpk : KPadsKept g.σ.store σ'.store g.xi.img xi'.img) {s' : MachineData}
    (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (hdf : s'.df = false := by first | rfl | assumption)
    (hk : Kept t s' := by first | assumption | exact ⟨rfl, rfl, rfl, rfl⟩) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl)
    (h12 : s'.regs.r12 = s.regs.r12 := by rfl) : PreF V n x t q { g with σ := σ', xi := xi', φ := φ' } s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ := h.same hrsp hdf hk h14 h15 h12
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Nat.le_trans hφ a15, Nat.le_trans hφ a16, Nat.le_trans hφ a17, hrep, a19,
    a20.trans hG, a21.trans hX, KPadsKept.trans a21 hX a22 hpk, a23⟩

end

section
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle)
  (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- One structure on both sides. -/
theorem r_one (q : Pf) (g : St V) (f : Nat) (wf : Option Handle) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.one q g f wf) := by
  xenter hk
  obtain ⟨hP, hc, hps, hcw, h13, hlw, hM, hf⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP0
  simp only [MemF]
  xrun hk
  ·
    rename_i h0
    xcut (.yes q g)
    · refine ⟨hP.same, hps.1, ?_⟩
      rw [hM, hcw.1 h0]; exact tail_same_yes hf
    · simp only [MemF]; xsep hm
  ·
    rename_i h0 _ hz
    have hne : as.drop q.m ≠ bs.drop q.m := fun e => by rw [hcw.2 e] at h0; exact absurd h0 (by decide)
    have hwn : wf = none := by
      cases wf with
      | none => rfl
      | some w =>
        exfalso
        have hl := hlw w rfl
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
        obtain ⟨-, -, h2, -, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, h13] at this
        simp only [optN, BitVec.toNat_ofNat] at this
        omega
    subst hwn
    xcut (.stuck q g)
    · exact ⟨hP.same, hc, hps, by rw [hM]; exact tail_same_ask hf hne⟩
    · simp only [MemF]; xsep hm
  ·
    rename_i h0 _ hz
    have hne : as.drop q.m ≠ bs.drop q.m := fun e => by rw [hcw.2 e] at h0; exact absurd h0 (by decide)
    cases wf with
    | none =>
      exfalso
      rw [show BitVec.setWidth 32 s.regs.r13.toBitVec = 0#32 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h13]; rfl)] at hz
      exact absurd hz (by decide)
    | some w =>
      have hl := hlw w rfl
      have h32 := hl.lt32 hrep.1.wf
      simp only [Handle] at h32
      xcut (.two q g w w)
      · exact ⟨hP.same, hc, hps, h13, zx h13 h32, hl, hl, by rw [hM]; exact tail_same_two hf hne⟩
      · simp only [MemF]; xsep hm

set_option maxHeartbeats 4000000 in
theorem r_two (q : Pf) (g : St V) (w w' : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.two q g w w') := by
  xenter hk
  obtain ⟨hP, hc, hps, h13, hbx, hl1, hl2, hM⟩ := hpre
  have hdf := hP.2.1
  have hkept := hP.2.2.1
  xrun hk
  xcut (.make q g 0 w w')
  · exact ⟨hP.same, hc, hps, trivial, by have := hc.2.2.1; omega, h13, hbx, hl1, hl2, hM⟩
  · exact hm
  · show 2 ^ 18 + (as.length - q.m - 0) < 2 ^ 19
    have := hc.2.2.2; omega

set_option maxHeartbeats 4000000 in
theorem r_stuck (q : Pf) (g : St V) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.stuck q g) := by
  xenter hk
  obtain ⟨hP, hc, hps, hM⟩ := hpre
  have hdf := hP.2.1
  have hkept := hP.2.2.1
  xrun hk
  xcut (.ask q g 0)
  · exact ⟨hP.same, hc, hps, trivial, by have := hc.2.2.1; omega, hM⟩
  · exact hm
  · show 2 ^ 17 + 2 * (as.length - q.m - 0) + 1 < 2 ^ 18
    have := hc.2.2.2; omega

set_option maxHeartbeats 4000000 in
theorem r_askn (q : Pf) (g : St V) (i : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.askn q g i) := by
  xenter hk
  obtain ⟨hP, hc, hps, hbp, hi, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP0
  have hc4 := hc.2.2.2
  have hbp1 : (s.regs.rbp.toBitVec + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, hbp, BitVec.toNat_ofNat]; omega
  simp only [MemF]
  xrun hk
  ·
    rename_i hlt
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hbp1, BitVec.toNat_ofNat] at hlt
    xcut (.ask q g (i + 1))
    · exact ⟨hP.same, hc, hps, hbp1, by omega, hM⟩
    · simp only [MemF]; xsep hm
    · show 2 ^ 17 + 2 * (as.length - q.m - (i + 1)) + 1 < 2 ^ 17 + 2 * (as.length - q.m - i)
      omega
  ·
    rename_i hlt
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hbp1, BitVec.toNat_ofNat] at hlt
    have hnil : ((as.drop q.m).zip (bs.drop q.m)).drop (i + 1) = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_zip, List.length_drop, List.length_drop, ← hc.2.1]; omega)
    xcut (.yes q g)
    · exact ⟨hP.same, hps.1, by rw [hM, hnil]; exact ask_nil⟩
    · simp only [MemF]; xsep hm
    · show 3 < 2 ^ 17 + 2 * (as.length - q.m - i)
      omega

set_option maxHeartbeats 4000000 in
theorem r_yes (q : Pf) (g : St V) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.yes q g) := by
  xenter hk
  obtain ⟨hP, hl, hM⟩ := hpre
  have hdf := hP.2.1
  have hkept := hP.2.2.1
  xrun hk
  xcut (.ret q g (some true))
  · exact ⟨hP.same, hl, hM, rfl⟩
  · exact hm

set_option maxHeartbeats 4000000 in
theorem r_old (q : Pf) (g : St V) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.old q g) := by
  xenter hk
  obtain ⟨hP, hl, hM⟩ := hpre
  have hdf := hP.2.1
  have hkept := hP.2.2.1
  xrun hk
  xcut (.ret q g none)
  · exact ⟨hP.same, hl, hM, rfl⟩
  · exact hm

set_option maxHeartbeats 4000000 in
/-- The frame given back. -/
theorem r_ret (q : Pf) (g : St V) (v : Option Bool) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.ret q g v) := by
  xenter hk
  obtain ⟨hP, hl, hM, hres⟩ := hpre
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP
  have htl := t.regs.rsp.toBitVec.isLt
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 216#64 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hsl : cStackSlack = 1048576 := rfl
  have hmem' : ∀ m, m ⊨ MemF V x R ra t g (as.length - q.m) s.regs.rsp.toBitVec →
      m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ emp ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    intro m h
    rw [ht]; exact frame_back V (by omega) (by omega) hl h
  simp only [MemF]
  xrun hk
  xend
  exact rmC.out_ret V v g.σ g.xi g.φ (by rw [ht]; show s.regs.rsp.toBitVec + 224#64 = _; bv_omega) hdf ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hkept
    ⟨hM, hres, hrep, hG, hX, hφx, hpk⟩ (hmem' _ hm)

set_option maxHeartbeats 4000000 in
/-- One pair: two different nodes are asked. -/
theorem r_ask (hsp : Spines V x ha hb as bs) (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) (q : Pf) (g : St V) (i : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.ask q g i) := by
  xenter hk
  obtain ⟨hP, hc, hps, hbp, hi, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP0
  have hlx : (as.drop q.m).length = as.length - q.m := List.length_drop
  have hly : (bs.drop q.m).length = as.length - q.m := by rw [List.length_drop, ← hc.2.1]
  have hc4 := hc.2.2.2
  have hsl : cStackSlack = 1048576 := rfl
  have hpsl := hps.1
  obtain ⟨hpx, hpy⟩ := hps.2 i (Nat.zero_le _) (by omega)
  rw [zip_drop (by omega) (by omega)] at hM
  have hidx : (s.regs.rbp.toBitVec * 8#64).toNat / 8 = i := by
    rw [BitVec.toNat_mul, hbp, BitVec.toNat_ofNat]; omega
  have hb8 : (s.regs.rbp.toBitVec * 8#64).toNat / 8 < g.ps.length := by omega
  simp only [MemF]
  xrun hk
  ·
    rename_i heq
    rw [hidx, hbp] at heq
    have e : (as.drop q.m).getD i 0 = (bs.drop q.m).getD i 0 := by rw [← hpx, ← hpy, heq]
    rw [e, ask_eq] at hM
    xcut (.askn q g i)
    · exact ⟨hP.same, hc, hps, hbp, hi, hM⟩
    · simp only [MemF]; xsep hm
    · exact Nat.lt_succ_self _
  rename_i hne
  rw [hidx, hbp] at hne ⊢
  have hne' : (as.drop q.m).getD i 0 ≠ (bs.drop q.m).getD i 0 := by
    intro e
    rw [BitVec.eq_of_toNat_eq (hpx.trans (e.trans hpy.symm)), beq_self_eq_true] at hne
    exact absurd hne (by decide)
  have hlX := live_getD hsp.la hX (m := q.m) (i := i) (by omega)
  have hlY := live_getD hsp.lb hX (m := q.m) (i := i) (by omega)
  xcallK hdq with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨(as.drop q.m).getD i 0, (bs.drop q.m).getD i 0, x.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨(zx32 _).trans hpx, (zx32 _).trans hpy, h12, hlX, hlY⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 r σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  have hrx : s1.regs.rax.toBitVec.toNat = r.toNat := hres1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1
  simp only [KAt]
  xrun hk
  ·
    rename_i hz
    have hr : r = false := by
      cases r with
      | false => rfl
      | true =>
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, hrx] at this
        exact absurd this (by decide)
    subst hr
    xcut (.old q { g with σ := σ1, xi := x1, φ := φ1 })
    · exact ⟨hP1.same, hps.1, by rw [hM]; exact ask_no hne' hm1⟩
    · simp only [MemF]; xsep hm
    · show 3 < 2 ^ 17 + 2 * (as.length - q.m - i) + 1
      omega
  ·
    rename_i hz
    have hr : r = true := by
      cases r with
      | true => rfl
      | false =>
        rw [show BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hrx]; rfl)] at hz
        exact absurd hz (by decide)
    subst hr
    xcut (.askn q { g with σ := σ1, xi := x1, φ := φ1 } i)
    · exact ⟨hP1.same, hc, hps, hbp, hi, by rw [hM]; exact ask_yes hne' hm1⟩
    · simp only [MemF]; xsep hm
    · exact Nat.lt_succ_self _

set_option maxHeartbeats 4000000 in
/-- The two applications of a pair, then the two fields' weak head normal forms and their comparison. -/
theorem r_make (hsp : Spines V x ha hb as bs) {na : Nat} (hna : na + 232 ≤ cStackSlack) (hma : (mkAppK V na).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (q : Pf) (g : St V) (i p1 q1 : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.make q g i p1 q1) := by
  xenter hk
  obtain ⟨hP, hc, hps, hbp, hi, h13, hbx, hlp, hlq, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP0
  have hlx : (as.drop q.m).length = as.length - q.m := List.length_drop
  have hly : (bs.drop q.m).length = as.length - q.m := by rw [List.length_drop, ← hc.2.1]
  have hc4 := hc.2.2.2
  have hsl : cStackSlack = 1048576 := rfl
  have hpsl := hps.1
  obtain ⟨hpx, hpy⟩ := hps.2 i (Nat.zero_le _) (by omega)
  rw [zip_drop (by omega) (by omega)] at hM
  have hidx : (s.regs.rbp.toBitVec * 8#64).toNat / 8 = i := by
    rw [BitVec.toNat_mul, hbp, BitVec.toNat_ofNat]; omega
  have hb8 : (s.regs.rbp.toBitVec * 8#64).toNat / 8 < g.ps.length := by omega
  simp only [MemF]
  xrun hk
  rw [hidx]
  have hlX := live_getD hsp.la hX (m := q.m) (i := i) (by omega)
  have hlY := live_getD hsp.lb hX (m := q.m) (i := i) (by omega)
  have hp32 := hlp.lt32 hrep.1.wf
  have hq32 := hlq.lt32 hrep.1.wf
  simp only [Handle] at hp32 hq32
  xcallK hma with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨p1, (as.drop q.m).getD i 0⟩ : HH)) (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx h13 hp32, (zx32 _).trans hpx, hlp, hlX⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 p2 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hr1, hl1⟩ := hres1
  have hr1' : s1.regs.rax.toBitVec.toNat = p2 := hr1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1
  have h132 := hl1.lt32 hrep1.1.wf
  simp only [Handle] at h132
  simp only [KAt]
  xrun hk
  rw [hbp]
  xcallK hma with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨q1, (bs.drop q.m).getD i 0⟩ : HH)) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hbx hq32, (zx32 _).trans hpy, hlq.ext hext1, hlY.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case htop => exact hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP1.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s2 q2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hr2, hl2⟩ := hres2
  have hr2' : s2.regs.rax.toBitVec.toNat = q2 := hr2
  have hP2 := hP1.step hrep2 hgeo2 hext2 hφ2 hpk2
  have h232 := hl2.lt32 hrep2.1.wf
  simp only [Handle] at h232
  rw [two_cons hm1 hm2] at hM
  have hbp1 : (s.regs.rbp.toBitVec + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, hbp, BitVec.toNat_ofNat]; omega
  simp only [KAt]
  xrun hk
  ·
    rename_i hlt
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hbp1, BitVec.toNat_ofNat] at hlt
    xcut (.make q { g with σ := σ2, xi := x2, φ := φ2 } (i + 1) p2 q2)
    · exact ⟨hP2.same, hc, hps, hbp1, by omega, zx hr1' h132, zx hr2' h232, hl1.ext hext2, hl2, hM⟩
    · simp only [MemF]; xsep hm
    · show 2 ^ 18 + (as.length - q.m - (i + 1)) < 2 ^ 18 + (as.length - q.m - i)
      omega
  rename_i hlt _
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hbp1, BitVec.toNat_ofNat] at hlt
  rw [List.drop_eq_nil_of_le (by rw [List.length_zip, hlx, hly]; omega : ((as.drop q.m).zip (bs.drop q.m)).length ≤ i + 1)] at hM
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨p2, false, x.a.d⟩ : HFD)) (frame := F3)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr1' h132, rfl, h12, hl1.ext hext2⟩
  case hrep => exact hrep2
  case hn => exact hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case htop => exact hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP2.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s3 u σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
  obtain ⟨hr3, hl3⟩ := hres3
  have hr3' : s3.regs.rax.toBitVec.toNat = u := hr3
  have hP3 := hP2.step hrep3 hgeo3 hext3 hφ3 hpk3
  have h332 := hl3.lt32 hrep3.1.wf
  simp only [Handle] at h332
  simp only [KAt]
  xrun hk
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next V x x3 σ3 φ3 (⟨q2, false, x.a.d⟩ : HFD)) (frame := F4)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr2' h232, rfl, h12, hl2.ext hext3⟩
  case hrep => exact hrep3
  case hn => exact hP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case htop => exact hP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP3.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s4 u' σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hpk4
  obtain ⟨hr4, hl4⟩ := hres4
  have hr4' : s4.regs.rax.toBitVec.toNat = u' := hr4
  have hP4 := hP3.step hrep4 hgeo4 hext4 hφ4 hpk4
  have h432 := hl4.lt32 hrep4.1.wf
  simp only [Handle] at h432
  have e32 : ∀ {r : BitVec 64} {v : Nat}, r.toNat = v → v < 2 ^ 32 → (BitVec.setWidth 32 r).toNat = v := by
    intro r v h hv; rw [BitVec.toNat_setWidth, h]; omega
  simp only [KAt]
  xrun hk
  ·
    rename_i heq
    have e : u = u' := by
      have := congrArg BitVec.toNat heq
      rwa [e32 hr3' h332, e32 hr4' h432] at this
    subst e
    xcut (.yes q { g with σ := σ4, xi := x4, φ := φ4 })
    · exact ⟨hP4.same, hps.1, by rw [hM]; exact two_nil_eq hm3 hm4⟩
    · simp only [MemF]; xsep hm
    · show 3 < 2 ^ 18 + (as.length - q.m - i)
      omega
  rename_i hne
  have hne' : u ≠ u' := by
    intro e
    rw [BitVec.eq_of_toNat_eq ((e32 hr3' h332).trans (e.trans (e32 hr4' h432).symm)), beq_self_eq_true] at hne
    exact absurd hne (by decide)
  xcallK hdq with (ConLecheX86.F2.Prove.F7.KArgs.next V x x4 σ4 φ4 (⟨u, u', x.a.d⟩ : HHD)) (frame := F5)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr3' h332, zx hr4' h432, h12, hl3.ext hext4, hl4⟩
  case hrep => exact hrep4
  case hn => exact hP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case htop => exact hP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP4.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s5 r σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hpk5
  have hr5 : s5.regs.rax.toBitVec.toNat = r.toNat := hres5
  have hP5 := hP4.step hrep5 hgeo5 hext5 hφ5 hpk5
  simp only [KAt]
  xrun hk
  xcut (.ret q { g with σ := σ5, xi := x5, φ := φ5 } (some r))
  · exact ⟨hP5.same, hps.1, by rw [hM]; exact two_nil_ne hm3 hm4 hne' hm5, by rw [hr5]; cases r <;> rfl⟩
  · simp only [MemF]; xsep hm
  · show 2 < 2 ^ 18 + (as.length - q.m - i)
    omega

end

end ConLecheX86.F2.Prove.F7.ProjField
