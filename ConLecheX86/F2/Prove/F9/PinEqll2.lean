import ConLecheX86.F2.Prove.F9.PinEql2
import ConLecheX86.F2.Prove.F9.PinEqeBase2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (node_of_decodeL node_of_decodeLs pack_lo32)
open ConLecheX86.F2.Prove.F9.PinEq.Eql (setz_val beq_bv beq_n any2 any_absorb ret_mem below8 sub_sub8
  toNat_subk ce_rsp ac_eq not_ult rd_tag2 rd_tag2q rd_lp2 rd_fields2)
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open ConLecheX86.F2.Prove.F9.PinEq.Eqe (p_retX p_exhX)

namespace ConLecheX86.F2.Prove.F9.PinEq.Eqll
open_if_ns ConLecheX86.Prove.F9.PinEq.Eqll ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

/-- The cuts: the entry, and the loop at index `i` with the frame's words as values (`vi` the index, `vr`, `vp` the
two nodes, `vc` the count: kept as values, not as `BitVec.ofNat` of the handles, so that the stepping tactic's
side goals stay cheap). -/
inductive Cut | entry | loop (i : Nat) (vi vr vp vc : BitVec 64)

/-- What the loop keeps: the frame's place (`rsp + 40` is the entry's `rsp`), the call's registers, the
arguments, the two list nodes and how far the elements agree. -/
def LK (x : PArgs (List Level)) (t s : MachineData) (rs ps : List Handle) (i : Nat) (vi vr vp vc : BitVec 64) :
    Prop :=
  vi.toNat = i ∧ vr.toNat = x.r ∧ vp.toNat = x.p ∧ vc.toNat = x.er.length ∧
  s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec ∧ s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧
  Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ eqllC.acc x t ∧ StackArea x.lo s.regs.rsp.toBitVec ∧
  x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat ∧
  X86WP.RdOK s.regs.rsp.toBitVec 48 ∧ X86WP.WrOK s.regs.rsp.toBitVec 48 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ MapOK x.st x.hs x.lw x.aP x.oR x.lp x.lr x.np x.nr ∧
  x.st.decodeLs x.r = some x.er ∧ x.st.decodeLs x.p = some x.ep ∧ x.lo.toNat + 48 ≤ x.lim.toNat ∧
  x.st.viewLs? x.r = some rs ∧ x.st.viewLs? x.p = some ps ∧ x.er.length = x.ep.length ∧ i ≤ x.er.length ∧
  ∀ j (h1 : j < x.er.length) (h2 : j < x.ep.length), j < i → x.er[j] = Level.subst x.np (x.nr.map .param) x.ep[j]

/-- The loop's memory: the entry's return cell, the frame, the cells of the call with the stack area below the
frame. -/
def LM (x : PArgs (List Level)) (R : SepProp) (ra : Int64) (vi vr vp vc : BitVec 64) (r0 : BitVec 64) : SepProp :=
  ((r0 + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r0 + 32#64) ↦₆₄ x.M) ∗
    ((r0 + 24#64) ↦₆₄ vc) ∗ ((r0 + 16#64) ↦₆₄ vi) ∗
    ((r0 + 8#64) ↦₆₄ vp) ∗ (r0 ↦₆₄ vr) ∗ (PCells x r0 ∗ R)

def cuts (x : PArgs (List Level)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pin_eqll"
    | .loop .. => "pin_eqll__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ eqllC.args x s ∧ eqllC.acc x s ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop i vi vr vp vc => fun s => ∃ rs ps, LK x t s rs ps i vi vr vp vc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (eqllC.pre x t.noMem ∗ R))
    | .loop _ vi vr vp vc => fun s => SepProp.Satisfies (LM x R ra vi vr vp vc s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop i .. => fun _ => x.er.length + 1 - i

omit [XHost] in
theorem lm_def (x : PArgs (List Level)) (R : SepProp) (ra : Int64) (vi vr vp vc : BitVec 64) (r0 : BitVec 64) :
    LM x R ra vi vr vp vc r0 = (((r0 + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r0 + 32#64) ↦₆₄ x.M) ∗
      ((r0 + 24#64) ↦₆₄ vc) ∗ ((r0 + 16#64) ↦₆₄ vi) ∗
      ((r0 + 8#64) ↦₆₄ vp) ∗ (r0 ↦₆₄ vr) ∗ (PCells x r0 ∗ R)) := rfl

omit [XHost] in
/-- The five 8-byte frames below `T` cut from the stack area. -/
theorem frame_split5 {lo T : BitVec 64} (h : lo.toNat + 40 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
        memRegion lo ((T - 40#64).toNat - lo.toNat) := by
  rw [below8 (by lia), below8 (T := T - 8#64) (by rw [toNat_subk (a := 8) (by lia)]; lia),
    sub_sub8 (a := 8) (b := 16) rfl (by decide) (by lia),
    below8 (T := T - 16#64) (by rw [toNat_subk (a := 16) (by lia)]; lia),
    sub_sub8 (a := 16) (b := 24) rfl (by decide) (by lia),
    below8 (T := T - 24#64) (by rw [toNat_subk (a := 24) (by lia)]; lia),
    sub_sub8 (a := 24) (b := 32) rfl (by decide) (by lia),
    below8 (T := T - 32#64) (by rw [toNat_subk (a := 32) (by lia)]; lia),
    sub_sub8 (a := 32) (b := 40) rfl (by decide) (by lia)]

omit [XHost] in
theorem sub40_add {T : BitVec 64} :
    T - 40#64 + 40#64 = T ∧ T - 40#64 + 32#64 = T - 8#64 ∧ T - 40#64 + 24#64 = T - 16#64 ∧
      T - 40#64 + 16#64 = T - 24#64 ∧ T - 40#64 + 8#64 = T - 32#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The frame given back: the return cell and the five frame cells above `r0`, with the cells of the call and
the stack area below `r0`, are the cells with the stack area up to the entry's `rsp = r0 + 40`. -/
theorem join5 {lo r0 ra v1 v2 v3 v4 v5 : BitVec 64} {A1 A2 A3 A4 A5 A6 A7 R : SepProp}
    (hT : lo.toNat + 40 ≤ (r0 + 40#64).toNat) (hr : r0.toNat + 40 = (r0 + 40#64).toNat) :
    ((r0 + 40#64) ↦₆₄ ra) ∗ ((r0 + 32#64) ↦₆₄ v1) ∗ ((r0 + 24#64) ↦₆₄ v2) ∗ ((r0 + 16#64) ↦₆₄ v3) ∗
      ((r0 + 8#64) ↦₆₄ v4) ∗ (r0 ↦₆₄ v5) ∗
      ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ memRegion lo (r0.toNat - lo.toNat)) ∗ R) ⊢
    ((r0 + 40#64) ↦₆₄ ra) ∗ ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗
      memRegion lo ((r0 + 40#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame_split5 hT]
  obtain ⟨e1, e2, e3, e4, e5⟩ := sub40_add (T := r0 + 40#64)
  have e0 : r0 + 40#64 - 40#64 = r0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2' : r0 + 40#64 - 8#64 = r0 + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3' : r0 + 40#64 - 16#64 = r0 + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4' : r0 + 40#64 - 24#64 = r0 + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5' : r0 + 40#64 - 32#64 = r0 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, e2', e3', e4', e5']
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono
      (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono
        (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))))) ?_
  xent

omit [XHost] in
/-- A level-list node lies in the arena units (`2 (2 + (n + 1) / 2)` of them for `n` handles), the arena has at
most `2 ^ 32` units; in `Nat`. -/
theorem live_ls {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {hs : List Handle} (hv : st.node? h = some (.ls hs)) :
    2 ≤ h ∧ h + 2 * (2 + (hs.length + 1) / 2) ≤ us.length ∧ us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 := har.len
  have h6 : ent.node.units = 2 * (2 + (hs.length + 1) / 2) := by rw [hev]; rfl
  rw [h6] at h1
  simp only [Handle] at *
  lia

omit [XHost] in
/-- The `i`-th handle of a level-list node, read by a 32-bit load at byte `off = 4 h + 16 + 4 i` of the arena
(unit `h + 4 + i`), zero-extended. -/
theorem ls_unit {us : List (BitVec 32)} {h i off c : Nat} (hoff : off = 4 * h + 16 + 4 * i)
    (hc : (us.getD (h + 4 + i) 0).toNat = c) :
    (BitVec.setWidth 64 (us.getD (off / 4) 0#32)).toNat = c := by
  have e1 : off / 4 = h + 4 + i := by lia
  have hl := (us.getD (h + 4 + i) 0).isLt
  rw [e1, BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hc]
  rw [hc] at hl
  exact Nat.mod_eq_of_lt (by lia)

omit [XHost] in
theorem add40_sub {T : BitVec 64} :
    T + 40#64 - 40#64 = T ∧ T + 40#64 - 8#64 = T + 32#64 ∧ T + 40#64 - 16#64 = T + 24#64 ∧
      T + 40#64 - 24#64 = T + 16#64 ∧ T + 40#64 - 32#64 = T + 8#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem add48 {T : BitVec 64} : T + 48#64 = T + 40#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The byte offset of the `i`-th handle of the node at `h`, from the arena's base (`h` counts 4-byte units). -/
theorem off_eq {B v w : BitVec 64} {h i : Nat} (hv : v.toNat = h) (hw : w.toNat = i) (hh : h < 2 ^ 32)
    (hi : i < 2 ^ 34) : (B + v * 4#64 + w * 4#64 + 16#64 - B).toNat = 4 * h + 16 + 4 * i := by
  have e : B + v * 4#64 + w * 4#64 + 16#64 - B = v * 4#64 + w * 4#64 + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, hv, hw]
  simp only [BitVec.toNat_ofNat]; lia

theorem cblx_pre (x : PArgs Level) (t : MachineData) : (exh eqlC).pre x t = PCells x t.regs.rsp.toBitVec := rfl
theorem cblx_post (x : PArgs Level) (t s : MachineData) :
    (exh eqlC).post x t s = PCells x t.regs.rsp.toBitVec := rfl

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : PArgs (List Level)) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region ((exh eqllC).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, hal, ⟨hS, hB, hM, hdi, hsi, hwf, har, hmap, hdr, hdp, hlim⟩,
    ⟨haW, haH, haL, haLim, haM, harea⟩, hrS⟩ := hpre
  obtain ⟨rs, hvr, hnr⟩ := node_of_decodeLs hdr
  obtain ⟨ps, hvp, hnp⟩ := node_of_decodeLs hdp
  obtain ⟨-, hlr, hW⟩ := live_ls hwf har hnr
  obtain ⟨-, hlp, -⟩ := live_ls hwf har hnp
  try delta Handle at hlr hlp
  have hrw : s.regs.rdi.toBitVec.toNat < x.us.length := by homega
  have hpw : s.regs.rsi.toBitVec.toNat < x.us.length := by homega
  have hrw1 : s.regs.rdi.toBitVec.toNat + 1 < x.us.length := by homega
  have hpw1 : s.regs.rsi.toBitVec.toNat + 1 < x.us.length := by homega
  have hrw3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by homega
  have hpw3 : s.regs.rsi.toBitVec.toNat + 3 < x.us.length := by homega
  have hr32 : x.r < 2 ^ 32 := by homega
  have hp32 : x.p < 2 ^ 32 := by homega
  simp only [pinC_pre, pcells_def]
  rw [← hS, ← hB, ← hM]
  rw [← hS] at haH haLim
  rw [← hB] at haW
  rw [← hM] at haM
  have hFr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = BitVec.ofNat 64 rs.length ∧
      ∀ i (hi : i < rs.length), (x.us.getD (x.r + 4 + i) 0).toNat = rs[i] :=
    rd_fields2 har hnr
  have hFp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = BitVec.ofNat 64 ps.length ∧
      ∀ i (hi : i < ps.length), (x.us.getD (x.p + 4 + i) 0).toNat = ps[i] :=
    rd_fields2 har hnp
  obtain ⟨hl1, hl2, -, -, hiff⟩ := sls_elems x.np (x.nr.map .param) hdr hdp hvr hvp
  have hrs32 : rs.length < 2 ^ 34 := by lia
  have hps32 : ps.length < 2 ^ 34 := by lia
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.us) (by xent) haW (fun hU => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.r15.toBitVec + s.regs.rsi.toBitVec * 4#64) (w := .W64)
    (v := ConLecheX86.Prove.Store.u64At x.us s.regs.rsi.toBitVec.toNat)
    (ConLecheX86.Prove.Store.MemRd.of_words32_ix0_u64U rfl rfl (by xent) hpw1) (fun rd0 => ?_)
  have ra0 : X86WP.RdOK (s.regs.r15.toBitVec + s.regs.rsi.toBitVec * 4#64) 8 := ConLecheX86.F2.Store.Given.acc_unit0 8 haW (by lia) (by lia)
  obtain ⟨rd1, ra1⟩ := hU.tag s.regs.rdi.toBitVec hrw
  obtain ⟨rd2, ra2⟩ := hU.pair s.regs.rdi.toBitVec 8 2 rfl hrw3
  obtain ⟨rd3, ra3⟩ := hU.pair s.regs.rsi.toBitVec 8 2 rfl hpw3
  xrun hk
  ·
    xend
    exact p_exhX (dec := Store.decodeLs) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any2 hm)
  ·
    rename_i _ _ hnlp _
    rw [hsi] at hnlp
    have hplp := (rd_lp2 har hnp).1 hnlp
    xend
    refine p_retX (dec := Store.decodeLs) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun
      rfl ?_ (ret_mem ?_)
    · rw [setz_val, beq_bv hdi hsi, ite_pinEqLs hdr]
      simp only [subLs_def, sls_cut hwf.toWF _ _ hdr hdp hplp, decide_eq_true_eq]
    · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm
  ·
    rename_i hult _ hplp heqt hcnt
    have hge : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by have := not_ult hult; lia
    obtain ⟨hfR, hfW⟩ := harea.guard (slack := 48) hge
    have hT40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
    rw [← hsp, frame_split5 hT40]
    xstep 5
    have hcnt' : rs.length = ps.length := by
      rw [hdi, hsi, hFr.1, hFp.1] at hcnt
      have := congrArg BitVec.toNat hcnt
      simp only [BitVec.toNat_ofNat] at this
      lia
    xrun hk
    xcut (.loop 0 0#64 s.regs.rdi.toBitVec s.regs.rsi.toBitVec
      (ConLecheX86.Prove.Store.u64At x.us (s.regs.rdi.toBitVec.toNat + 2)))
    · refine ⟨rs, ps, rfl, hdi, hsi, ?_, ?_, ?_, hsaved, hdf, hkept, hun, ?_, ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim,
        hM ▸ haM, hsp ▸ harea⟩, ?_, ?_, ?_, ?_, hS, hB, hwf, har, hmap, hdr, hdp, hlim, hvr, hvp, by lia,
        Nat.zero_le _, fun j _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
      · rw [hdi, hFr.1, BitVec.toNat_ofNat]; lia
      · show s.regs.rsp.toBitVec - 40#64 + 40#64 = _
        rw [sub40_add.1, hsp]
      · show (s.regs.rsp.toBitVec - 40#64).toNat + 40 = _
        rw [toNat_subk (a := 40) (by lia), ← hsp]; lia
      · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
        rw [toNat_subk (a := 40) (by lia)]; lia
      · show StackArea x.lo (s.regs.rsp.toBitVec - 40#64)
        exact harea.below (n := 40) (by lia)
      · show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
        rw [toNat_subk (a := 40) (by lia)]; lia
      · exact (harea.guard (slack := 40) (by lia)).1
      · exact (harea.guard (slack := 40) (by lia)).2
    · rw [lm_def, pcells_def]
      obtain ⟨e1, e2, e3, e4, e5⟩ := sub40_add (T := s.regs.rsp.toBitVec)
      rw [e1, e2, e3, e4, e5, ← hS, ← hB, ← hM]
      exact SepProp.Satisfies.mono (by xent) hm
    · lia
  ·
    rename_i _ _ _ htag _
    rw [hsi, hdi, rd_tag2 har hnr, rd_tag2q har hnp] at htag
    have e1 : tagOf (.ls rs) = 21 := rfl
    have e2 : tagOf (.ls ps) = 21 := rfl
    rw [e1, e2] at htag; simp at htag
  ·
    rename_i _ _ _ _ hcnt _
    rw [hdi, hsi, hFr.1, hFp.1] at hcnt
    have hne : ¬ x.er = x.ep.map (Level.subst x.np (x.nr.map .param)) := by
      intro h
      have h1 := (hiff.1 h).1
      have e : rs.length = ps.length := by lia
      rw [e] at hcnt; simp at hcnt
    xend
    refine p_retX (dec := Store.decodeLs) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun
      rfl ?_ (ret_mem ?_)
    · rw [ite_pinEqLs hdr]; simp only [subLs_def, hne, ite_false]
    · rw [hsp] at hm; simp only [pcells_def]; rw [← hS, ← hB, ← hM]; exact hm

set_option maxHeartbeats 6000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (hl : (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql"))
    (x : PArgs (List Level)) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (vi vr vp vc : BitVec 64) :
    (cuts x R ra t).Region ((exh eqllC).Outcome 0 x R ra t) (.loop i vi vr vp vc) := by
  xenter hk
  obtain ⟨rs, ps, hvi, hvrv, hvpv, hvc, hT, hTn, hsaved, hdf, hkept, hun, hal, ⟨haW, haH, haL, haLim, haM, harea0⟩, harea, hlo8, hfR, hfW,
    hS, hB, hwf, har, hmap, hdr, hdp, hlim, hvr, hvp, hlen, hile, hagree⟩ := hpre
  obtain ⟨rs', hvr', hnr⟩ := node_of_decodeLs hdr
  obtain ⟨ps', hvp', hnp⟩ := node_of_decodeLs hdp
  rw [hvr] at hvr'; obtain rfl := Option.some.inj hvr'
  rw [hvp] at hvp'; obtain rfl := Option.some.inj hvp'
  obtain ⟨-, hlr, hW⟩ := live_ls hwf har hnr
  obtain ⟨-, hlp, -⟩ := live_ls hwf har hnp
  try delta Handle at hlr hlp
  have hr32 : x.r < 2 ^ 32 := by homega
  have hp32 : x.p < 2 ^ 32 := by homega
  have hFr : ConLecheX86.Prove.Store.u64At x.us (x.r + 2) = BitVec.ofNat 64 rs.length ∧
      ∀ i (hi : i < rs.length), (x.us.getD (x.r + 4 + i) 0).toNat = rs[i] :=
    rd_fields2 har hnr
  have hFp : ConLecheX86.Prove.Store.u64At x.us (x.p + 2) = BitVec.ofNat 64 ps.length ∧
      ∀ i (hi : i < ps.length), (x.us.getD (x.p + 4 + i) 0).toNat = ps[i] :=
    rd_fields2 har hnp
  obtain ⟨hl1, hl2, hgr, hgp, hiff⟩ := sls_elems x.np (x.nr.map .param) hdr hdp hvr hvp
  have hrs34 : rs.length < 2 ^ 34 := by lia
  rw [lm_def, pcells_def, ← hS, ← hB]
  rw [← hS] at haH haLim
  rw [← hB] at haW
  have hi34 : i < 2 ^ 34 := by lia
  by_cases hie : vi = vc
  ·
    subst hie
    have hie' : i = x.er.length := by lia
    have hyes : x.er = x.ep.map (Level.subst x.np (x.nr.map .param)) :=
      hiff.2 ⟨hlen, fun j h1 h2 => hagree j h1 h2 (by lia)⟩
    xstep 4
    ·
      xrun hk
      xend
      refine p_retX (dec := Store.decodeLs) (by show s.regs.rsp.toBitVec + 48#64 = _; rw [← hT]; exact add48) hdf hsaved
        hkept hun rfl ?_ (ret_mem ?_)
      · rw [ite_pinEqLs hdr, ite_cond_eq_true _ _ (eq_true (show x.er = subLs x.np x.nr x.ep from hyes))]
      · rw [← hT]; simp only [pcells_def]; rw [← hS, ← hB]
        exact SepProp.Satisfies.mono (join5 (by rw [hT, ← hTn]; lia) (by rw [hT, ← hTn])) hm
    ·
      rename_i hne; simp at hne
  ·
    have hilt : i < x.er.length := by
      have : vi.toNat ≠ vc.toNat := fun h => hie (BitVec.eq_of_toNat_eq h)
      lia
    have hir : i < rs.length := by lia
    have hip : i < ps.length := by lia
    xstep 4
    ·
      rename_i heq; exact absurd heq hie
    have hrd1 : X86WP.RdOK (s.regs.r15.toBitVec + vr * 4#64 + vi * 4#64 + 16#64) 4 := by
      refine haW.within ?_
      have e : s.regs.r15.toBitVec + vr * 4#64 + vi * 4#64 + 16#64 - s.regs.r15.toBitVec =
          vr * 4#64 + vi * 4#64 + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
      simp only [BitVec.toNat_ofNat]; lia
    have hrd2 : X86WP.RdOK (s.regs.r15.toBitVec + vp * 4#64 + vi * 4#64 + 16#64) 4 := by
      refine haW.within ?_
      have e : s.regs.r15.toBitVec + vp * 4#64 + vi * 4#64 + 16#64 - s.regs.r15.toBitVec =
          vp * 4#64 + vi * 4#64 + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
      simp only [BitVec.toNat_ofNat]; lia
    have hipe : i < x.ep.length := by lia
    have hoffr := off_eq (B := s.regs.r15.toBitVec) hvrv hvi hr32 hi34
    have hoffp := off_eq (B := s.regs.r15.toBitVec) hvpv hvi hp32 hi34
    have hgp' := hgp i hip hipe
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.r15.toBitVec + vr * 4#64 + vi * 4#64 + 16#64) (w := .W32)
      (v := x.us.getD ((s.regs.r15.toBitVec + vr * 4#64 + vi * 4#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4) 0#32)
      (X86WP.Heap.MemRd.of_words32_in (a := s.regs.r15.toBitVec) (vs := x.us) (by xent) rfl (by rw [hoffr]; lia)
        (by rw [hoffr]; homega)) (fun rd1 => ?_)
    refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.r15.toBitVec + vp * 4#64 + vi * 4#64 + 16#64) (w := .W32)
      (v := x.us.getD ((s.regs.r15.toBitVec + vp * 4#64 + vi * 4#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4) 0#32)
      (X86WP.Heap.MemRd.of_words32_in (a := s.regs.r15.toBitVec) (vs := x.us) (by xent) rfl (by rw [hoffp]; lia)
        (by rw [hoffp]; homega)) (fun rd2 => ?_)
    xrun hk
    rw [below8 hlo8]
    xcallHe hl with (x.re rs[i] ps[i] (x.er[i]'hilt) (x.ep[i]'hipe)) (frame := F)
    case hd => lia
    case hmem =>
      have e8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [cblx_pre, pcells_re]; simp only [pcells_def]
      rw [ce_rsp, X86WP.get64_rsp]
      dsimp only
      rw [e8, memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hS, hB, rfl, ?_, ?_, hwf, har, hmap, hgr i hir hilt, hgp'.1, hlim⟩
      · rw [hoffr]
        exact ls_unit rfl (hFr.2 i hir)
      · rw [hoffp]
        exact ls_unit rfl (hFp.2 i hip)
    case hacc =>
      refine ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, haM, ?_⟩
      rw [ce_rsp]
      show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
      exact harea.below (n := 8) hlo8
    case hstk =>
      rw [X86WP.get64_rsp]
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact (harea.below (n := 8) hlo8).guard (slack := 0) (by rw [toNat_subk (by lia)]; lia)
    case hend =>
      intro ra' a' s'' hend hm'
      refine X86WP.Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend.1
        (hsaved.2.2.2.2.1) (hsaved.2.2.2.2.2) hkept, hend.2⟩, ?_⟩))
      exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))
    case hret =>
      intro s'' hres
      have hr1 : s''.regs.rax.toBitVec =
          if x.st.pinEqL rs[i] (subL x.np x.nr (x.ep[i]'hipe)) then 1#64 else 0#64 := hres.1
      have hr10 : s''.regs.r10 = s.regs.r10 := hres.2.1
      have hr11 : s''.regs.r11 = s.regs.r11 := hres.2.2
      rw [ite_pinEqL (hgr i hir hilt)] at hr1
      have e8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [cblx_post, pcells_re]; simp only [pcells_def]
      rw [ce_rsp, X86WP.get64_rsp, ac_eq]
      dsimp only
      rw [e8, memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS]
      xrun hk
      ·
        rename_i hnz
        have h1i : x.er[i]'hilt = subL x.np x.nr (x.ep[i]'hipe) := by
          by_cases hn : x.er[i]'hilt = subL x.np x.nr (x.ep[i]'hipe)
          · exact hn
          · rw [if_neg hn] at hr1; rw [hr1] at hnz; exact absurd hnz (by decide)
        xcut (.loop (i + 1) (vi + 1#64) vr vp vc)
        · refine ⟨rs, ps, ?_, hvrv, hvpv, hvc, hT, hTn, hsaved, rfl, hkept, ⟨hr10.trans hun.1, hr11.trans hun.2⟩,
            hal, ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, haM, harea0⟩, harea, hlo8, hfR, hfW, hS, hB, hwf, har, hmap,
            hdr, hdp, hlim, hvr, hvp, hlen, by lia, ?_⟩
          · show (vi + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, hvi, BitVec.toNat_ofNat]; lia
          · intro j h1 h2 hj
            rcases Nat.lt_or_ge j i with hji | hji
            · exact hagree j h1 h2 hji
            · obtain rfl : j = i := by lia
              exact h1i
        · rw [lm_def, pcells_def, ← hS, ← hB, below8 hlo8]
          exact SepProp.Satisfies.mono (by xent) hm
        · lia
      ·
        rename_i hz
        have h1 : ¬ x.er[i]'hilt = subL x.np x.nr (x.ep[i]'hipe) := by
          intro hy
          rw [if_pos hy] at hr1; rw [hr1] at hz; exact absurd hz (by decide)
        have hne : ¬ x.er = x.ep.map (Level.subst x.np (x.nr.map .param)) :=
          fun h => h1 ((hiff.1 h).2 i hilt hipe)
        xend
        refine p_retX (dec := Store.decodeLs) (by show s.regs.rsp.toBitVec + 48#64 = _; rw [← hT]; exact add48) rfl
          hsaved hkept ⟨hr10.trans hun.1, hr11.trans hun.2⟩ hr1 ?_ (ret_mem ?_)
        · rw [ite_pinEqLs hdr]; simp only [subLs_def, h1, hne, ite_false]
        · rw [← hT]; simp only [pcells_def]; rw [← hS, ← hB]
          obtain ⟨e0, e1, e2, e3, e4⟩ := add40_sub (T := s.regs.rsp.toBitVec)
          refine SepProp.Satisfies.mono ?_ hm
          rw [frame_split5 (T := s.regs.rsp.toBitVec + 40#64) (by rw [hT, ← hTn]; lia), e0, e1, e2, e3, e4,
            below8 hlo8]
          xent

/-- **`pin_eqll` meets the X sibling of `eqllC`** on every host that holds the blocks, at every placement `k`,
given that `pin_eql` meets the X sibling of `eqlC` (its callee). -/
theorem pin_eqll_meetsX_code {k : Nat} (hk : XInfixAt code k)
    (hl : (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql")) :
    (exh eqllC).Meets 0 (Kraken.Labels.label! "pin_eqll") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop i vi vr vp vc => r_loop hk hl x R ra t i vi vr vp vc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, hal, hargs, hacc,
      by simpa using hstk.1⟩ hmem

end ConLecheX86.F2.Prove.F9.PinEq.Eqll
