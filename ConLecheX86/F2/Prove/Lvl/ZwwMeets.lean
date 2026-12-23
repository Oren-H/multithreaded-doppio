import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Lvl.ZwwAll
import ConLecheX86.F2.Prove.Lvl.ZwwGo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of tagNe zo_zero zo_succ zo_param zo_max zo_imax inter_nv
  inter_iz_nv inter_iz_iz)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Zww

open ConLecheX86.Prove.Lvl.Zww (hasZ allZ nn_max nn_succ hasZ_zero hasZ_imax hasZ_param hasZ_max allZ_zero allZ_succ
  allZ_imax allZ_param allZ_max hasW allW zeroWhereZero_eq view_of_decodeL)

variable [XHost]

/-! ## `lvl_zww_has` -/

/-- `has`'s loop invariant: the cursor's level is not `never` and gives the same answer. -/
def HasI (x : Args) (lh : Level) : Prop := Level.zeronessOf lh ≠ .never ∧ hasW x.m x.l = hasW x.m lh

theorem has_entry {k : Nat} (hk : XInfixAt hasCode k) (n : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts "lvl_zww_has" "lvl_zww_has__loop" HasP hasR HasI n x R ra t).Region ((walkBelow HasP hasR n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hsi, hst, hP⟩, hun⟩, ⟨hrB, hrS, hsa⟩, hstk⟩ := hpre
  simp only [walkBelow, walkC, Cells]
  rw [← h14, ← h15]
  rw [← h14] at hrS
  xstep 2
  xstep 1
  · xend
    exact w_exh (P := HasP) (r := hasR) (n := n) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    obtain ⟨hwf, har, hdl, hdm, hlim⟩ := hst
    have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by omega)
    rw [← hsp, split24 (by omega)]
    xrun hk
    xcut .loop
    · obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
      unfold LoopRegs
      refine ⟨?_, ?_, h12, h13, h14', h15', hdf, hkept, h14, h15, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hrB,
        h14 ▸ hrS, hsp ▸ hsa, ?_, ?_, ?_, ?_, x.u, x.l, ?_, Nat.le_refl _, hdl, hP.2, rfl⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
        rw [hsp]; bv_omega
      · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        bv_omega
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hr32
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hw32
      · rw [← hsp]; omega
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.v
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (a := s.regs.rsi.toBitVec.toNat % 2 ^ 32) (by omega)]
        exact hsi
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.u
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (a := s.regs.rdi.toBitVec.toNat % 2 ^ 32) (by omega)]
        exact hdi
    · obtain ⟨hbx, hbp, -, -, -, -⟩ := hsaved
      simp only [Cells]
      rw [← hbx, ← hbp, ← h14, ← h15]
      xsep hm
    · have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).isLt
      omega

set_option maxHeartbeats 4000000 in
theorem has_loop {k : Nat} (hk : XInfixAt hasCode k) (n : Nat)
    (hrec : (walkBelow HasP hasR n).Meets 0 (Kraken.Labels.label! "lvl_zww_has")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts "lvl_zww_has" "lvl_zww_has__loop" HasP hasR HasI (n + 1) x R ra t).Region
      ((walkBelow HasP hasR (n + 1)).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hrB, hrS, hsa,
    hr40, hw40, hlo32, hbp, h, lh, hbx, hhu, hdh, hI⟩ := hpre
  simp only [Cells]
  rw [← hS, ← hB]
  rw [← hS] at hrS
  rw [← hB] at hrB
  have hcap := hwf.cap_le
  have hlenc := har.len
  obtain ⟨nm, hnm⟩ := hP.1
  have hdm' : x.st.decodeL x.v = some (.param nm) := hnm ▸ hdm
  have hvlt : x.v < 2 ^ 32 := by
    obtain ⟨_, hvv, -, -⟩ := decodeL_inv hdm'
    have := (lnode hwf har hvv).1
    omega
  rcases lh with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | q
  ·
    have hv := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 16 := hbx ▸ htag
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by omega
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 16 := tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n20 := tagNe hX 20
    xrun hk
    xend
    refine w_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · show (0#64 : BitVec 64) = BitVec.ofNat 64 (hasW x.m x.l).toNat
      rw [hI.2, hnm]; rfl
    · rw [← hS, ← hB]; exact hm
  ·
    exact absurd (nn_succ l1) hI.1
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 18 := hbx ▸ htag
    replace hfo : u64At x.us (h + 2) = pack a b := hfo
    obtain ⟨hanU, hbnU⟩ := kids_units hfo (by omega) (by omega)
    rw [← hbx] at hanU hbnU
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by omega
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 18 := tagXu htag
    have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    have hh : h < 2 ^ 32 := by omega
    have ⟨hn1, hn2⟩ := nn_max hI.1
    have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
      have := hsa.2.1; rw [hsp] at hlo32 this ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlo32 this ⊢; omega
    rw [split8 (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, a, l1, x.v, x.m⟩ : Args) (frame := F)
    case hd => decide
    case hmem =>
      simp only [walkBelow, walkC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← hS, ← hB]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [walkBelow, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hS, hB, (by rw [hanU]; omega), ?_, ⟨hwf, har, hda, hdm, hlim⟩,
        ⟨⟨nm, hnm⟩, hn1⟩⟩, by omega⟩
      simp only [BitVec.toNat_setWidth, hbp]; omega
    case hacc =>
      simp only [walkBelow, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hB ▸ hrB, hS ▸ hrS, ?_⟩
      have h32 := StackArea.below (n := 32) hsa (by omega)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
        at h32
      exact h32
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [walkBelow, walkC, afterCall, MachineData.noMem, hasR] at hres
      simp only [walkBelow, walkC, Cells, sepConj_assoc]
      rw [← hS, ← hB]
      have e2 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = (hasW x.m l1).toNat := by
        rw [hres]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        cases hasW x.m l1 <;> rfl
      have hbn := hbnU
      xrun hk
      ·
        have hc0 : hasW x.m l1 = false := by
          have h1 := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          have h2 := congrArg BitVec.toNat h1
          rw [e2] at h2
          cases e : hasW x.m l1
          · rfl
          · rw [e] at h2; exact absurd h2 (by decide)
        xcut .loop
        · unfold LoopRegs
          refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun,
            hB ▸ hrB, hS ▸ hrS, hsa, hr40, hw40, hlo32, hbp, b, l2, hbn, by omega, hdb, hn2, ?_⟩
          rw [hI.2]
          simp only [hnm, hasW] at hc0 ⊢
          rw [hasZ_max nm hI.1, hc0, Bool.false_or]
        · simp only [Cells, split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
          rw [← hS, ← hB]
          xsep hm
        · rw [hbn, hbx]; exact hb
      ·
        have hc1 : hasW x.m l1 = true := by
          have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          cases e : hasW x.m l1
          · rw [hres, e] at h1; exact absurd h1 (by decide)
          · rfl
        xend
        refine w_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
        · show s'.regs.rax.toBitVec = BitVec.ofNat 64 (hasW x.m x.l).toNat
          rw [hres, hI.2, hc1]
          rw [hnm] at hc1 ⊢
          simp only [hasW] at hc1 ⊢
          rw [hasZ_max nm hI.1, hc1]; rfl
        · simp only [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
          rw [← hS, ← hB]
          xsep hm
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 19 := hbx ▸ htag
    replace hfo : u64At x.us (h + 2) = pack a b := hfo
    obtain ⟨hanU, hbnU⟩ := kids_units hfo (by omega) (by omega)
    rw [← hbx] at hanU hbnU
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by omega
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 19 := tagXu htag
    have n18 := tagNe hX 18; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    xrun hk
    have hh : h < 2 ^ 32 := by omega
    have hbn := hbnU
    xcut .loop
    · unfold LoopRegs
      exact ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hB ▸ hrB,
        hS ▸ hrS, hsa, hr40, hw40, hlo32, hbp, b, l2, hbn, by omega, hdb, hI.1, by rw [hI.2]; rfl⟩
    · simp only [Cells]; rw [← hS, ← hB]; xsep hm
    · rw [hbn, hbx]; exact hb
  ·
    obtain ⟨qa, hv, -, hdq⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := hbx ▸ htag
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by omega
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 20 := tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n16 := tagNe hX 16; have n17 := tagNe hX 17
    xrun hk
    xend
    refine w_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · show (0#64 : BitVec 64).replaceLow (BitVec.ofNat 8 (BitVec.setWidth 32 s.regs.rbp.toBitVec ==
          BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat) = BitVec.ofNat 64 (hasW x.m x.l).toNat
      have hiff : (BitVec.setWidth 32 s.regs.rbp.toBitVec = BitVec.setWidth 32 s.regs.rbx.toBitVec) ↔ q = nm := by
        constructor
        · intro he
          have h1 := congrArg BitVec.toNat he
          simp only [BitVec.toNat_setWidth, hbp, hbx] at h1
          rw [Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt (by omega)] at h1
          rw [h1, hdh] at hdm'
          exact (Level.param.inj (Option.some.inj hdm')).symm ▸ rfl
        · intro hq
          subst hq
          have h1 := decodeL_inj hwf.toWF hdh hdm'
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, hbp, hbx]
          rw [h1]
      have hbeq : (BitVec.setWidth 32 s.regs.rbp.toBitVec == BitVec.setWidth 32 s.regs.rbx.toBitVec) =
          decide (q = nm) := by
        by_cases hq : q = nm
        · rw [decide_eq_true hq]; exact beq_iff_eq.mpr (hiff.mpr hq)
        · rw [decide_eq_false hq]; exact beq_eq_false_iff_ne.mpr (fun he => hq (hiff.mp he))
      rw [hbeq, hI.2, hnm]
      simp only [hasW, hasZ_param]
      cases decide (q = nm) <;> rfl

    · rw [← hS, ← hB]; exact hm

/-- `lvl_zww_has` meets its contract for handles below `n`, by induction on `n`. -/
theorem has_below {k : Nat} (hk : XInfixAt hasCode k) :
    ∀ n, (walkBelow HasP hasR n).Meets 0 (Kraken.Labels.label! "lvl_zww_has")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := has_below hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts "lvl_zww_has" "lvl_zww_has__loop" HasP hasR HasI (n + 1) x R ra t).runs_label
      (fun | .entry => has_entry hk (n + 1) x R ra t | .loop => has_loop hk n hrec x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem has_meets_code {k : Nat} (hk : XInfixAt hasCode k) : hasC.Meets 0 (Kraken.Labels.label! "lvl_zww_has") := by
  intro x R ra t hcall hargs hacc hstk
  exact has_below hk (x.u + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

theorem zwwR_eq {s u : Level} (h : Level.zeronessOf s ≠ .never) :
    (Level.zeroWhereZero s u).toNat = (allW s u).toNat := by
  rw [zeroWhereZero_eq]
  rcases e : Level.zeronessOf s with _ | ps
  · exact absurd e h
  · rfl

omit [XHost] in
/-- A tail jump's state is a call state of the callee with no grant. -/
theorem call0_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- **The tail jump** to `lvl_zww_all(u, s)`: its outcome, entered at the jump state `s2` (the entry's `rsp`,
callee-saved registers and machine constants), is `lvl_zero_where_zero`'s, when `[[s]]` is not `never`. -/
theorem zww_tail {x : Args} {R : SepProp} {ra : Int64} {t s2 : MachineData} {st : MachineState}
    (hnn : Level.zeronessOf x.l ≠ .never) (hsp : s2.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s2) (hkept : Kept t s2)
    (h : allC.Outcome 0 (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, x.v, x.m, x.u, x.l⟩ : Args) R ra s2 st) :
    zwwC.Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, hres⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, ?_⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · have e : zwwC.post x t.noMem st.data.noMem =
          allC.post (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, x.v, x.m, x.u, x.l⟩ : Args) s2.noMem st.data.noMem := by
        simp only [zwwC, allC, walkC, Cells, MachineData.noMem]; rw [hsp]
      rw [e, ← hsp]
      exact hm
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
    · show st.data.regs.rax.toBitVec = BitVec.ofNat 64 (zwwR x)
      have hr : st.data.regs.rax.toBitVec = BitVec.ofNat 64 (allW x.l x.m).toNat := hres
      rw [hr, zwwR, zwwR_eq hnn]
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans he h14 h15 hkept, hm⟩

inductive ZCut | entry

def zcuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ZCut where
  lab | .entry => "lvl_zero_where_zero"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ zwwC.args x s ∧ zwwC.acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (zwwC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem zww_entry {k : Nat} (hk : XInfixAt zwwCode k)
    (hz : Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hall : allC.Meets 0 (Kraken.Labels.label! "lvl_zww_all")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (zcuts x R ra t).Region (zwwC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, hdi, hsi, ⟨hwf, har, hdl, hdm, hlim⟩, hlo⟩, ⟨hrB, hrS, hsa⟩,
    hstk⟩ := hpre
  simp only [zwwC, Cells]
  rw [← h14, ← h15]
  rw [← h14] at hrS
  rw [← h15] at hrB
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa hlo
  have e24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    have := s.regs.rsp.toBitVec.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [← hsp, split24 (by omega), split8 (r := s.regs.rsp.toBitVec - 24#64) (by omega)]
  xrun hk
  xcallHe hz with (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, x.u, x.l⟩ : Zeroness.Args) (frame := F)
  case hd => decide
  case hmem =>
    simp only [Zeroness.zC, Zeroness.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, ← h14, ← h15]
    rw [show s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [Zeroness.zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨h14, h15, hdi, hwf, har, hdl, by show x.lo.toNat + 32 ≤ x.lim.toNat; omega⟩
  case hacc =>
    simp only [Zeroness.zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨h15 ▸ hrB, h14 ▸ hrS, ?_⟩
    have h32 := StackArea.below (n := 32) hsa hlo
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64) by bv_omega]
      at h32
    exact h32
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64))
    rw [show s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    exact ⟨hr32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      hw32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hkept, any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [Zeroness.zC, afterCall, MachineData.noMem] at hres
    simp only [zwwC, Cells, sepConj_assoc]
    rw [← h14, ← h15]
    xrun hk
    ·
      have hc0 : ConLecheX86.Prove.Lvl.Zeroness.zclass x.l ≠ 0 := by
        intro h0
        have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        rw [hres, h0] at h1
        exact absurd h1 (by decide)
      have hnn : Level.zeronessOf x.l ≠ .never := fun h =>
        hc0 ((ConLecheX86.Prove.Lvl.Zeroness.zclass_eq_zero_iff _).mpr (by rw [h]; rfl))
      refine exit_runs (fun m hm => ?_)
      simp only [Zeroness.zC, Zeroness.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
      refine Contract.Meets.use hall (x := (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, x.v, x.m, x.u, x.l⟩ : Args))
        (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
      · refine call0_sat hal rfl ?_
        simp only [allC, walkC, Cells, MachineData.noMem]
        rw [split24 (by omega), split8 (r := s.regs.rsp.toBitVec - 24#64) (by omega)]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
        rw [← h14, ← h15]
        rw [show s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 32#64 by bv_omega] at hm
        xsep hm
      · simp only [allC, walkC, MachineData.noMem]
        refine ⟨h14, h15, ?_, ?_, ⟨hwf, har, hdm, hdl, hlim⟩, hnn⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · simp only [BitVec.toNat_setWidth]; omega
      · exact ⟨h15 ▸ hrB, h14 ▸ hrS, hsa⟩
      · exact hstk
      · intro st hst
        exact Eventually.done _ (Or.inl (zww_tail hnn hsp hsaved hkept hst))
    ·
      have hc0 : ConLecheX86.Prove.Lvl.Zeroness.zclass x.l = 0 := by
        have h1 := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        have h2 := congrArg BitVec.toNat h1
        rw [hres] at h2
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
        have := ConLecheX86.Prove.Lvl.Zeroness.zclass_le x.l
        omega
      have hnv : Level.zeronessOf x.l = .never :=
        PropWhen.isNever_iff.mp ((ConLecheX86.Prove.Lvl.Zeroness.zclass_eq_zero_iff _).mp hc0)
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, ?_⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8
        rw [hsp]; rfl
      · simp only [zwwC, Cells, MachineData.noMem]
        rw [memRegion_zero, ← hsp, split24 (by omega), split8 (r := s.regs.rsp.toBitVec - 24#64) (by omega)]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
        rw [← h14, ← h15]
        simp only [Zeroness.zC, Zeroness.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        rw [show s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 32#64 by bv_omega] at hm
        xsep hm

      · show _ = BitVec.ofNat 64 (zwwR x)
        simp only [zwwR, zeroWhereZero_eq, hnv]
        rfl

theorem zww_meets_code {k : Nat} (hk : XInfixAt zwwCode k)
    (hz : Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hall : allC.Meets 0 (Kraken.Labels.label! "lvl_zww_all")) :
    zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (zcuts x R ra t).runs_label (fun | .entry => zww_entry hk hz hall x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-! ## The pinned text -/

theorem lvl_zww_has_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_zero_where_zero k) :
    hasC.Meets 0 (Kraken.Labels.label! "lvl_zww_has") :=
  has_meets_code (XInfixAt.append_right (XInfixAt.append_right (XInfixAt.append_right (code_at hk))))

/-- **`lvl_zww_all` meets its contract** (reservation 0, guarded): for level handles `u` (`edi`, level `l`) and
`v` (`esi`, level `m` not `never`, `zeronessOf m = ifAllZero ps`), `rax = (allW m l).toNat`: `1` iff
`zeronessOf l = ifAllZero qs` with every name of `qs` in `ps`. -/
theorem lvl_zww_all_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_zero_where_zero k) :
    allC.Meets 0 (Kraken.Labels.label! "lvl_zww_all") :=
  all_meets_code (XInfixAt.append_left (XInfixAt.append_right (code_at hk)))
    (go_meets_code (XInfixAt.append_left (XInfixAt.append_right (XInfixAt.append_right (code_at hk))))
      (lvl_zww_has_meets hk))

/-- **`lvl_zero_where_zero` meets its contract.** The code the reader reads from the pinned text, placed anywhere in any host program, meets `zwwC` (reservation 0; its own frame needs
`lo + 32 ≤ rsp`), given `lvl_zeroness`'s contract (`Zeroness.lvl_zeroness_meets`): for level handles `s` (`edi`)
and `u` (`esi`) of the store in memory, the call returns `rax = (Level.zeroWhereZero [[s]] [[u]]).toNat` with
the System V registers kept and the memory as it was (the stack area's contents any), or gives up at
`cl_exhausted` (`GiveUpAt`). -/
theorem lvl_zero_where_zero_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_zero_where_zero k)
    (hz : Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero") :=
  zww_meets_code (XInfixAt.append_left (code_at hk)) hz (lvl_zww_all_meets hk)

end ConLecheX86.F2.Prove.Lvl.Zww
