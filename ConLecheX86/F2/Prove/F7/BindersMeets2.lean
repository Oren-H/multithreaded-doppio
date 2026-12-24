import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.BindersMeets2b
import X86WP.Heap.Narrow
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Binders
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Binders

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem ix4m {b : Nat} (hb : b < 2 ^ 32) : (BitVec.ofNat 64 b).toNat = b := by
  simp only [BitVec.toNat_ofNat]; omega

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : BG) : (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, -⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩, hal, hva, hvb⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := X86WP.RdOK.of_wr (hSw.sub 56 8 (by omega))
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := h15 ▸ hwB
  have hrdB : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hwB'
  have hspa := span_of_viewE hrep.1 hva
  have hia : s.regs.rdi.toBitVec.toNat = x.a.a := hdi
  have hia2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by rw [hdi]; omega
  rw [show (bindersC V K n).pre x t.noMem = (KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) from rfl]
  rw [kc_split, kw_split, emp_sepConj, ← h14, ← h15,
    show t.regs.rsp.toBitVec.toNat - x.lo.toNat = s.regs.rsp.toBitVec.toNat - x.lo.toNat by rw [hsp]]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have hsl : cStackSlack = 331776 := rfl
    have h88 : x.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have hr := s.regs.rsp.toBitVec.isLt
    rw [peel 32 (by omega)]
    rw [peel 8 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
    rw [peel 8 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
    rw [peel 8 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
    rw [peel 8 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
    rw [peel 8 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
    rw [peel 8 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
    rw [peel 8 (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
    xnormt
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hd64 : x.a.d < 2 ^ 64 := hdx ▸ s.regs.rdx.toBitVec.isLt
    have htag := F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hva
    rw [hia, htag, tagOf_bv] at *
    xcut (.count x.a.a x.a.b 1)
    · refine ⟨⟨?_, h14', h15', hdf, hkept, h14' ▸ h14, h15' ▸ h15, hsp ▸ hal, hφn, hφt, hlim, hsp ▸ hge,
        hsp ▸ harea, hacc, hrep, hva, hvb, hd64⟩, rfl, hdi, hsi, hdi, hsi, trivial, ?_, trivial, by omega,
        g.t1, g.b1, g.t2, g.b2, hva, hvb, fun m h => h⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 88#64 + 88#64
        rw [← hsp]; bv_omega
      · cases g.lam <;> rfl
    · show m ⊨ CountMem V x R ra t g _
      simp only [CountMem, Frame, Pushed, kc_split, kw_split]
      xnormt
      rw [bvn hdx, bvn hdi, bvn hsi, tag64, ← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13]
      xsep hm
    · exact meas_count hspa.2.2.2

set_option maxHeartbeats 4000000 in
theorem r_count {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : BG) (p q j : Nat) :
    (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.count p q j) := by
  xenter hk
  obtain ⟨hfix, hsp, hax, hcx, hdi, hsi, h12, h8, hj, hjp, tp, bp, tq, bq, hvp, hvq, hR⟩ := hpre
  have hfix' := hfix
  obtain ⟨hrbp, h14, h15, hdf, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep, hva, hvb, hd64⟩ := hfix'
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc.1.1
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := X86WP.RdOK.of_wr (hSw.sub 56 8 (by omega))
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB' ▸ hwB
  have hrdB : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hwB'
  have hspp := span_of_viewE hrep.1 hvp
  have hspq := span_of_viewE hrep.1 hvq
  have hwp := bv_word hrep.1.arena hvp
  have hwq := bv_word hrep.1.arena hvq
  have hkp := bv_kids hrep.1.wf hvp
  have hkq := bv_kids hrep.1.wf hvq
  simp only [CountMem, Frame, Pushed, kc_split, kw_split]
  rw [← hS', ← hB']
  xstep 3
  have hp32 : p < 2 ^ 32 := hspp.2.2.2
  have hq32 : q < 2 ^ 32 := hspq.2.2.2
  have hbp32 : bp < 2 ^ 32 := by omega
  have hbq32 : bq < 2 ^ 32 := by omega
  have htp32 : tp < 2 ^ 32 := by omega
  have htq32 : tq < 2 ^ 32 := by omega
  rw [hax, hcx, hwp.2, hwq.2, sw64 hbp32, sw64 hbq32]
  have hib := ix4m hbp32
  have hiq := ix4m hbq32
  obtain ⟨vbp, hvbp⟩ := view_of_live hkp.2.2.2
  obtain ⟨vbq, hvbq⟩ := view_of_live hkq.2.2.2
  have hsb := span_of_viewE hrep.1 hvbp
  have hsq := span_of_viewE hrep.1 hvbq
  have htbp := F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvbp
  have htbq := F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvbq
  have h832 := r8_32 h8
  have hsl : cStackSlack = 331776 := rfl
  have hrsp : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp]
  have hspa := span_of_viewE hrep.1 hva
  have hL : j ≤ 2 ^ 32 := by omega
  obtain ⟨-, -, -, -, hfr⟩ := fix_facts V hfix
  have hspa2 := span_of_viewE hrep.1 hvb
  have hka := bv_kids hrep.1.wf hva
  have hkb := bv_kids hrep.1.wf hvb
  have hT1 : g.t1 < 2 ^ 32 := by omega
  have hT2 : g.t2 < 2 ^ 32 := by omega
  have e1 : x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 g.t1 := by
    rw [hdi]; exact (bv_word hrep.1.arena hva).1
  have e2 : x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 g.t2 := by
    rw [hsi]; exact (bv_word hrep.1.arena hvb).1
  xnorm
  have hNp : (BitVec.ofNat 64 bp).toNat = bp := by rw [BitVec.toNat_ofNat]; omega
  have aTp : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 bp * 4#64) 1 := ConLecheX86.F2.Prove.Store.WordRd.acc_unitR0 hrdB (by omega)
  refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 bp) (us := x.x.img.us) (by xent) (by omega)) (fun rdp => ?_)
  rw [hNp] at rdp
  have hNq : (BitVec.ofNat 64 bq).toNat = bq := by rw [BitVec.toNat_ofNat]; omega
  have aTq : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 bq * 4#64) 1 := ConLecheX86.F2.Prove.Store.WordRd.acc_unitR0 hrdB (by omega)
  refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 bq) (us := x.x.img.us) (by xent) (by omega)) (fun rdq => ?_)
  rw [hNq] at rdq
  xrun hk
  all_goals clear rdp rdq aTp aTq
  all_goals (try simp only [hib, hiq, htbp, htbq, h832, beq_eq_false_iff_ne, ne_eq,
    F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (tagB_lt g.lam), and16 h12 hL, e1, e2,
    ofNat32_eq hT1 hT2, beq_iff_eq, sw64 hT1, sw64 hT2] at *)
  ·
    rename_i htp htq
    obtain ⟨tp', bp', rfl⟩ := bv_of_tag htp
    obtain ⟨tq', bq', rfl⟩ := bv_of_tag htq
    xcut (.count bp bq (j + 1))
    · refine ⟨hfix, hsp, ?_, ?_, hdi, hsi, ?_, h8, by omega, by omega, tp', bp', tq', bq', hvbp, hvbq, ?_⟩
      · rw [BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; omega
      · intro m hm
        have := hR (m + 1) ⟨tp', bp', tq', bq', hvbp, hvbq, hm⟩
        rwa [show m + 1 + (j - 1) = m + j by omega] at this
    · show m ⊨ CountMem V x R ra t g _
      simp only [CountMem, Frame, Pushed, kc_split, kw_split]
      rw [← hS', ← hB']
      exact hm
    · exact meas_lt hkp.2.1
  all_goals first
    | (xend; exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted h14 h15 hdf hkept (by xany2 hm))
    | skip
  all_goals
    have hg1 : s.regs.rsp.toBitVec.ult x.lim = false := ‹_›
    have hg2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim) (BitVec.ofNat 64 (szOf j)) = false := ‹_›
    simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg1 hg2
    have hZ := szOf_ge j
    have hZ' : (BitVec.ofNat 64 (szOf j)).toNat = szOf j := by rw [BitVec.toNat_ofNat]; omega
    rw [hZ', BitVec.toNat_sub] at hg2
    have hgl : x.lim.toNat < 2 ^ 64 := x.lim.isLt
    have hrz : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (szOf j)).toNat = s.regs.rsp.toBitVec.toNat - szOf j := by
      rw [BitVec.toNat_sub, hZ']; omega
    have hR0 : Rest x.σ.store g.lam 0 bp bq := ⟨vbp, vbq, hvbp, hvbq, bpN_none (by
      intro hh
      first | exact (‹¬ tagOf (Node.e vbp) = tagB g.lam› hh.1) | exact (‹¬ tagOf (Node.e vbq) = tagB g.lam› hh.2))⟩
    have hRj := hR 0 hR0
    rw [Nat.zero_add] at hRj
    have hpn : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hrsp]
    have hreg : ∀ s' : MachineData, s'.regs.rbp = s.regs.rbp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
        s'.regs.r12 = s.regs.r12 → s'.regs.rsp = s'.regs.rbx →
        s'.regs.rbx.toBitVec = s.regs.rsp.toBitVec - BitVec.ofNat 64 (szOf j) → s'.df = false → Kept t s' →
        LoopRegs V n x t g ⟨j, 0, x.a.a, x.a.b, x.σ, x.x, x.φ, []⟩ s' := by
      intro s' f1 f2 f3 f4 f5 f6 f7 f8
      refine ⟨⟨by rw [f1]; exact hrbp, by rw [f2]; exact h14, by rw [f3]; exact h15, f7, f8, hS, hB, hal, hφn, hφt,
        hlim, hge, harea, hacc, hrep, hva, hvb, hd64⟩, f5, ?_, ?_, by rw [f4]; exact h12, rfl, hL, hrep,
        ConLecheX86.F2.Prove.F7.KGeom.refl _, ExtC.refl _, by show x.φ + 0 ≤ x.φ; omega, fun _ _ _ => rfl, ?_,
        by show x.a.d + 0 < 2 ^ 64; omega⟩
      · show s'.regs.rbx.toBitVec.toNat + szOf j = s'.regs.rbp.toBitVec.toNat
        rw [f6, f1, hrz, hpn]; omega
      · rw [f6, hrz]; omega
      · intro c hc; cases hc
    have hat : AtLevel V K n x g ⟨j, 0, x.a.a, x.a.b, x.σ, x.x, x.φ, []⟩ x.σ g.t1 g.b1 g.t2 g.b2 := by
      refine ⟨hva, hvb, ?_, ?_⟩
      · show Rest x.σ.store g.lam (j - 1 - 0) g.b1 g.b2
        rwa [Nat.sub_zero]
      · show RunsTo x.σ.store.ctx (ConLecheX86.F2.Prove.F7.Arm.bindersM (K x.fe n x.e) x.a.d x.a.a x.a.b x.σ) _ x.σ
        rw [bindersM_bv hva hvb]; exact .here _ _
    first
    | (have heq : g.t1 = g.t2 := by assumption
       xcut (.mkfv ⟨j, 0, x.a.a, x.a.b, x.σ, x.x, x.φ, []⟩ g.t2)
       · exact ⟨hreg _ rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf) hkept, by first | trivial | rfl, by first | omega | (show 0 < j; omega),
           hkb.2.2.1, g.t1, g.b1, g.t2, g.b2, x.σ, x.σ, hat, Store.Ext.refl _, instRev_nil _ _, dom_eq heq⟩
       · show m ⊨ LoopMem V x R ra t g _ _ _
         simp only [LoopMem, Frame, Pushed, kc_split, kw_split, ConLecheX86.Prove.Store.pointsToWords32_nil,
           List.length_nil, Nat.mul_zero, Nat.sub_zero, emp_sepConj]
         rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hrsp, ← hS', ← hB']
         rw [peel (szOf j) (by omega)] at hm
         xsep hm
       · exact meas_lv hL (by decide))
    | (have hne : ¬ g.t1 = g.t2 := by assumption
       xcut (.domcmp ⟨j, 0, x.a.a, x.a.b, x.σ, x.x, x.φ, []⟩ g.t1 g.t2)
       · exact ⟨hreg _ rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf) hkept, by first | trivial | rfl, by first | omega | (show 0 < j; omega),
           by show (BitVec.ofNat 64 g.t1).toNat = g.t1; rw [BitVec.toNat_ofNat]; omega, hka.2.2.1,
           hkb.2.2.1, g.t1, g.b1, g.t2, g.b2, x.σ, x.σ, hat, Store.Ext.refl _, instRev_nil _ _,
           dom_ne hne (instRev_nil _ _)⟩
       · show m ⊨ LoopMem V x R ra t g _ _ _
         simp only [LoopMem, Frame, Pushed, kc_split, kw_split, ConLecheX86.Prove.Store.pointsToWords32_nil,
           List.length_nil, Nat.mul_zero, Nat.sub_zero, emp_sepConj]
         rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hrsp, ← hS', ← hB']
         rw [peel (szOf j) (by omega)] at hm
         xsep hm
       · exact meas_lv hL (by decide))

set_option maxHeartbeats 4000000 in
theorem r_level {k : Nat} (hk : XInfixAt code k) (n : Nat) (hc : Callees V K n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BG) (lg : LG V) :
    (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.level lg) := by
  xenter hk
  obtain ⟨hlr, h13, hi1, hiL, T1, B1, T2, B2, hat⟩ := hpre
  have hlr' := hlr
  obtain ⟨hfix, hsp, hbz, hlb, h12, hcs, hL, hrep, hgeo, hext, hφ, hext_pk, hlive, hd⟩ := hlr'
  have hfix' := hfix
  obtain ⟨hrbp, h14, h15, hdf, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩ := hfix'
  obtain ⟨hv1, hv2, hRest, hfull⟩ := id hat
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hacc1 : KAcc V x.S x.B lg.y := hacc.of_geom hgeo
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
  have hwB' : X86WP.RdOK s.regs.r15.toBitVec (4 * lg.y.img.us.length) := hB' ▸ hwB
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨htr, -, hlr2, h16, hfr⟩ := fix_facts V hfix
  obtain ⟨hwz, hz16, harea', hneed, hslb⟩ := loop_facts V hlr
  have hc1 := span_of_viewE hrep.1 hv1
  have hc2 := span_of_viewE hrep.1 hv2
  have hw1 := bv_word hrep.1.arena hv1
  have hw2 := bv_word hrep.1.arena hv2
  have hk1 := bv_kids hrep.1.wf hv1
  have hk2 := bv_kids hrep.1.wf hv2
  have hn1 : (BitVec.ofNat 64 lg.c1).toNat = lg.c1 := by rw [BitVec.toNat_ofNat]; omega
  have hn2 : (BitVec.ofNat 64 lg.c2).toNat = lg.c2 := by rw [BitVec.toNat_ofNat]; omega
  simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
  rw [← hS', ← hB']
  have hT1 : T1 < 2 ^ 32 := by omega
  have hT2 : T2 < 2 ^ 32 := by omega
  have hB1 : B1 < 2 ^ 32 := by omega
  have hB2 : B2 < 2 ^ 32 := by omega
  have e1 : lg.y.img.us.getD ((BitVec.ofNat 64 lg.c1).toNat + 1) 0#32 = BitVec.ofNat 32 T1 := by
    rw [hn1]; exact (hw1).1
  have e2 : lg.y.img.us.getD ((BitVec.ofNat 64 lg.c2).toNat + 1) 0#32 = BitVec.ofNat 32 T2 := by
    rw [hn2]; exact (hw2).1
  xrun hk
  all_goals (try simp only [e1, e2, lo32_pack' hT1 hB1, lo32_pack' hT2 hB2,
    lo32p hT1, lo32p hT2, ofNat32_eq hT1 hT2, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, sw64 hT1, sw64 hT2] at *)
  ·
    have hZ := szOf_ge lg.L
    have hrbxn : s.regs.rbx.toBitVec.toNat + 4 * lg.cs.length < 2 ^ 64 := by
      have := s.regs.rbp.toBitVec.isLt; omega
    have hrsi : s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64 =
        s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * lg.cs.length) := by
      congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, h13, hcs]; simp only [BitVec.toNat_ofNat]; omega
    have hspb : s.regs.rsp.toBitVec = s.regs.rbx.toBitVec := by rw [hsp]
    xcallK2 (instRevC_meets_of_rangeCK V hc.ir) with
      ({ S := x.S, B := x.B, fe := x.fe, x := lg.y, σ := lg.σ, φ := lg.φ, e := x.e, lo := x.lo,
         lim := x.lim, a := (⟨T2, s.regs.rbx.toBitVec, lg.cs⟩ : IRA) } : KArgs V IRA) (frame := F1)
    case hmem =>
      simp only [kat_unf, kc_split, kw_split]
      rw [← hS', ← hB', hspb]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, hrsi, ?_, rfl, hrbxn, hk2.2.2.1, hlive⟩
      · show (BitVec.ofNat 64 T2).toNat = T2
        rw [BitVec.toNat_ofNat]; omega
      · show s.regs.r13.toBitVec.toNat = lg.cs.length
        rw [h13, hcs]
    case hrep => exact hrep
    case hn => show lg.φ ≤ fuelTop; omega
    case htop => show lg.φ ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => show x.lo.toNat + calleeNeed + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; exact hneed
    case hacc => exact hacc1
    case hxacc => exact X86WP.RdOK.of_wr (hwz.within (by rw [BitVec.sub_self]; simp; omega))
    case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax1, hl1⟩ := hres1
      have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
      have hX1 : ExtC x.σ.store σ1.store := hext.snoc hext1
      have hX1_pk := (KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk)
      have hacc2 : KAcc V x.S x.B x1 := hacc.of_geom hG1
      obtain ⟨⟨-, hwC, -, -, -⟩, -, -, -, -⟩ := id hacc2
      have hwC' : X86WP.RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB' ▸ hwC
      have hv1' := hext1.viewE? hv1
      have hv2' := hext1.viewE? hv2
      have hc1' := span_of_viewE hrep1.1 hv1'
      have hc2' := span_of_viewE hrep1.1 hv2'
      have e1' : x1.img.us.getD ((BitVec.ofNat 64 lg.c1).toNat + 1) 0#32 = BitVec.ofNat 32 T1 := by
        rw [hn1]; exact (bv_word hrep1.1.arena hv1').1
      have e2' : x1.img.us.getD ((BitVec.ofNat 64 lg.c2).toNat + 1) 0#32 = BitVec.ofNat 32 T2 := by
        rw [hn2]; exact (bv_word hrep1.1.arena hv2').1
      have hlive1 : ∀ c ∈ lg.cs, ShutE σ1.store c.toNat := fun c hc => (hlive c hc).ext hext1
      have hrax1' : BitVec.ofNat 64 v1 = s1.regs.rax.toBitVec := bvn hrax1
      have hφ1' : φ1 + lg.i ≤ x.φ := by omega
      simp only [kat_unf, kc_split, kw_split]
      rw [← hS', ← hB']
      xrun hk
      all_goals (try simp only [e1', e2', lo32p hT1, lo32p hT2, ofNat32_eq hT1 hT2,
        beq_eq_false_iff_ne, ne_eq, sw64 hT1] at *)
      ·
        rename_i heq
        xcut (.mkfv ⟨lg.L, lg.i, lg.c1, lg.c2, σ1, x1, φ1, lg.cs⟩ v1)
        · exact ⟨⟨⟨hrbp, h14, h15, rfl, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩,
            hsp, hbz, hlb, h12, hcs, hL, hrep1, hG1, hX1, hφ1', hX1_pk, hlive1, hd⟩, h13, hiL, hl1,
            T1, B1, T2, B2, lg.σ, σ1, hat, hext1, hq1, dom_eq heq⟩
        · show m ⊨ LoopMem V x R ra t g _ _ _
          simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
          rw [← hS', ← hB']
          rw [hspb, ← hrax1'] at hm
          xsep hm
        · show 8 * (lg.L - lg.i) + 2 < 8 * (lg.L - lg.i) + 4
          omega
      ·
        rename_i hne
        xcallK2 (instRevC_meets_of_rangeCK V hc.ir) with
          ({ S := x.S, B := x.B, fe := x.fe, x := x1, σ := σ1, φ := φ1, e := x.e, lo := x.lo,
             lim := x.lim, a := (⟨T1, s.regs.rbx.toBitVec, lg.cs⟩ : IRA) } : KArgs V IRA) (frame := F2)
        case hmem =>
          simp only [kat_unf, kc_split, kw_split]
          rw [← hS', ← hB', hspb]
          xent
        case h14 => exact hS'
        case h15 => exact hB'
        case hregs =>
          simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨?_, hrsi, ?_, rfl, hrbxn, hk1.2.2.1.ext hext1, hlive1⟩
          · show (BitVec.ofNat 64 T1).toNat = T1
            rw [BitVec.toNat_ofNat]; omega
          · show s.regs.r13.toBitVec.toNat = lg.cs.length
            rw [h13, hcs]
        case hrep => exact hrep1
        case hn => show φ1 ≤ fuelTop; omega
        case htop => show φ1 ≤ fuelTop; omega
        case hlo => exact hlim
        case hneed => show x.lo.toNat + calleeNeed + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; exact hneed
        case hacc => exact hacc2
        case hxacc => exact X86WP.RdOK.of_wr (hwz.within (by rw [BitVec.sub_self]; simp; omega))
        case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          dsimp only at hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          obtain ⟨hrax2, hl2⟩ := hres2
          have hφ2' : φ2 + lg.i ≤ x.φ := by omega
          simp only [kat_unf, kc_split, kw_split]
          rw [← hS', ← hB']
          xrun hk
          xcut (.domcmp ⟨lg.L, lg.i, lg.c1, lg.c2, σ2, x2, φ2, lg.cs⟩ v2 v1)
          · exact ⟨⟨⟨hrbp, h14, h15, rfl, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep0, hva, hvb,
              hd64⟩, hsp, hbz, hlb, h12, hcs, hL, hrep2, hG1.trans hgeo2, hX1.snoc hext2, hφ2', (KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk),
              fun c hc => (hlive1 c hc).ext hext2, hd⟩, h13, hiL, hrax2, hl2, hl1.ext hext2,
              T1, B1, T2, B2, lg.σ, σ1, hat, hext1.trans hext2, hq1, dom_ne hne hq2⟩
          · show m ⊨ LoopMem V x R ra t g _ _ _
            simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
            rw [← hS', ← hB']
            rw [hspb, ← hrax1'] at hm
            xsep hm
          · show 8 * (lg.L - lg.i) + 3 < 8 * (lg.L - lg.i) + 4
            omega

/-! ## The composition -/

theorem defeq_binders_meets_code_of
    (hI : ∀ {k : Nat} (_ : XInfixAt code k) (n : Nat) (_ : Callees V K n) (x : KArgs V HHD) (R : SepProp)
      (ra : Int64) (t : MachineData) (g : BG) (lg : LG V),
      (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.inner lg))
    (hO : ∀ {k : Nat} (_ : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64)
      (t : MachineData) (g : BG) (v : Bool) (σ : RState) (y : KImg V) (φ : Nat),
      (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.out v σ y φ))
    {k : Nat} (hk : XInfixAt code k) {n : Nat} (hc : Callees V K n) :
    (bindersC V K n).Meets 0 (Kraken.Labels.label! "defeq_binders") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hsb : SameBinder x.σ.store x.a.a x.a.b := hargs.2.2.1.2
  obtain ⟨g, hva, hvb⟩ : ∃ g : BG, x.σ.store.viewE? x.a.a = some (bv g.lam g.t1 g.b1) ∧
      x.σ.store.viewE? x.a.b = some (bv g.lam g.t2 g.b2) := by
    rcases hsb with ⟨t₁, b₁, t₂, b₂, ha, hb⟩ | ⟨t₁, b₁, t₂, b₂, ha, hb⟩
    · exact ⟨⟨false, t₁, b₁, t₂, b₂⟩, ha, hb⟩
    · exact ⟨⟨true, t₁, b₁, t₂, b₂⟩, ha, hb⟩
  exact (cuts V K n x R ra t g).runs_label
    (fun | .entry => r_entry V K hk n x R ra t g | .count p q j => r_count V K hk n x R ra t g p q j
         | .level lg => r_level V K hk n hc x R ra t g lg
         | .domcmp lg d1 d2 => r_domcmp V K hk n hc x R ra t g lg d1 d2
         | .mkfv lg d2 => r_mkfv V K hk n hc x R ra t g lg d2
         | .inner lg => hI hk n hc x R ra t g lg
         | .out v σ y φ => hO hk n x R ra t g v σ y φ)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hva, hvb⟩ hmem

theorem defeq_binders_meets_of
    (hI : ∀ {k : Nat} (_ : XInfixAt code k) (n : Nat) (_ : Callees V K n) (x : KArgs V HHD) (R : SepProp)
      (ra : Int64) (t : MachineData) (g : BG) (lg : LG V),
      (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.inner lg))
    (hO : ∀ {k : Nat} (_ : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64)
      (t : MachineData) (g : BG) (v : Bool) (σ : RState) (y : KImg V) (φ : Nat),
      (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.out v σ y φ))
    {T : Program} (htext : code = T) {k : Nat} (hk : XInfixAt T k) {n : Nat} (hc : Callees V K n) :
    (bindersC V K n).Meets 0 (Kraken.Labels.label! "defeq_binders") :=
  defeq_binders_meets_code_of V K hI hO (htext ▸ hk) hc

end ConLecheX86.F2.Prove.F7.Binders
