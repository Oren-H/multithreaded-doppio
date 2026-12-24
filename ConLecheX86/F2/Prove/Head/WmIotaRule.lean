import ConLecheX86.F2.Prove.Head.WmIotaFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

theorem meas_pos {a b : Nat} (ha : 0 < a := by decide) : 0 < a + b := by lia

theorem meas_found {l : Nat} : 3 < 2 ^ 65 + l := by lia

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
/-- `wm_iota__rule`: one rule a round. -/
theorem r_rule {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (i : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.rule g i) := by
  xenter hk
  obtain ⟨h0, hf, hg, hdi, hna, hile, hcx, ⟨o, hR, ws, lim, hcr, hra, hsi⟩, hpfx⟩ := hpre
  obtain ⟨hlim, hwr, hbN, hE⟩ := IotaRecA.area_split hra h0.hrep.2.2.1.1 h0.hacc.2.2.1
  have hE1 : ∀ S, EnvCells S g.x₁.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by rw [show g.x₁.env = x.x.env from hg.st.geo.2.2.1]; exact hE
  have hrl32 := ConLecheX86.Prove.F7.IotaRec.recAt_rules_len_lt hcr
  have hcl : s.regs.rcx.toBitVec.toNat < 2 ^ 32 := by rw [hcx]; lia
  have hfp := fun s' => FP.keep W (x := x) (t := t) (s := s) (s' := s') hf
  have hg' := fun s' => GP.keep W K (n := n) (x := x) (g := g) (s := s) (s' := s') hg
  simp only [FMem0, FMem]
  xrun hk
  ·
    rename_i hz
    have hi : x.a.rules.length ≤ i := by
      have h1 := congrArg BitVec.toNat hz
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcl, hcx] at h1
      have h2 : x.a.rules.length - i = 0 := h1
      lia
    have hfind : x.a.rules.find? (fun r' => r'.ctor == g.cj) = none := by
      rw [List.find?_eq_none]
      intro r hr
      simp only [beq_iff_eq, Bool.not_eq_true, beq_eq_false_iff_ne]
      exact hpfx r (by rwa [List.take_of_length_le hi])
    xcut (.none g.σ₁ g.x₁ g.φ₁)
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hg.st, hg.run.trans (rs_norule hfind)⟩
    · simp only [FMem0, FMem]
      xsep hm
    · exact meas_pos
  rename_i hnz
  have hlt : i < x.a.rules.length := by
    rcases Nat.lt_or_ge i x.a.rules.length with h | h
    · exact h
    · exfalso
      have : BitVec.setWidth 32 s.regs.rcx.toBitVec = 0#32 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, hcx, Nat.sub_eq_zero_of_le h]; rfl)
      rw [this] at hnz; exact absurd hnz (by decide)
  have hrule : RuleAt ws lim (rulesOff ws o + 2 * i) x.a.rules[i] := IotaRec.recAt_rule hcr i hlt
  have hj2 := ConLecheX86.Prove.F7.IotaRec.ruleAt_lt hrule
  have hrk : RdOK s.regs.rsi.toBitVec 4 := ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hwr hsi (by lia) (by lia)
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32)
    (IotaRecA.kcells_env W (x := g.x₁) (S := x.S) (B := x.B) (by xent) (hE1 _)) hsi (by lia) (by decide)) fun hr0 => ?_
  have hcv : ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i) 0#64) 0 32 = x.a.rules[i].ctor := ConLecheX86.Prove.F7.IotaRec.ruleAt_ctor hrule
  have hc32 : x.a.rules[i].ctor < 2 ^ 32 := ConLecheX86.Prove.F7.IotaRec.ruleAt_ctor_lt hrule
  have hcj32 : g.cj < 2 ^ 32 := by
    obtain ⟨h', -, hv'⟩ := hg.head
    exact (IotaRecA.viewE_const hg.st.rep.1 hv').1
  xrun hk
  ·
    rename_i heq
    have hcj : x.a.rules[i].ctor = g.cj := by
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat, hcv, Nat.mod_eq_of_lt hcj32, Nat.mod_eq_of_lt hc32] at h1
      exact h1.symm
    xcut (.found g i)
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hg' _ rfl rfl rfl, hdi, hna, ⟨o, hR, ws, lim, hcr, hra, hsi⟩, hlt,
        IotaRec.find?_some_of_prefix hpfx hlt hcj⟩
    · simp only [FMem0, FMem]
      xsep hm
    · exact meas_found
  ·
    rename_i hne
    have hcj : x.a.rules[i].ctor ≠ g.cj := fun he => by
      have : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i) 0#64) 0 32) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat, hcv, Nat.mod_eq_of_lt hcj32, Nat.mod_eq_of_lt hc32]
        exact he.symm
      rw [this] at hne; simp at hne
    xcut (.rule g (i + 1))
    · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hg' _ rfl rfl rfl, hdi, hna, hlt, ?_, ⟨o, hR, ws, lim, hcr, hra, ?_⟩,
        IotaRec.prefix_all_succ hpfx hlt hcj⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = x.a.rules.length - (i + 1)
        rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, hcx]
        simp only [BitVec.toNat_ofNat]
        lia
      · show s.regs.rsi.toBitVec + 16#64 = _
        rw [hsi, show 8 * (rulesOff ws o + 2 * (i + 1)) = 8 * (rulesOff ws o + 2 * i) + 16 by lia]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [FMem0, FMem]
      xsep hm
    · show 2 ^ 65 + (x.a.rules.length - (i + 1)) < 2 ^ 65 + (x.a.rules.length - i)
      lia

set_option maxHeartbeats 32000000 in
/-- `wm_iota__found`: the number of fields, the number of arguments, K, the number of levels. -/
theorem r_found {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (i : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.found g i) := by
  xenter hk
  obtain ⟨h0, hf, hg, hdi, hna, ⟨o, hR, ws, lim, hcr, hra, hsi⟩, hlt, hfind⟩ := hpre
  obtain ⟨hlim, hwr, hbN, hE⟩ := IotaRecA.area_split hra h0.hrep.2.2.1.1 h0.hacc.2.2.1
  have hE1 : ∀ S, EnvCells S g.x₁.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by rw [show g.x₁.env = x.x.env from hg.st.geo.2.2.1]; exact hE
  have hacc1 := h0.hacc.of_geom hg.st.geo
  obtain ⟨wc, lc, oc, hrac, hRc, hcc⟩ := IotaRec.crecAt_area hg.crec
  obtain ⟨hlimc, hwrc, hbNc, hEc⟩ := IotaRecA.area_split hrac hg.st.rep.2.2.1.1 hacc1.2.2.1
  have hoc := hcc.1
  have ho6 := hcr.1
  have hrule : RuleAt ws lim (rulesOff ws o + 2 * i) x.a.rules[i] := IotaRec.recAt_rule hcr i hlt
  have hj2 := ConLecheX86.Prove.F7.IotaRec.ruleAt_lt hrule
  have hnfv := ConLecheX86.Prove.F7.IotaRec.ruleAt_nfields hrule
  have hnf32 := ConLecheX86.Prove.F7.IotaRec.ruleAt_nfields_lt hrule
  have hcnv : ConLecheX86.Prove.Store.fld (wc.getD (oc + 3) 0#64) 0 32 = g.cnP := hcc.2.2.2.2.2.2.1
  have hcn32 : g.cnP < 2 ^ 32 := by rw [← hcnv]; exact Nat.mod_lt _ (by decide)
  have hbx : s.regs.rbx.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := hf.hbx.trans hR
  have hbit : BitIs (ws.getD o 0#64) 8 x.a.isK := hcr.2.2.2.2.2.1
  have hfire := ConLecheX86.Prove.F7.IotaRec.ruleAt_fire hrule
  obtain ⟨L, hL, hLlen⟩ := numArgs_appArgs (acc := []) hna
  rw [List.length_nil, Nat.add_zero, Nat.add_zero] at hLlen
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; lia)
  rw [t_of_s hf.hsp] at hsr hsw
  have hfp := fun s' => FP.keep W (x := x) (t := t) (s := s) (s' := s') hf
  have hg' := fun s' => GP.keep W K (n := n) (x := x) (g := g) (s := s) (s' := s') hg
  simp only [FMem0, FMem, FrameS]
  refine wpS_crec W 0 4 4 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr (by lia) hsi rfl (by decide) (by lia) fun hr1 hk1 => ?_
  xrun hk
  have hr80 : 8 * wc.length ≤ 2 ^ 64 := by lia
  have hbl : 8 * ws.length ≤ 2 ^ 64 := by lia
  have hlpsf := ConLecheX86.Prove.F7.IotaRec.ctor_lps_fits hcc
  have hlpsc := ConLecheX86.Prove.F7.IotaRec.ctor_lps_count hcc
  have hlw : 1 ≤ listWords g.cvj.lps.length := by unfold listWords; lia
  have hp32 : ConLecheX86.Prove.Store.fld (wc.getD (oc + 1) 0#64) 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hpl : ConLecheX86.Prove.Store.fld (wc.getD (oc + 1) 0#64) 32 32 < wc.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlw) hlpsf) hlimc
  have hf32 : ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0#64) 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine wpS_crec W 3 0 24 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hEc hwrc hr80 hRc rfl (by decide) (by lia) fun hr2 hk2 => ?_
  simp only [Nat.mul_zero] at hr2
  have hnfE : BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i) 0#64) 32 32)) =
      BitVec.ofNat 64 x.a.rules[i].nfields := by
    apply BitVec.eq_of_toNat_eq
    exact ((congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hnfv).trans (zx32 hnf32)).trans
      (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hnf32 (by decide))).symm)
  have hsum : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i) 0#64) 32 32)) +
      BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wc.getD (oc + 3) 0#64) 0 32))).toNat = g.cnP + x.a.rules[i].nfields := by
    rw [sum32 (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _) (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _), hcnv, Nat.add_comm]
    exact congrArg (g.cnP + ·) hnfv
  xrun hk
  ·
    rename_i hne
    have hsz : L.length ≠ g.cnP + x.a.rules[i].nfields := fun e => by
      rw [beq_eq_false_iff_ne] at hne
      exact hne (BitVec.eq_of_toNat_eq (by rw [hsum, ← hLlen, e]))
    xcut (.none g.σ₁ g.x₁ g.φ₁)
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hg.st, hg.run.trans (rs_km hfind hL hsz)⟩
    · simp only [FMem0, FMem, FrameS]
      have hm2 := cell_region hm
      xsep hm2
  have hsz := (by assumption : _ = s.regs.rax.toBitVec)
  have hszL : L.length = g.cnP + x.a.rules[i].nfields := by rw [hLlen, ← hsz, hsum]
  have hsum64 : g.cnP + x.a.rules[i].nfields < 2 ^ 64 := by rw [← hsum]; exact BitVec.isLt _
  have hsumE : BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i) 0#64) 32 32)) +
      BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wc.getD (oc + 3) 0#64) 0 32)) = BitVec.ofNat 64 (g.cnP + x.a.rules[i].nfields) := by
    apply BitVec.eq_of_toNat_eq
    rw [hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum64]
  refine wpS_crec W 1 4 12 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hEc hwrc hr80 hRc rfl (by decide) (by lia) fun hr3 hk3 => ?_
  refine wpS_crec W 1 4 12 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr hbl hsi rfl (by decide) (by lia) fun hr4 hk4 => ?_
  have hk5 : RdOK s.regs.rbx.toBitVec 4 := ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hwr hbx (by lia) hbl
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32)
    (IotaRecA.kcells_env W (x := g.x₁) (S := x.S) (B := x.B) (by xent) (hE1 _)) hbx (by lia) (by decide)) fun hr5 => ?_
  have hk6 : RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wc.getD (oc + 1) 0#64) 32 32)) * 8#64) 4 :=
    ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hwrc (off_addr hp32) (by lia) hr80
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32)
    (IotaRecA.kcells_env W (x := g.x₁) (S := x.S) (B := x.B) (by xent) (hEc _)) (off_addr hp32) (by lia) (by decide)) fun hr6 => ?_
  xrun hk
  ·
    have hK0 : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 32) &&& 256#32 == 0#32) = false := by assumption
    have hK : x.a.isK = true := by
      cases hv : x.a.isK with
      | true => rfl
      | false => rw [(bit_test (k := 8) (by decide) hbit).2 hv] at hK0; exact absurd hK0 (by decide)
    xcut (.ok g x.a.rules[i])
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ⟨s, hg⟩, hg.h13, hdi, hfind, ⟨L, hL, hszL⟩, hsum64, by
        unfold noCertNear; rw [hK]; rfl⟩
    · simp only [FMem0, FMem, FrameS]
      rw [hsumE, hnfE] at hm
      xsep hm
  ·
    have hK0 : BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 32) &&& 256#32 = 0#32 := by assumption
    have hK : x.a.isK = false := (bit_test (k := 8) (by decide) hbit).1 hK0
    have hf0 : BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0#64) 32 32) = 0#32 := by assumption
    have hfz : ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0) 32 32 = 0 := by
      have h1 := congrArg BitVec.toNat hf0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32] at h1
      exact h1
    have hcnt := ConLecheX86.Prove.F7.IotaRec.fire_count_zero (L := g.cvj.lps) hfire hfz
    xcut (.nocert g x.a.rules[i])
    · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hg' _ rfl rfl rfl, hdi, hfind, ⟨L, hL, hszL⟩, hsum64, hK, ?_, zx_lt _⟩
      exact (zx32 (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _)).trans (Eq.trans hlpsc hcnt.symm)
    · simp only [FMem0, FMem, FrameS]
      rw [hsumE, hnfE] at hm
      xsep hm
  ·
    have hK0 : BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 32) &&& 256#32 = 0#32 := by assumption
    have hK : x.a.isK = false := (bit_test (k := 8) (by decide) hbit).1 hK0
    have hf0 : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0#64) 32 32) == 0#32) = false := by assumption
    have hfne : ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0) 32 32 ≠ 0 := fun e => by
      have e' : ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0#64) 32 32 = 0 := e
      rw [e'] at hf0; exact absurd hf0 (by decide)
    have hfb := ConLecheX86.Prove.F7.IotaRec.fire_bound hfire hfne
    have hfl : ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0#64) 32 32 < ws.length := Nat.lt_of_lt_of_le hfb hlim
    have hcnt := ConLecheX86.Prove.F7.IotaRec.fire_count_pos (L := g.cvj.lps) hfire hfne
    refine wpS_crec W 0 4 4 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr hbl
      (r := s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0#64) 32 32)) * 8#64)
      (o := ConLecheX86.Prove.Store.fld (ws.getD (rulesOff ws o + 2 * i + 1) 0#64) 32 32) (by rw [hf.hbp]; exact off_addr hf32) rfl (by decide) (by rw [Nat.add_zero]; exact hfl) fun hr7 hk7 => ?_
    simp only [Nat.add_zero] at hr7
    xrun hk
    xcut (.nocert g x.a.rules[i])
    · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hg' _ rfl rfl rfl, hdi, hfind, ⟨L, hL, hszL⟩, hsum64, hK, ?_, zx_lt _⟩
      exact (zx32 (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _)).trans hcnt.symm
    · simp only [FMem0, FMem, FrameS]
      rw [hsumE, hnfE] at hm
      xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
