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

theorem meas_hav {h : Nat} (hh : 0 < h) : 2 ^ 66 < 2 ^ 66 + h := by omega

theorem meas_rule {a l i h : Nat} (hl : l < 2 ^ 32) (ha : 2 ^ 66 ≤ a) : 2 ^ 65 + (l - i) < a + h := by omega

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
/-- `wm_iota__v`: one argument a round; at the head, the constructor's name and the rule loop's start. -/
theorem r_v {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (i h : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.v g i h) := by
  xenter hk
  obtain ⟨h0, hf, hg, hdx, hax, hlive, hna, hfn⟩ := hpre
  have hrep := hg.st.rep
  have hok := hrep.1
  have hacc := h0.hacc.of_geom hg.st.geo
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x₁.img.us.length) := hB15 ▸ hacc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hrb : s.regs.rdx.toBitVec.toNat + 2 < g.x₁.img.us.length := by omega
  simp only [FMem0, FMem, KCells, StoreCells2]
  rw [← hB15]
  have hg' := fun s' => GP.keep W K (n := n) (x := x) (g := g) (s := s) (s' := s') hg
  xrun hk
  rotate_left
  ·
    rename_i hne
    rw [hdx] at hne
    have hnapp := not_app_of_tag hok hv hne
    have hfn' : Red.appFnS g.σ₁.store h = some h := F5.Spine.appFnS_other hv hnapp
    obtain ⟨h', hh1', hh2'⟩ := hg.head
    have hhh : h' = h := by rw [hfn, hfn'] at hh1'; exact (Option.some.inj hh1').symm
    subst hhh
    obtain ⟨hcj32, hcju⟩ := IotaRecA.viewE_const hok hh2'
    have hna' : Red.numArgsS g.σ₁.store g.major 0 = some i := hna.trans (F5.Spine.numArgsS_other hv hnapp i)
    xcut (.hav g)
    · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hg' _ rfl rfl rfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (g.x₁.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = g.cj
        rw [hdx, BitVec.toNat_setWidth, hcju]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcj32 (by decide))
      · rw [hna']; exact congrArg some hax.symm
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact meas_hav (Nat.lt_of_lt_of_le (by decide) hh1)
  ·
    rename_i h5
    rw [hdx] at h5
    obtain ⟨f, a, rfl⟩ := app_of_tag hok hv h5
    have hw1 := app_unit1 hok hv
    obtain ⟨hflt, -, hfl, -⟩ := F5.Spine.app_kids hok.wf hv
    xcut (.v g (i + 1) f)
    · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hg' _ rfl rfl rfl, ?_, ?_, hfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (g.x₁.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hdx, hw1]; exact unit_val' rfl (Nat.lt_trans hflt hh32)
      · show (s.regs.rax.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hax]; simp only [BitVec.toNat_ofNat]
        have hle : i < 2 ^ 32 := numArgs_bound hok.wf hlive hna (hg.live.lt32 hok.wf)
        omega
      · rw [hna, F5.Spine.numArgsS_app hv hflt]
      · rw [hfn, F5.Spine.appFnS_app hv hflt]
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact meas_step hflt

set_option maxHeartbeats 8000000 in
/-- `wm_iota__have`: the recursor's rules. -/
theorem r_hav {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.hav g) := by
  xenter hk
  obtain ⟨h0, hf, hg, hdi, hna⟩ := hpre
  obtain ⟨ws, lim, o, hra, hR, hcr, hlim, hwr, hbN, hE⟩ := rec_area W h0.toEA
  have hE1 : ∀ S, EnvCells S g.x₁.env ⊢ (x.a.base ↦₆₄* ws) ∗ anyHeap := by rw [show g.x₁.env = x.x.env from hg.st.geo.2.2.1]; exact hE
  have ho6 := hcr.1
  have hbx : s.regs.rbx.toBitVec = x.a.base + BitVec.ofNat 64 (8 * o) := hf.hbx.trans hR
  have hrl := ConLecheX86.Prove.F7.IotaRec.recAt_rules_len hcr
  have hrl32 := ConLecheX86.Prove.F7.IotaRec.recAt_rules_len_lt hcr
  have hq32 : ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [FMem0, FMem]
  refine wpS_crec W 4 0 32 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr (by omega) hbx rfl (by decide) (by omega) fun hrd1 hok1 => ?_
  refine wpS_crec W 4 4 36 .W32 (S := x.S) (B := x.B) (xc := g.x₁) (by xent) hE1 hwr (by omega) hbx rfl (by decide) (by omega) fun hrd2 hok2 => ?_
  simp only [Nat.mul_zero] at hrd1
  xrun hk
  xcut (.rule g 0)
  · refine ⟨h0, ⟨hf.hsp, hf.hdf, hf.hkept, hf.h14, hf.h15, hf.hbx, hf.hbp, hf.h12⟩, hg.keep W K rfl rfl rfl,
      hdi, hna, Nat.zero_le _, ?_, ⟨o, hR, ws, lim, hcr, hra, ?_⟩, ?_⟩
    · exact (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hrl).trans (zx32 hrl32)
    · show s.regs.rbp.toBitVec + _ = _
      rw [hf.hbp]
      exact rule_addr hq32
    · intro rl hr; simp at hr
  · simp only [FMem0, FMem]
    xsep hm
  · exact meas_rule (h := 0) hrl32 (Nat.le_refl _)

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
