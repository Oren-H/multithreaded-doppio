import ConLecheX86.F2.Prove.Head.WmIotaFacts
import ConLecheX86.F2.Prove.Head.WmIotaKeep
import ConLecheX86.F2.Prove.Head.WmIotaKept

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The memory of the entry without its two empty parts. -/
theorem emem_eq (x : A W) (R : SepProp) (ra : Int64) (r : BitVec 64) :
    EMem W x R ra r = ((r ↦₆₄ ra.toBitVec) ∗ (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
      memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R) := by
  unfold EMem
  rw [memRegion_zero, emp_sepConj, emp_sepConj]

set_option maxHeartbeats 8000000 in
/-- `wm_iota__ask0`: the rule for this node and this constructor, is it kept? -/
theorem r_ask0 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hs : W.Stk) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData)
    (h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.ask0 h cj usj cvj nP nF ind) := by
  xenter hk
  obtain ⟨h0, hp, hc, hsc, h9, hax, hna⟩ := hpre
  have hok := h0.hrep.1
  obtain ⟨⟨vn, hvn⟩, hcj32, -⟩ := M2c.CtorView.viewE_const hok hc.vw
  have hcj0 : 0 < cj := (handle_bounds hok.wf hvn).1
  obtain ⟨-, -, hr2, -, hr32⟩ := ConLecheX86.Prove.Store.live_facts2 hok h0.hregs.2.2.2.2.2.2.1
  have hr0 : 0 < x.a.r := Nat.lt_of_lt_of_le (by decide) hr2
  have hml : LiveE x.σ.store x.a.m := h0.hregs.2.2.2.2.2.1
  have hm32 : x.a.m < 2 ^ 32 := hml.lt32 hok.wf
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [← h0.h14, hp.hsaved.2.2.2.2.1]
  have hkw := rk_key hax hp.hdx hcj32 hr32
  have htab := hs.krep_rks h0.hrep
  obtain ⟨hw1, hw2⟩ := rk_wr hs h0.hrep h0.hacc (rkKey x.a.r cj)
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    have := (h0.harea.guard (slack := 0) h0.harea.1).1
    rw [hp.hsp]; simpa using this
  rw [emem_eq]
  rw [kcells_at hs h0.hrep x.S x.B (rkKey x.a.r cj), ← rk_off hkw, ← hS14]
  rw [← rk_off hkw, ← hS14] at hw1 hw2
  xrun hk
  ·
    rename_i he1 _ _ he2 _ _
    have hn := (congrArg BitVec.toNat he2)
    rw [val_na] at hn
    obtain ⟨b, nf, hq, hb, hf, hle⟩ := rule_yes htab hr0 hr32 hcj0 ((congrArg BitVec.toNat he1).symm.trans hkw) hn
    have hlv := rule_live (hs.krep_rkLive h0.hrep) hq
    obtain ⟨L, hL, -, hlen⟩ := hit_args hna hle
    xend
    refine ret_out0 W K (.fire b x.a.m nf) h0 hp rfl ?_ hp.hsaved hp.hkept (wi_hit hc.headK hsc (by rw [numA_of hna]; exact hq))
      ⟨(val_b _).trans hb, hlv, sw32 hp.hcx hm32, hml, (val_nf _).trans hf, L, hL, hlen⟩ ?_
    · exact hp.hdf
    · rw [emem_eq]
      rw [kcells_at hs h0.hrep x.S x.B (rkKey x.a.r cj), ← rk_off hkw, ← hS14]
      xsep hm
  ·
    rename_i he1
    have hq := rule_key htab s.regs.r10.toBitVec.toNat hr0 hr32 hcj0 fun e => beq_eq_false_iff_ne.1 he1 (BitVec.eq_of_toNat_eq (hkw.trans e.symm))
    xcut (.go (.have0 h cj usj cvj nP nF ind))
    · exact ⟨h0, ⟨hp.hsp, hp.hsaved, hp.hdf, hp.hkept, hp.hdi, hp.hsi, hp.hdx, hp.hcx, hp.h8⟩, rfl, ⟨hc, h9, hna⟩, wi_miss hc.headK hsc (by rw [numA_of hna]; exact hq)⟩
    · rw [emem_eq]
      rw [kcells_at hs h0.hrep x.S x.B (rkKey x.a.r cj), ← rk_off hkw, ← hS14]
      xsep hm
  ·
    rename_i he1 _ _ he2
    have hq := rule_num htab hr0 hr32 hcj0 ((congrArg BitVec.toNat he1).symm.trans hkw)
      fun e => beq_eq_false_iff_ne.1 he2 (BitVec.eq_of_toNat_eq ((val_na _).trans e))
    xcut (.go (.have0 h cj usj cvj nP nF ind))
    · exact ⟨h0, ⟨hp.hsp, hp.hsaved, hp.hdf, hp.hkept, hp.hdi, hp.hsi, hp.hdx, hp.hcx, hp.h8⟩, rfl, ⟨hc, h9, hna⟩, wi_miss hc.headK hsc (by rw [numA_of hna]; exact hq)⟩
    · rw [emem_eq]
      rw [kcells_at hs h0.hrep x.S x.B (rkKey x.a.r cj), ← rk_off hkw, ← hS14]
      xsep hm

set_option maxHeartbeats 8000000 in
/-- `wm_iota__ask1`: the same question for what the short way gave, inside the frame. -/
theorem r_ask1 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hs : W.Stk) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (h : Handle) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.ask1 g h) := by
  xenter hk
  obtain ⟨h0, hf, hg, hc, hrun, hdi, hna⟩ := hpre
  have hrep := hg.st.rep
  have hok := hrep.1
  have hacc := h0.hacc.of_geom hg.st.geo
  obtain ⟨⟨vn, hvn⟩, hcj32, -⟩ := M2c.CtorView.viewE_const hok hc.vw
  have hcj0 : 0 < g.cj := (handle_bounds hok.wf hvn).1
  obtain ⟨-, -, hr2, -, hr32⟩ := ConLecheX86.Prove.Store.live_facts2 h0.hrep.1 h0.hregs.2.2.2.2.2.2.1
  have hr0 : 0 < x.a.r := Nat.lt_of_lt_of_le (by decide) hr2
  have hm32 : g.major < 2 ^ 32 := hg.live.lt32 hok.wf
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hf.h14]; exact h0.h14
  have hkw := rk_key hdi hf.h12 hcj32 hr32
  have htab := hs.krep_rks hrep
  obtain ⟨hw1, hw2⟩ := rk_wr hs hrep hacc (rkKey x.a.r g.cj)
  have hb := t_of_s hf.hsp
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := h0.harea.guard (by have := h0.hlo1; unfold cStackSlack at this; omega)
  rw [hb] at hsr hsw
  simp only [FMem0, FMem, FrameS]
  obtain ⟨o', ho⟩ : ∃ o', BitVec.ofNat 64 (16 * rkPlace (rkKey x.a.r g.cj)) = o' := ⟨_, rfl⟩
  rw [kcells_at hs hrep x.S x.B (rkKey x.a.r g.cj), ho, ← hS14]
  rw [ho, ← hS14] at hw1 hw2
  have hmiss : rkRule g.σ₁ x.a.r g.cj s.regs.rax.toBitVec.toNat = none → Run W K n x x.σ = Step W x g.view g.σ₁ := fun hq =>
    hrun.trans (sh_miss hc.headK (by rw [numA_of hna]; exact hq))
  xrun hk
  rw [rk_off hkw, ho]
  xrun hk
  ·
    rename_i he1
    have hq := rule_key htab s.regs.rax.toBitVec.toNat hr0 hr32 hcj0 fun e => beq_eq_false_iff_ne.1 he1 (BitVec.eq_of_toNat_eq (hkw.trans e.symm))
    xcut (.hav g)
    · exact ⟨h0, hf.keep W rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ⟨hg.keep W rfl rfl rfl, hmiss hq⟩, hdi, hna⟩
    · simp only [FMem0, FMem, FrameS]
      rw [kcells_at hs hrep x.S x.B (rkKey x.a.r g.cj), ho, ← hS14]
      xsep hm
  ·
    have he1 : s.regs.rdi.toBitVec <<< 32 ||| s.regs.r12.toBitVec = (hs.rks g.x₁).getD (2 * rkPlace (rkKey x.a.r g.cj)) 0#64 := by assumption
    have he2 : ((hs.rks g.x₁).getD (2 * rkPlace (rkKey x.a.r g.cj) + 1) 0#64 >>> 48 == s.regs.rax.toBitVec) = false := by assumption
    have hq := rule_num htab hr0 hr32 hcj0 ((congrArg BitVec.toNat he1).symm.trans hkw)
      fun e => beq_eq_false_iff_ne.1 he2 (BitVec.eq_of_toNat_eq ((val_na _).trans e))
    xcut (.hav g)
    · exact ⟨h0, hf.keep W rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ⟨hg.keep W rfl rfl rfl, hmiss hq⟩, hdi, hna⟩
    · simp only [FMem0, FMem, FrameS]
      rw [kcells_at hs hrep x.S x.B (rkKey x.a.r g.cj), ho, ← hS14]
      xsep hm
  ·
    have he1 : s.regs.rdi.toBitVec <<< 32 ||| s.regs.r12.toBitVec = (hs.rks g.x₁).getD (2 * rkPlace (rkKey x.a.r g.cj)) 0#64 := by assumption
    have he2 : (hs.rks g.x₁).getD (2 * rkPlace (rkKey x.a.r g.cj) + 1) 0#64 >>> 48 = s.regs.rax.toBitVec := by assumption
    have hn := (congrArg BitVec.toNat he2)
    rw [val_na] at hn
    obtain ⟨b, nf, hq, hbd, hfd, hle⟩ := rule_yes htab hr0 hr32 hcj0 ((congrArg BitVec.toNat he1).symm.trans hkw) hn
    have hlv := rule_live (hs.krep_rkLive hrep) hq
    obtain ⟨L, hL, -, hlen⟩ := hit_args hna hle
    xend
    refine ret_out W K (.fire b g.major nf) g.σ₁ g.x₁ g.φ₁ h0 hb ?_ hf.hdf ⟨rfl, rfl, rfl, rfl, hf.h14, hf.h15⟩ hf.hkept
      (hrun.trans (sh_hit hc.headK (by rw [numA_of hna]; exact hq))) ⟨(val_b _).trans hbd, hlv, sw32 hg.h13 hm32, hg.live, (val_nf _).trans hfd, L, hL, hlen⟩ hg.st hm ?_
    · rfl
    · rw [kcells_at hs hrep x.S x.B (rkKey x.a.r g.cj), ho, ← hS14]
      xent

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
