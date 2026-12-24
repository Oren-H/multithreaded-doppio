import ConLecheX86.F2.Prove.F7.WcR1EAux
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F7.WcFast
import ConLecheX86.Hand.Prove.F7.WcSlow
import ConLecheX86.Hand.Prove.F7.WcEproj
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

omit [XHost] in
/-- The entry's measure bounds the measure of a cut up to three steps past a frame entry, at the fuel `φ - 2`. -/
theorem meas_slow {φ : Nat} (hφ2 : 2 ≤ φ) (hme : (φ - 1) * 2 ^ 66 + 0 < 2 ^ 200) :
    (φ - 2) * 2 ^ 66 + 2 ^ 65 + 3 < 2 ^ 200 := by
  have e : (φ - 1) * 2 ^ 66 = (φ - 2) * 2 ^ 66 + 2 ^ 66 := by
    rw [show φ - 1 = φ - 2 + 1 by omega, Nat.add_mul, Nat.one_mul]
  have h6566 : (2 : Nat) ^ 65 + 3 < 2 ^ 66 := by decide
  rw [Nat.add_zero, e] at hme
  rw [Nat.add_assoc]
  exact Nat.lt_trans (Nat.add_lt_add_left h6566 _) hme

set_option maxHeartbeats 3200000 in
/-- The entry: `S_FUEL` counted down by two, the easy tags (return), a term of tag 5 to the walk of its spine, a
projection to `whnf_core__eproj`, a let term or a bound variable to `whnf_core__slow`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (hr4 : L.r = 4) (n : Nat)
    (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t .entry := by
  apply R1Aux.reg_of_S
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hn, htop, hlo, -⟩,
    ⟨hacc, -, harea⟩, hrs⟩ := hpre
  have hok := hrep.1
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := Whnf.live_facts hok hlive
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; omega
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗ (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
      TowerCell y.S y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · simp only [whnfCoreC, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, h14]
    xent
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < y.x.img.us.length := by omega
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [h14]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [h14]
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
    X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗
    Whnf.KRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ TowerCell y.S y.e ∗
    memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) ?_ ?_
  · rw [Whnf.KCells_eq_at _ _ h15, hrt]
    xent
  xrun hk stops ["whnf_core__fa_loop", "whnf_core__eproj", "whnf_core__slow"]
  all_goals try
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (Whnf.end_any hm (by xent))
  all_goals have hf : (BitVec.ofNat 64 y.φ).ult 2#64 = false := by assumption
  all_goals have hφ2 : 2 ≤ y.φ := ConLecheX86.Hand.Prove.F7.WcFast.fuel_ge2 hf htop'
  all_goals obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  all_goals have hme := EntryAux.meas_entry htop
  all_goals have hn0 : (y.φ - 2) * 2 ^ 66 + 2 ^ 65 + 3 < 2 ^ 200 := meas_slow hφ2 hme
  all_goals try
    have h5 : BitVec.setWidth 32 (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 5#32 := by
      assumption
    refine ?fa
  all_goals try
    have h11 : BitVec.setWidth 32 (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 11#32 := by
      assumption
    refine ?sproj
  all_goals try
    have h8 : BitVec.setWidth 32 (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 8#32 := by
      assumption
    refine ?slet
  all_goals try
    have h1 : BitVec.setWidth 32 (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 1#32 := by
      assumption
    refine ?sbvar
  case fa =>
    obtain ⟨a0, b0, rfl⟩ : ∃ a0 b0, ev = .app a0 b0 := by
      rw [hdi, Whnf.tag_val hok.arena hv] at h5
      cases ev <;> simp [tagOf] at h5 ⊢
    have hiN : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i := Whnf.zext32 hdi hi32
    rw [← R1Aux.cuts_eq_S]
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq ?_ (ConLecheX86.Hand.Prove.F7.WcFast.fa_loop W K L hk H hr4 f hbelow y R ra t hd
      (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15)
      (by rw [hrt]; exact hal) (by rw [hrt]; exact harea) hlo (by rw [hrt]; exact hrs) htop hn hφ2
      hrep hacc ⟨a0, b0, hv⟩ y.a.i 0 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl ⟨a0, b0, hv⟩ (by omega) _ ?_)
    · intro m hm
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ConLecheX86.Hand.Prove.F7.WcFast.FaMem]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hrt]
      xent
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hdi
    · exact hsi
    · exact hdx
    · exact hiN
    · rfl
    · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hn0
  case sproj =>
    obtain ⟨sn, ix, pe, rfl⟩ : ∃ sn ix pe, ev = .proj sn ix pe := by
      rw [hdi, Whnf.tag_val hok.arena hv] at h11
      cases ev <;> simp [tagOf] at h11 ⊢
    rw [← R1Aux.cuts_eq_S]
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq ?_ (ConLecheX86.Hand.Prove.F7.WcEproj.eproj W K L hk H hr4 f hbelow y R ra t hd
      (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15)
      (by rw [hrt]; exact hal) (by rw [hrt]; exact harea) hlo htop hn hφ2
      hrep hacc ⟨sn, ix, pe, hv⟩ _ ?_ ?_ ?_ ?_ ?_ ?_ _ hn0)
    · intro m hm
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ConLecheX86.Hand.Prove.F7.WcFast.FaMem]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hrt]
      xent
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hdi
    · exact hsi
    · exact hdx
  case slet =>
    rw [← R1Aux.cuts_eq_S]
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq ?_ (ConLecheX86.Hand.Prove.F7.WcSlow.slow W K L hk H hr4 f hbelow y R ra t hd
      (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15)
      (by rw [hrt]; exact hal) (by rw [hrt]; exact harea) hlo htop hn hφ2
      hrep hacc ev hv (Or.inl (LoopAux.tag_eq hok.arena hv (by decide) (by rw [← hdi]; exact h8))) _ ?_ ?_ ?_ ?_ ?_ ?_ _ hn0)
    · intro m hm
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ConLecheX86.Hand.Prove.F7.WcFast.FaMem]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hrt]
      xent
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hdi
    · exact hsi
    · exact hdx
  case sbvar =>
    rw [← R1Aux.cuts_eq_S]
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq ?_ (ConLecheX86.Hand.Prove.F7.WcSlow.slow W K L hk H hr4 f hbelow y R ra t hd
      (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15)
      (by rw [hrt]; exact hal) (by rw [hrt]; exact harea) hlo htop hn hφ2
      hrep hacc ev hv (Or.inr (LoopAux.tag_eq hok.arena hv (by decide) (by rw [← hdi]; exact h1))) _ ?_ ?_ ?_ ?_ ?_ ?_ _ hn0)
    · intro m hm
      refine SepProp.Satisfies.mono ?_ hm
      simp only [ConLecheX86.Hand.Prove.F7.WcFast.FaMem]
      rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hrt]
      xent
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hdi
    · exact hsi
    · exact hdx
  rename_i h5 h11 h8 h1
  rw [hdi] at h5 h11 h8 h1
  have he := EntryAux.easy_of_tags hok.arena hv h5 h11 h8 h1
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ y.a.i y.σ y.x (y.φ - 2) ?_ hdf hsaved hkept
    ⟨?_, ⟨Whnf.zext32 hdi hi32, hlive⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, by omega,
      fun _ _ _ => rfl⟩ ?_
  · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
    rw [hrt]
  · show (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = _
    rw [H.hKC, start_eq hv, fuel_succ, loop_easy hv he, finH_nil]
    rfl
  · refine SepProp.Satisfies.mono (Whnf.ret_cell (v := ra.toBitVec) ?_) hm
    rw [hrt, Whnf.KCells_eq_at _ _ h15]
    simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell]
    rw [h56, h64, ConLecheX86.Hand.Prove.F7.WcFast.fuel_sub2 hφ2 htop']
    xent

end ConLecheX86.F2.Prove.F7.WhnfCore
