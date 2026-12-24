import ConLecheX86.F2.Prove.Head.WmIotaEntry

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

/-- `cmpl $1, %r11d`: equal is the call of `prepare_major`. -/
theorem way_slow {y : Way} {v : BitVec 64} (h : v.toNat = y.num) (h1 : BitVec.setWidth 32 v = 1#32) : y = .slow := by
  have e := congrArg BitVec.toNat h1
  rw [BitVec.toNat_setWidth, h] at e
  cases y with
  | slow => rfl
  | _ => exact absurd e (by simp [Way.num])

/-- Above: the raw major is ready. -/
theorem way_have {y : Way} {v : BitVec 64} (h : v.toNat = y.num) (h1 : BitVec.ult 1#32 (BitVec.setWidth 32 v) = true) :
    ∃ h' cj usj cvj nP nF ind, y = .have0 h' cj usj cvj nP nF ind := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, h, decide_eq_true_eq] at h1
  cases y with
  | have0 h' cj usj cvj nP nF ind => exact ⟨h', cj, usj, cvj, nP, nF, ind, rfl⟩
  | _ => exact absurd h1 (by simp [Way.num])

/-- Below: the tests. -/
theorem way_tests {y : Way} {v : BitVec 64} (h : v.toNat = y.num) (h1 : (BitVec.setWidth 32 v == 1#32) = false) (h2 : BitVec.ult 1#32 (BitVec.setWidth 32 v) = false) :
    y = .prep := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, h, decide_eq_false_iff_not] at h2
  cases y with
  | prep => rfl
  | slow =>
    have e : v = 1#64 := BitVec.eq_of_toNat_eq h
    rw [e] at h1; exact absurd h1 (by decide)
  | have0 => exact absurd (by simp [Way.num]) h2

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
/-- `wm_iota__peel`: one product a round; behind the last one the way that `r11` says. -/
theorem r_peel {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (y : Way) (j h : Nat) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.peel y j h) := by
  xenter hk
  obtain ⟨h0, hf, h13, h11, hyr, hrun, hrax, hrcx, hj1, hjm, hlive, hpeel⟩ := hpre
  have hrep := h0.hrep
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ h0.hacc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hrb : s.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hfp := fun s' => FP.keep W (x := x) (t := t) (s := s) (s' := s') hf
  simp only [FMem0, FMem, KCells, StoreCells2]
  rw [← hB15]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hlast : ∀ dom body, v = .forallE dom body → j' = 0 → Run W K n x x.σ = y.rest W K n x x.σ := by
    intro dom body hvb hj0
    subst hvb hj0
    refine hrun.trans (peeled_yes ?_)
    rw [hpeel]
    show (match x.σ.store.viewE? h with
      | some (.forallE _ b) => Red.peelPisS x.σ.store 0 b
      | _ => none).isSome = true
    rw [hv]
    rfl
  have hz : s.regs.rcx.toBitVec = 1#64 → j' = 0 := fun e => by
    rw [e] at hrcx; simp only [BitVec.toNat_ofNat] at hrcx; omega
  xrun hk
  ·
    rename_i hne
    rw [hrax] at hne
    have hnf := IotaRecA.tag_ne7 htag hne
    have hpf : (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = false := by
      rw [hpeel]
      unfold Red.peelPisS
      rw [hv]
      cases v with
      | forallE a b => exact absurd rfl (hnf a b)
      | _ => rfl
    xcut (.none x.σ x.x x.φ)
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, SP.start W h0.toEA, hrun.trans (peeled_no hpf)⟩
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (2 ^ 69) (j' + 1))
  ·
    rename_i h7 hr1
    rw [hrax] at h7
    obtain ⟨dom, body, rfl⟩ := IotaRecA.tag_eq7 htag h7
    have hpk : x.x.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 body := hfl1.2
    obtain ⟨hdw, hbw, hld, hlb⟩ := ConLecheX86.Prove.F7.IotaRecA.forall_kids2 hrep.1.wf hv
    have hj2 : j' ≠ 0 := by
      intro h0; subst h0
      have : s.regs.rcx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [hrcx]; rfl)
      rw [this] at hr1; exact absurd hr1 (by decide)
    xcut (.peel y j' body)
    · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h13, h11, Way.regs_keep W hyr rfl rfl, hrun, ?_, ?_, by omega, by omega, hlb, ?_⟩
      · exact IotaRecA.ld_hi hrax hpk (Nat.lt_trans hbw hh32)
      · show (s.regs.rcx.toBitVec - 1#64).toNat = j'
        rw [BitVec.toNat_sub, hrcx]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hpeel]
        show (match x.σ.store.viewE? h with
          | some (.forallE _ b) => Red.peelPisS x.σ.store j' b
          | _ => none) = _
        rw [hv]
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · show 2 ^ 69 + j' < 2 ^ 69 + (j' + 1)
      exact Nat.lt_succ_self _
  ·
    have h7 : BitVec.setWidth 8 (x.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 7#8 := by assumption
    rw [hrax] at h7
    obtain ⟨dom, body, hvb⟩ := IotaRecA.tag_eq7 htag h7
    have hr := hlast dom body hvb (hz (by assumption))
    have hy : y = .slow := way_slow h11 (by assumption)
    subst hy
    xcut .slow
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h13, hr⟩
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (2 ^ 69) (j' + 1))
  ·
    have h7 : BitVec.setWidth 8 (x.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 7#8 := by assumption
    rw [hrax] at h7
    obtain ⟨dom, body, hvb⟩ := IotaRecA.tag_eq7 htag h7
    have hr := hlast dom body hvb (hz (by assumption))
    obtain ⟨h', cj, usj, cvj, nP, nF, ind, rfl⟩ := way_have h11 (by assumption)
    xcut (.have0 h' cj usj cvj nP nF ind)
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h13, Way.regs_keep W hyr rfl rfl, hr⟩
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (2 ^ 69) (j' + 1))
  ·
    have h7 : BitVec.setWidth 8 (x.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 7#8 := by assumption
    rw [hrax] at h7
    obtain ⟨dom, body, hvb⟩ := IotaRecA.tag_eq7 htag h7
    have hr := hlast dom body hvb (hz (by assumption))
    have hy : y = .prep := way_tests h11 (by assumption) (by assumption)
    subst hy
    xcut .prep
    · exact ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h13, hr⟩
    · simp only [FMem0, FMem, KCells, StoreCells2]
      rw [← hB15]
      xsep hm
    · exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (2 ^ 69) (j' + 1))

set_option maxHeartbeats 8000000 in
/-- `wm_iota__have0`: the raw major is ready: its constructor's record. -/
theorem r_have0 {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData)
    (h cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind : Handle) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.have0 h cj usj cvj nP nF ind) := by
  xenter hk
  obtain ⟨h0, hf, h13, ⟨hc, h9, hna⟩, hrun⟩ := hpre
  have hrep := h0.hrep
  have hok := hrep.1
  have hacc := h0.hacc
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hf.h14]; exact h0.h14
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ hacc.1.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hc.vw
  have hrb : s.regs.r9.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  obtain ⟨⟨vn, hvn⟩, hcj32, hcju⟩ := M2c.CtorView.viewE_const hok hc.vw
  obtain ⟨hl5, hlw⟩ := link_unit hok hvn
  have hRD : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat = cj := by
    rw [h9]; exact (congrArg (fun v => (BitVec.setWidth 64 v).toNat) hcju).trans (zx32 hcj32)
  have hb4 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat + 4 < x.x.img.us.length := by
    rw [hRD]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hl5
  have hER := hrep.2.2.1.1
  have hw0 : ConLecheX86.F2.Prove.Env.nw x.x.img.us cj ≠ 0 := fun e => by
    have h1 := ConLecheX86.F2.Prove.Env.findH_none hER hvn e
    rw [hc.fd] at h1; cases h1
  obtain ⟨c, hfB, hfV, hcrc⟩ := findH_P hER hvn hw0
  obtain rfl := Option.some.inj (hc.fd.symm.trans hfB)
  obtain ⟨u, hu⟩ : ∃ u, x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32 = u := ⟨_, rfl⟩
  have hun : u.toNat = ConLecheX86.F2.Prove.Env.nw x.x.img.us cj := by rw [← hu, hRD]; exact hlw
  have hml : LiveE x.σ.store x.a.m := h0.hregs.2.2.2.2.2.1
  have hfp := fun s' => FP.keep W (x := x) (t := t) (s := s) (s' := s') hf
  obtain ⟨Rest, hES⟩ := env_split s.regs.r14.toBitVec x.x.env
  have henvE : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = EnvCells s.regs.r14.toBitVec x.x.env := rfl
  simp only [FMem0, FMem, KCells, StoreCells2]
  rw [← hB15, ← hS14, henvE, hES]
  xrun hk
  xcut (.hav ⟨x.σ, x.x, x.φ, x.a.m, cj, usj, cvj, nP, nF, ind⟩)
  · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ⟨⟨SP.start W h0.toEA, hml, h13, ?_, ⟨h, hc.fn, hc.vw⟩, hrep.2.2.1.names.find hfV⟩, hrun⟩, hRD, hna⟩
    exact ⟨ConLecheX86.F2.Prove.Env.nw x.x.img.us cj, Or.inl ⟨by first | exact link_addr (hu ▸ hun) | exact link_addr hun, rfl, hcrc⟩⟩
  · simp only [FMem0, FMem, KCells, StoreCells2]
    rw [← hB15, ← hS14, henvE, hES]
    xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.WmIota
