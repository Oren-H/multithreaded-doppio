import ConLecheX86.F2.Prove.Head.WmHeadC
import ConLecheX86.F2.Prove.F7.Infer.BindOut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (FvN bend_any)
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out (close_store)

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}

/-- A handle through a 32-bit move. -/
theorem zxH {r : BitVec 64} {x : Nat} (h : r.toNat = x) (hx : x < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = x := by
  simp only [BitVec.toNat_setWidth]; omega

/-- **What the frame's place gives**: it is writable, the stack stands on 16 bytes, a callee's area lies below. -/
theorem Core.room {n : Nat} {y : KArgs (KView.withEnv W) HA} {t : MachineData} {b : BitVec 64} {g : HG W} {s : MachineData} (h : Core n y t b g s) :
    b.toNat + 136 = t.regs.rsp.toBitVec.toNat ∧ y.lo.toNat + hNeed ≤ b.toNat + 136 ∧ b.toNat % 16 = 0 ∧ WrOK b 136 ∧ StackArea y.lo (b - 8#64) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have hn := h.ent.need
  have hal := h.ent.al
  obtain ⟨-, ha2, ha3⟩ := h.ent.area
  have hN : hNeed = 131072 := rfl
  have hb : b.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    rw [h.fr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hb8 : (b - 8#64).toNat = b.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hb, by omega, by omega, ha3.within (by rw [BitVec.toNat_sub]; omega), ⟨by omega, by omega, ha3.within ?_⟩⟩
  rw [BitVec.sub_self, hb8]; show 0 + _ ≤ _; omega

set_option maxHeartbeats 2000000 in
/-- `wm_head__close`. -/
theorem r_close {k : Nat} (hk : XInfixAt code k) (n : Nat) {nab : Nat} (hnab : nab + 144 ≤ hNeed)
    (hcl : (ctxCloseC (KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "ctx_close")) (hcf : CtxFree (KView.withEnv W))
    (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : HG W) (Q E : Handle) (ts vs : List Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.close g Q E ts vs) := by
  xenter hk
  obtain ⟨hC, hO, hcore⟩ := hpre
  obtain ⟨hbN, hlo, hal, hw, harea⟩ := hC.room
  obtain ⟨hent, hsp, hbp, hfr, hdf, h14, h15, hrep, hG, hX, hφ, hX_pk, l16, l32, l48⟩ := id hC
  obtain ⟨hB, hne, hw80, hbx, h12, hlE⟩ := id hO
  subst hbp
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hent.h14
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hent.h15
  have hN : hNeed = 131072 := rfl
  have hE32 : E < 2 ^ 32 := hlE.lt32 hrep.1.wf
  have hv4 := hB.le4
  have hv1 : 1 ≤ vs.length := by
    rcases Nat.eq_zero_or_pos vs.length with h | h
    · exact absurd (List.length_eq_zero_iff.1 h) hne
    · exact h
  have hd : (BitVec.ofNat 64 y.a.d).toNat = y.a.d := by rw [BitVec.toNat_ofNat]; have := hent.d64; omega
  have hvn : (BitVec.ofNat 64 vs.length).toNat = vs.length := by rw [BitVec.toNat_ofNat]; omega
  simp only [HMem, Loc, hw80]
  xrun hk
  xcallKF2 hcl with ({ y with x := g.x, σ := g.σ, φ := g.φ, a := (⟨E, y.a.d, vs⟩ : CA) } : KArgs (KView.withEnv W) CA) (frame := F1)
  case hxi => trivial
  case hxf => exact hB.nest.nest
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zxH h12 hE32, hd, hvn, hlE⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hent.top
  case htop => exact Nat.le_trans hφ hent.top
  case hlo => exact hent.slack
  case hneed => show y.lo.toNat + nab + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; omega
  case hacc => exact hent.acc.of_geom hG
  case hxacc => trivial
  case harea => rw [hsp]; exact harea
  case hal => rw [hsp]; exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' h14 h15 Kept.intro (bend_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    obtain ⟨hr1, hl1⟩ := hres1
    replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
    have hstep := close_store hm1
    simp only [KAt]
    rw [hsp]
    xrun hk
    xcut (.lams { g with σ := σ1, x := x1, φ := φ1 } Q ts vs vs.length v1)
    case pre =>
      refine ⟨⟨hent, hsp, rfl, hfr, rfl, h14, h15, hrep1, hG.trans hgeo1, hX.snoc hext1, Nat.le_trans hφ1 hφ, KPadsKept.transC hX (.of_ext hext1) hX_pk hpk1, l16, l32, l48⟩,
        ⟨hB.liveR.ext hext1, hB.tlen, hv4, hB.tw, hB.vw, fun a ha => (hB.tlive a ha).ext hext1, fun a ha => (hB.vlive a ha).ext hext1,
          hB.nest.step (hcf.strict hrep) hstep hext1, fun h => absurd h hne⟩, hv1, Nat.le_of_eq hB.tlen.symm, hl1, hbx, hvn, hr1, ?_⟩
      rw [hcore, List.take_of_length_le (Nat.le_of_eq hB.tlen)]
      exact under_bind hm1
    case mem =>
      simp only [HMem, Loc, hw80]
      xsep hm
    case meas => show 10 + vs.length < 50; omega

/-- `wm_head__whole`. -/
theorem r_whole {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : HG W) (Q : Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.whole g Q) := by
  xenter hk
  obtain ⟨hC, hcore, hx, hbx, hlQ⟩ := hpre
  have hQ32 : Q < 2 ^ 32 := hlQ.lt32 hC.rep.1.wf
  xrun hk
  xcut (.ret g Q)
  case pre => exact ⟨{ hC with rsp := hC.rsp }, hcore, hx, zxH hbx hQ32, Or.inr hlQ⟩
  case mem => exact hm

/-- `wm_head__none`. -/
theorem r_none {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : HG W) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.none g) := by
  xenter hk
  obtain ⟨hC, hcore, hx⟩ := hpre
  xrun hk
  xcut (.ret g 0)
  case pre => exact ⟨{ hC with rsp := hC.rsp }, hcore, hx, trivial, Or.inl trivial⟩
  case mem => exact hm

end

end ConLecheX86.F2.Prove.Head.WmHead
