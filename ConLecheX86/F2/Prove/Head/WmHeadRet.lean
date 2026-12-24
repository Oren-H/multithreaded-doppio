import ConLecheX86.F2.Prove.Head.WmHeadBase
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.F7.Infer.AppMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}
variable {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}

/-- The single words with the last one 0. -/
def offW (w : HmWords) : HmWords := { w with headOn := 0 }

/-- The single words but the one at `S + 3848`. -/
def othW (S : BitVec 64) (w : HmWords) : SepProp :=
  (((S + 3744#64) ↦₃₂ w.mqPlace) ∗ ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32))) ∗ ((S + 3760#64) ↦₆₄ w.deepOpen) ∗
    ((S + 3768#64) ↦₆₄ w.deepSeen) ∗ ((S + 3824#64) ↦₆₄ w.mqGate) ∗ ((S + 3832#64) ↦₆₄ w.mqCred) ∗ ((S + 3752#64) ↦₆₄ w.sumOff)

omit [XHost] in
theorem words_on (S : BitVec 64) (w : HmWords) : ConLecheX86.Hand.Kept.HmW.cells S w = (((S + 3848#64) ↦₆₄ w.headOn) ∗ othW S w) := by
  unfold ConLecheX86.Hand.Kept.HmW.cells othW; ac_rfl

omit [XHost] in
/-- The saved registers and the return cell, by the frame's lowest byte. -/
theorem saved_at (h : b = t.regs.rsp.toBitVec - 136#64) : Saved ra t =
    (((b + 136#64) ↦₆₄ ra.toBitVec) ∗ ((b + 128#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 120#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 112#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((b + 104#64) ↦₆₄ t.regs.r13.toBitVec)) := by
  subst h
  unfold Saved
  rw [show t.regs.rsp.toBitVec - 136#64 + 136#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 136#64 + 128#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 136#64 + 120#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 136#64 + 112#64 = t.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 136#64 + 104#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The frame's own words are its bytes. -/
theorem loc_region {d : Nat} {g : HG W} (h16 : g.L16.length = 4) (h32 : g.L32.length = 4) (h48 : g.L48.length = 8) : Loc b d g ⊢ memRegion b 104 := by
  have r16 := ConLecheX86.F2.Prove.F7.Infer.Body.App.words32_region g.L16 (b + 16#64) (by lia)
  have r32 := ConLecheX86.F2.Prove.F7.Infer.Body.App.words32_region g.L32 (b + 32#64) (by lia)
  have r48 := ConLecheX86.F2.Prove.F7.Infer.Body.App.words32_region g.L48 (b + 48#64) (by lia)
  rw [h16] at r16; rw [h32] at r32; rw [h48] at r48
  have e : memRegion b 104 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) (4 * 4) ∗ memRegion (b + 32#64) (4 * 4) ∗ memRegion (b + 48#64) (4 * 8) ∗
      memRegion (b + 80#64) 8 ∗ memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8 := by
    rw [show 104 = 8 + 96 from rfl, memRegion_split b 8 96 (by decide), show 96 = 8 + 88 from rfl, memRegion_split (b + BitVec.ofNat 64 8) 8 88 (by decide), show 88 = 4 * 4 + 72 from rfl,
      memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (4 * 4) 72 (by decide), show 72 = 4 * 4 + 56 from rfl,
      memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (4 * 4)) (4 * 4) 56 (by decide), show 56 = 4 * 8 + 24 from rfl,
      memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (4 * 4) + BitVec.ofNat 64 (4 * 4)) (4 * 8) 24 (by decide), show 24 = 8 + 16 from rfl,
      memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (4 * 4) + BitVec.ofNat 64 (4 * 4) + BitVec.ofNat 64 (4 * 8)) 8 16 (by decide), show 16 = 8 + 8 from rfl,
      memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (4 * 4) + BitVec.ofNat 64 (4 * 4) + BitVec.ofNat 64 (4 * 8) + BitVec.ofNat 64 8) 8 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e]
  unfold Loc
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono r16 (sepConj_mono r32 (sepConj_mono r48
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))))

omit [XHost] in
/-- The saved words are the bytes above the frame's own. -/
theorem saved_region (v1 v2 v3 v4 : BitVec 64) : ((b + 128#64) ↦₆₄ v1) ∗ ((b + 120#64) ↦₆₄ v2) ∗ ((b + 112#64) ↦₆₄ v3) ∗ ((b + 104#64) ↦₆₄ v4) ⊢ memRegion (b + 104#64) 32 := by
  have e : memRegion (b + 104#64) 32 = memRegion (b + 104#64) 8 ∗ memRegion (b + 112#64) 8 ∗ memRegion (b + 120#64) 8 ∗ memRegion (b + 128#64) 8 := by
    rw [show 32 = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide), show 24 = 8 + 16 from rfl, memRegion_split (b + 104#64 + BitVec.ofNat 64 8) 8 16 (by decide), show 16 = 8 + 8 from rfl,
      memRegion_split (b + 104#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))) ?_
  xent

theorem r_ret {k : Nat} (hk : XInfixAt code k) (hs : W.Stk) (hon : headOnS 1 y.σ = y.σ) (g : HG W) (v : Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.ret g v) := by
  xenter hk
  obtain ⟨hC, hrun, hext, hax, hlv⟩ := hpre
  have F := hC.facts
  have hsp := hC.rsp
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [F.h14]; exact F.acc.1.1
  have hfr : WrOK (t.regs.rsp.toBitVec - 136#64) 144 := by
    have hn : hNeed = 131072 := rfl
    have hneed := hC.ent.need
    exact (StackArea.guard (slack := 136) hC.ent.area (show y.lo.toNat + 136 ≤ t.regs.rsp.toBitVec.toNat by lia)).2
  rw [← hC.fr, ← hsp] at hfr
  have hrd := RdOK.of_wr hfr
  unfold HMem
  rw [saved_at hC.fr, hs.kcells_sw, words_on, ← hsp, ← F.h14]
  xrun hk
  xend
  have hT := t.regs.rsp.toBitVec.isLt
  have htop := F.top
  have hx : KCells (KView.withEnv W) y.S y.B (hs.setSws g.x (offW (hs.sws g.x))) = ((hs.kRestSw y.S y.B g.x ∗ othW y.S (hs.sws g.x)) ∗ ((y.S + 3848#64) ↦₆₄ 0#64)) := by
    rw [hs.kcells_setSws, words_on, show othW y.S (offW (hs.sws g.x)) = othW y.S (hs.sws g.x) from rfl, show (offW (hs.sws g.x)).headOn = 0#64 from rfl]
    ac_rfl
  refine rmC.out_ret (KView.withEnv W) (if v = 0 then none else some v) (headOnS 0 g.σ) (hs.setSws g.x (offW (hs.sws g.x))) g.φ ?_ hC.df ⟨rfl, rfl, rfl, rfl, hC.r14, hC.r15⟩ Kept.intro
    ⟨?_, ?_, ?_, hC.geom.trans (hs.kgeom_setSws _ (KGeom.refl _)), hext, hC.fuel, hC.pads⟩ ?_
  · show s.regs.rsp.toBitVec + 144#64 = _
    rw [hsp, hC.fr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show wmHeadHF2 y.fe (num y.fe) (K y.fe n y.e) y.a.P y.a.d y.a.nk y.σ = _
    unfold wmHeadHF2
    rw [ConLecheX86.Prove.F7.RM.bind_ok (show headOnM 1 y.σ = .ok ((), y.σ) from congrArg (fun z => (Except.ok ((), z) : Except Stop (Unit × RState))) hon),
      ConLecheX86.Prove.F7.RM.bind_ok (show headFormHF2 y.fe (num y.fe) (K y.fe n y.e) y.a.d y.a.P y.a.nk y.σ = .ok (v, g.σ) from hrun)]
    rfl
  · by_cases h0 : v = 0
    · rw [ite_eq_left h0]; exact hax.trans h0
    · rw [ite_eq_right h0]; exact ⟨hax, hlv.resolve_left h0⟩
  · have h1 := hs.krep_setSws (offW (hs.sws g.x)) hC.rep
    have h2 : headOnS 0 g.σ = { g.σ with hm := { g.σ.hm with w := offW (hs.sws g.x) } } := by
      rw [← hs.krep_sw hC.rep]; rfl
    rw [h2]; exact h1
  · have ebt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 := by rw [hsp, hC.fr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e136 : memRegion s.regs.rsp.toBitVec 136 = memRegion s.regs.rsp.toBitVec 104 ∗ memRegion (s.regs.rsp.toBitVec + 104#64) 32 := memRegion_split _ 104 32 (by decide)
    have hlow : y.lo.toNat + 136 ≤ t.regs.rsp.toBitVec.toNat := by
      have hn : hNeed = 131072 := rfl
      have hneed := hC.ent.need
      lia
    have ebn : t.regs.rsp.toBitVec.toNat - 136 = s.regs.rsp.toBitVec.toNat := by rw [hsp]; lia
    rw [hx, memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 136) hlow, show t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec by rw [ebt]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ebn, e136,
      show memRegion t.regs.rsp.toBitVec 8 = memRegion (s.regs.rsp.toBitVec + 136#64) 8 by rw [ebt]]
    rw [F.h14] at hm
    have h1 : m ⊨ (Loc s.regs.rsp.toBitVec y.a.d g ∗ (((s.regs.rsp.toBitVec + 128#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 112#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ t.regs.r13.toBitVec)) ∗ ((s.regs.rsp.toBitVec + 136#64) ↦₆₄ ra.toBitVec)) ∗
        (((y.S + 3848#64) ↦₆₄ 0#64) ∗ (hs.kRestSw y.S y.B g.x ∗ othW y.S (hs.sws g.x)) ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) := by
      xsep hm
    have h2 := SepProp.Satisfies.mono (sepConj_mono_left (sepConj_mono (loc_region hC.l16 hC.l32 hC.l48) (sepConj_mono (saved_region _ _ _ _) (pointsTo64_memRegion _ _)))) h1
    simp only [emp_sepConj]
    xsep h2

end

end ConLecheX86.F2.Prove.Head.WmHead
