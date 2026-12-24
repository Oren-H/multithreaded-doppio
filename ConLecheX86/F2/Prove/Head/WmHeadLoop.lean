import ConLecheX86.F2.Prove.Head.WmHeadArg
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat)

/-- At a term with a loose variable there is no form: the answer is `Q`. -/
theorem steps_whole {n : Nat} {y : KArgs (KView.withEnv W) HA} {Q E : Handle} {ts vs : List Handle} {j : Nat} {σ : RState} (h0 : σ.store.lbr E ≠ 0) :
    stepsM K num n y Q ts vs j E σ = .ok (Q, σ) := by
  have h1 : headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) j E σ = .ok (none, σ) := by
    cases j <;> rw [headLoopHF2] <;> show (if σ.store.lbr E ≠ 0 then _ else _ : RM _) σ = _ <;> rw [ite_eq_left h0] <;> rfl
  unfold stepsM
  exact rm_bind h1

/-- No step is left: `E` is the last term. -/
theorem steps_zero {n : Nat} {y : KArgs (KView.withEnv W) HA} {Q E : Handle} {ts vs : List Handle} {σ : RState} (h0 : σ.store.lbr E = 0) :
    stepsM K num n y Q ts vs 0 E σ = headEndHF2 y.a.d Q ts vs (some E) σ := by
  have h1 : headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) 0 E σ = .ok (some E, σ) := by
    rw [headLoopHF2]
    show (if σ.store.lbr E ≠ 0 then _ else _ : RM _) σ = _
    rw [ite_eq_right (fun h => h h0)]; rfl
  unfold stepsM
  exact rm_bind h1

/-- The memory from the frame's own register. -/
theorem HMem_rbp {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {q : BitVec 64} (h : q = b) (g : HG W) :
    HMem y R ra t b g = HMem y R ra t q g := by rw [h]

set_option maxHeartbeats 1600000 in
/-- **`wm_head__loop`.** -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (hcf : CtxFree (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData)
    (b : BitVec 64) (g : HG W) (Q E : Handle) (ts vs : List Handle) (j : Nat) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.loop g Q E ts vs j) := by
  xenter hk
  obtain ⟨hC, hO, hj, hw8, hcore⟩ := hpre
  have hok := hC.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hO.liveE
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hC.r15]; exact hC.ent.h15
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := hb15 ▸ (hC.ent.acc.of_geom hC.geom).1.2.1
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hb : s.regs.r12.toBitVec.toNat + 2 < g.x.img.us.length := by rw [hO.r12]; omega
  have hwb : WrOK s.regs.rbp.toBitVec 136 := by rw [hC.rbp]; exact hC.wr
  rw [HMem_rbp hC.rbp]
  simp only [HMem, KCells, StoreCells2, Loc]
  rw [← hb15]
  have hj64 : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  have hw8n : g.w8.toNat = j := by rw [hw8]; exact hj64
  xrun hk
  ·
    rename_i h
    have h0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hv (by rw [← hO.r12]; exact h)
    obtain ⟨hC', hX⟩ := hC.back hcf
    xcut (.whole { g with σ := putCtx g.σ y.σ.store.ctx } Q)
    · exact ⟨hC'.same rfl rfl hC.df rfl rfl, hcore.trans (under_ok (steps_whole K num h0)), hX, hO.rbx, hO.binds.liveR⟩
    · rw [HMem_rbp hC.rbp]
      simp only [HMem, KCells, StoreCells2, Loc]
      rw [← hb15]
      xsep hm
    · show 1 < 100 + 32 * j
      omega
  ·
    rename_i h0 h
    have h0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hv (by rw [← hO.r12]; exact h0)
    have hj0 : j = 0 := by
      simp only [BitVec.ult, hw8n, BitVec.toNat_ofNat, decide_eq_true_eq] at h
      omega
    subst hj0
    xcut (.close { g with w8 := g.w8 - 1#64 } Q E ts vs)
    · exact ⟨(hC.words hC.l48 (g.w8 - 1#64) g.w80 g.w88).same rfl rfl hC.df rfl rfl, hO.words g.L48 (g.w8 - 1#64) g.w88 rfl rfl,
        hcore.trans (under_congr (steps_zero K num h0))⟩
    · rw [HMem_rbp hC.rbp]
      simp only [HMem, KCells, StoreCells2, Loc]
      rw [← hb15]
      xsep hm
  ·
    rename_i h0 h _ _
    have h0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hv (by rw [← hO.r12]; exact h0)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
      simp only [BitVec.ult, hw8n, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
      exact ⟨j - 1, by omega⟩
    have hw8' : g.w8 - 1#64 = BitVec.ofNat 64 j' := by rw [hw8, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    have hE32 : E < 2 ^ 32 := hh32
    xcut (.arg { g with w8 := g.w8 - 1#64 } Q E ts vs j' E [] 0)
    · refine ⟨(hC.words hC.l48 (g.w8 - 1#64) g.w80 g.w88).same rfl rfl hC.df rfl rfl, hO.words g.L48 (g.w8 - 1#64) g.w88 rfl rfl, by omega, hw8',
        ⟨Nat.zero_le _, List.drop_eq_nil_of_le (Nat.le_of_eq hC.l48), fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩,
        hO.liveE, h0, h0, by first | trivial | exact Nat.le_refl _, by first | trivial | rfl, ?_, by first | trivial | rfl, by first | trivial | rfl, ?_, hcore⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = E
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hO.r12]; omega
      · show s.regs.rbp.toBitVec + 80#64 = _
        rw [hC.rbp]; rfl
    · rw [HMem_rbp hC.rbp]
      simp only [HMem, KCells, StoreCells2, Loc]
      rw [← hb15]
      xsep hm
    · show 100 + 32 * j' + 31 - 0 < 100 + 32 * (j' + 1)
      omega

end

end ConLecheX86.F2.Prove.Head.WmHead
