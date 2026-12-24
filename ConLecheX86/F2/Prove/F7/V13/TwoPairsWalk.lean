import ConLecheX86.F2.Prove.F7.V13.TwoPairsDown
import ConLecheX86.Hand.Prove.F5.HeadWalk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.V13.DefeqLazy (IsApp InMemR lazyNeC)
open ConLecheX86.F2.Prove.F5.Spine (live_facts app_kids app_of_tag not_app_of_tag unit_zext appFnS_app appArgsAccS_app)

namespace ConLecheX86.F2.Prove.F7.V13.TwoPairs
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem push_room {x : KArgs V HHD} {t : MachineData} {dw b0 sp : BitVec 64} {ps : List (Handle × Handle)} (hf : Fix V x t dw b0) (hsp : sp = b0 - BitVec.ofNat 64 (8 * ps.length))
    (hfit : 8 * ps.length ≤ b0.toNat) (hlim : ps ≠ [] → x.lim.toNat ≤ b0.toNat - 8 * ps.length + 8) :
    sp.toNat = b0.toNat - 8 * ps.length ∧ x.lo.toNat + 8 ≤ sp.toNat ∧ WrOK (sp - 8#64) 8 ∧
      memRegion x.lo (sp.toNat - x.lo.toNat) = memRegion (sp - 8#64) 8 ∗ memRegion x.lo ((sp - 8#64).toNat - x.lo.toNat) := by
  obtain ⟨-, -, hwA⟩ := hf.area
  have hlo := hf.lo
  have hl := hf.lim
  have hb0 := b0.isLt
  have hslack : cStackSlack = 331776 := rfl
  rw [hslack] at hl
  have hbn : (b0 - 8#64).toNat = b0.toNat - 8 := by clear hwA; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hbn] at hwA
  have hn : sp.toNat = b0.toNat - 8 * ps.length := by clear hwA; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hlo8 : x.lo.toNat + 8 ≤ sp.toNat := by
    by_cases h0 : ps = []
    · rw [hn, h0]; simpa using hlo
    · have := hlim h0; lia
  have hn8 : (sp - 8#64).toNat = sp.toNat - 8 := by clear hwA; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsl := sp.isLt
  refine ⟨hn, hlo8, ?_, by rw [memRegion_split_below (n := 8) hlo8, hn8]⟩
  have h := hwA.sub (sp.toNat - 8 - x.lo.toNat) 8 (by lia)
  have e : x.lo + BitVec.ofNat 64 (sp.toNat - 8 - x.lo.toNat) = sp - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hn8, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rwa [e] at h

variable (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH) (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)
  {T : MachineState → Prop}

set_option maxHeartbeats 4000000 in
theorem r_walk {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hT : ∀ st, (lazyNeC V K PI LDS LR n).Outcome 0 x R ra t st → T st)
    (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (hfix : Fix V x t dw b0) (c d : Handle) (A B : List Handle) :
    (cuts V K n x R ra t σ0 y0 φ0 aw bw dw b0).Region T (.walk c d A B) := by
  xenter hk
  obtain ⟨N, hstk, hA, hB, hlen, ⟨f, u, hvc⟩, ⟨g, v, hvd⟩, hdi, hsi⟩ := hpre
  have hok := N.rep.1
  obtain ⟨-, ⟨hc1, hc2⟩, hcl, hch, -⟩ := live_facts hok hvc
  obtain ⟨-, ⟨hd1, hd2⟩, hdl, hdh, -⟩ := live_facts hok hvd
  obtain ⟨-, -, -, hlu⟩ := app_kids hok.wf hvc
  obtain ⟨-, -, -, hlv⟩ := app_kids hok.wf hvd
  have hu32 : u < 2 ^ 32 := LiveE.lt32 hok.wf2 hlu
  have hv32 : v < 2 ^ 32 := LiveE.lt32 hok.wf2 hlv
  have hacc := hfix.acc.of_geom N.geo
  have hS' : s.regs.r14.toBitVec = x.S := by rw [N.r14]; exact hfix.cells.1
  have hB' : s.regs.r15.toBitVec = x.B := by rw [N.r15]; exact hfix.cells.2
  have hrB : RdOK s.regs.r15.toBitVec (4 * y0.img.us.length) := by rw [hB']; exact hacc.1.2.1
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc.1.1
  have hrS := RdOK.of_wr hwS
  have hc1' : y0.img.us.getD (c + 1) 0#32 = BitVec.ofNat 32 f := hc1
  have hc2' : y0.img.us.getD (c + 2) 0#32 = BitVec.ofNat 32 u := hc2
  have hd2' : y0.img.us.getD (d + 2) 0#32 = BitVec.ofNat 32 v := hd2
  have hb1 : s.regs.rdi.toBitVec.toNat + 2 < y0.img.us.length := by lia
  have hb2 : s.regs.rsi.toBitVec.toNat + 2 < y0.img.us.length := by lia
  have hb0 := b0.isLt
  have hslack : cStackSlack = 331776 := rfl
  have hroom := hfix.lim
  have hlo := hfix.lo
  obtain ⟨hrn, hlo8, hw8, hsplit⟩ := push_room V hfix hstk.sp hstk.fit hstk.lim
  simp only [PMem, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [kc_split, ← hB', ← hS', hsplit, memRegion_zero]
  generalize hW : ((b0 - BitVec.ofNat 64 (8 * (Dif A B).length)) ↦₆₄* pws (Dif A B)) = W
  have huw : y0.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 u := by rw [hdi]; exact hc2'
  have hvw : y0.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 v := by rw [hsi]; exact hd2'
  have hinj : ∀ {p q : Nat}, p < 2 ^ 32 → q < 2 ^ 32 → BitVec.ofNat 32 p = BitVec.ofNat 32 q → p = q := fun hp hq h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; lia
  xrun hk
  ·
    rename_i h
    have huv : u = v := hinj hu32 hv32 (huw.symm.trans (h.trans hvw))
    subst huv
    xcut (.down c d (u :: A) (u :: B))
    · refine ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, ⟨f, g, u, u, A, B, rfl, rfl, hvc, hvd, hA, hB⟩, ?_, by rw [List.length_cons, List.length_cons, hlen], hdi, hsi⟩
      rw [dif_same]
      exact ⟨hstk.sp, hstk.fit, hstk.lim⟩
    · simp only [PMem, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [dif_same, kc_split, ← hB', ← hS', hsplit, memRegion_zero, hW]
      xsep hm
    · show b0.toNat + 3 + (3 * c + 1) < b0.toNat + 3 + (3 * c + 2); lia
  ·
    xend
    first | refine Or.inl (hT _ ?_) | refine hT _ ?_
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted N.r14 N.r15 N.df N.kept (by xanyL hm)
  ·
    rename_i hnu hnl _ _ _
    have huv : u ≠ v := fun e => by
      subst e
      rw [huw, hvw, beq_self_eq_true] at hnu
      exact absurd hnu (by decide)
    have hl : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at hnl; lia
    have e8 : s.regs.rsp.toBitVec - 8#64 = b0 - BitVec.ofNat 64 (8 * ((u, v) :: Dif A B).length) := by
      rw [hstk.sp, List.length_cons]; clear hl hrn hlo8 hnl; have := hstk.fit; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e0 : s.regs.rsp.toBitVec - 8#64 + 8#64 = b0 - BitVec.ofNat 64 (8 * (Dif A B).length) := by rw [hstk.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcut (.down c d (u :: A) (v :: B))
    · refine ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, ⟨f, g, u, v, A, B, rfl, rfl, hvc, hvd, hA, hB⟩, ?_, by rw [List.length_cons, List.length_cons, hlen], hdi, hsi⟩
      rw [dif_ne huv]
      refine ⟨e8, ?_, fun _ => ?_⟩
      · rw [List.length_cons]; have := hstk.fit; lia
      · rw [List.length_cons]; have := hstk.fit; lia
    · simp only [PMem, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [dif_ne huv, ← e8, show pws ((u, v) :: Dif A B) = pw (u, v) :: pws (Dif A B) from rfl, pointsToWords64_cons, e0, hW, kc_split, ← hB', ← hS', memRegion_zero]
      rw [huw, hvw] at hm
      unfold pw
      xsep hm
    · show b0.toNat + 3 + (3 * c + 1) < b0.toNat + 3 + (3 * c + 2); lia

end ConLecheX86.F2.Prove.F7.V13.TwoPairs
