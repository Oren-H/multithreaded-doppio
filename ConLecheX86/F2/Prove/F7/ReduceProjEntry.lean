import ConLecheX86.F2.Prove.F7.ReduceProjStep
import ConLecheX86.Hand.Prove.F7.KTailNext
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.ProjLit

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceProj
open_if_ns ConLecheX86.Prove

section Region

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- The entry region: the guard, then `c`'s tag; a literal of bytes (tag 10) goes to `lit_proj` with the call's own
registers and stack, anything else to the join with `c` itself. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) {nd : Nat} (hnd : nd ≤ cStackSlack)
    (hlp : (litProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "lit_proj"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hdn, hlive⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hok := hrep.1
  have hwf := hok.wf
  have hc32 := by
    first | exact hlive.lt32 hok.wf2 | exact hlive.lt32 hwf
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hdn
  obtain ⟨vn, hvn⟩ := node_of_decodeN' hN
  have hsn32 := (handle_bounds hwf hvn).2
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨-, -, -, hcu, -⟩ := live_facts2 hok hev
  have hu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e ev)
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hdxl : s.regs.rdx.toBitVec.toNat + 3 ≤ x.x.img.us.length := by omega
  simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  ·
    rename_i htag
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    rw [hdx] at htag
    xcut (.join x.x x.σ x.φ x.a.c)
    · refine ⟨?_, hdf, hkept, hsaved, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, h14, h15, ?_, ?_, hφn, hφt, hlim,
        hacc, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl,
        start_of_tag hok.arena hlive htag, hlive, hdi, hsi, hdx, vn, hvn⟩
      · rw [← hsp]
      · rw [← hsp]; exact hal
      · rw [← hsp]; exact hge
      · rw [← hsp]; exact harea
    · simp only [BodyMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  rename_i htag
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  rw [hdx] at htag
  obtain ⟨w, rfl⟩ := ConLecheX86.F2.Prove.F7.ProjLit.strLit_of_tag hok.arena hev htag
  refine ConLecheX86.Hand.Prove.F7.KTailNext.tail_exit_next _ hlp x x.x x.σ x.φ (⟨x.a.sn, x.a.i, x.a.c, w⟩ : LPA)
    (fun st h => Or.inl h) ?_ hsp hsaved hdf hal ?_ ⟨hacc, trivial, harea⟩ (core_lit hev)
    (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) rfl rfl rfl
  · intro mm hmm
    simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    xsep hmm
  · refine ⟨h14, h15, ⟨hdi, hsi, hdx, hdn, hev⟩, hrep, hφt, hφt, hlim, ?_⟩
    show x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat; omega

set_option maxHeartbeats 8000000 in
/-- The join region: the walk's start at `e'` (`r9`, the count 0 in `r10`), then `e'`'s tag: an application goes to
the walk's body, anything else to the head. -/
theorem r_join {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat) (e' : Handle) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.join x1 σ1 φ1 e') := by
  xenter hk
  have hmid := hpre
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep1, hgeo1, hext1,
    hφ1, hext1_pk, hm1', hlv1, hbx, h12, h13, vn, hvn1⟩ := hpre
  have hok1 := hrep1.1
  have hwf1 := hok1.wf
  have hv32 : e' < 2 ^ 32 := by
    first | exact hlv1.lt32 hrep1.1.wf2 | exact hlv1.lt32 hwf1
  have hacc1 := hacc.of_geom hgeo1
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hlv1
  obtain ⟨-, -, -, hcu, -⟩ := live_facts2 hok1 hev
  have hu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e ev)
  have hRd : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hacc1.1.2.1
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = e' := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h13, Nat.mod_eq_of_lt hv32,
      Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
  have hzi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3 ≤ x1.img.us.length := by
    rw [hzx]; omega
  simp only [BodyMem, KCells, StoreCells2]
  rw [← h15]
  xrun hk
  ·
    have h5f := ‹(BitVec.setWidth 8 (x1.img.us.getD _ 0#32) == 5#8) = false›
    rw [hzx] at h5f
    have ht5 := tag8_not hok1.arena hev (by decide) h5f
    xcut (.head x1 σ1 φ1 e' e' [])
    · refine ⟨⟨hmid, hzx, rfl, rfl, rfl, hlv1, by simp⟩, ?_⟩
      intro f a hfa
      rw [hev] at hfa
      cases hfa
      exact ht5 rfl
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · have : @LT.lt Nat _ e' (2 ^ 32) := hv32
      show @LT.lt Nat _ (2 ^ 42 + (e' : Nat)) (2 ^ 63)
      omega
  ·
    have h5 := ‹BitVec.setWidth 8 (x1.img.us.getD _ 0#32) = 5#8›
    rw [hzx] at h5
    have ht5 := tag8_is hok1.arena hev (by decide) h5
    obtain ⟨f, a, rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff ev).mp ht5
    xcut (.walk x1 σ1 φ1 e' e' [])
    · exact ⟨⟨hmid, hzx, rfl, rfl, rfl, hlv1, by simp⟩, f, a, hev⟩
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · have : @LT.lt Nat _ e' (2 ^ 32) := hv32
      show @LT.lt Nat _ (2 ^ 42 + (e' : Nat)) (2 ^ 63)
      omega

end Region

end ConLecheX86.F2.Prove.F7.ReduceProj
