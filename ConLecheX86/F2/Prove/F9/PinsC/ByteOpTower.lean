import ConLecheX86.F2.Prove.F9.PinsC.ByteOpMid

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F1.Decl (DeclCells DeclAcc)
open ConLecheX86.F2.Gen.HideBV

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

variable [XHost]

set_option hygiene false in
macro "test_call " fr:ident ppSpace h:term:max " with " a:term:max ", " hl:term:max ", " ha:term:max : tactic => `(tactic| (
  xcallHe $h with $a (frame := $fr)
  case hd => decide
  case hmem =>
    simp only [tBA, tNL, tTW, tLN, tEF, envTC, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    xnormt
    xent
  case hal => exact hal0
  case hdf => first | exact hdf | rfl
  case hargs =>
    simp only [tBA, tNL, tTW, tLN, tEF, envTC, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨h14S, h15B, $ha, $hl, by
      show x.lo.toNat + 1024 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
      omega⟩
  case hacc =>
    simp only [tBA, tNL, tTW, tLN, tEF, envTC, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hA, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))))

set_option hygiene false in
macro "test_ret " b:ident ppSpace g:ident ppSpace gr:ident ppSpace lo:ident ppSpace env:ident ppSpace hd:ident ppSpace
    hb:ident ppSpace hr:ident " from " lo0:term:max : tactic => `(tactic| (
  intro s2 _
  simp only [tBA, tNL, tTW, tLN, tEF, envTC, amCR]
  refine wpS_open2 (fun $b p hp => ?_)
  obtain ⟨σ2, $g⟩ := p
  obtain ⟨hm2, $hr, $gr⟩ := hp
  obtain ⟨$env, $hd, $hb, hσ⟩ := envTM_ok hm2
  clear hm2
  dsimp only at hσ $hd:ident $hb:ident $hr:ident $gr:ident ⊢
  subst hσ
  have $lo := A.lo_grows _ _ _ _ _ $gr $lo0))

set_option hygiene false in
macro "slot_at " j:term:max ppSpace off:term:max ppSpace g:term:max ppSpace lo:term:max ppSpace hs:ident ppSpace
    hd:ident ppSpace hn:ident " by " fact:term:max : tactic => `(tactic| (
  refine wpS_mem (fun mm hmm => ?_)
  have hHx : VHeldR A x.S x.B x.σ $g := vheld_ofR A hmm (by simp only [ACellsR]; xent)
  obtain ⟨$hs, Fx, hVx, hpox, hrax, -, -⟩ := slots_of hP $lo hHx
  obtain ⟨$hd, $hn⟩ := slot_name hpox $fact
  have hcx : X86WP.RdOK (s.regs.r14.toBitVec + $off) 4 := ac_slot (hrax hA) $j (by decide) (by rw [h14S])
  refine wpS_rd (s.regs.r14.toBitVec + $off) .W32 (($hs).getD $j 0#32)
    (rd_slot hpox hVx $j (by decide) (by rw [h14S]) (by simp only [ACellsR]; xent)) (fun hrx => ?_)
  clear hmm hHx))

section Regions

variable {A : ArmsIR} {F : Wk → EnvV → CInfoH → WM A.C.CS Unit} {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hB : ByteFacts) (hFL : NatOpCertify.FvLiftQ A)
  (hLNe : ∀ env : Env, litNameOk env uint8Name = uint8TyOk (env.find? uint8Name))
  (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
  (hNL : (natLitC T).Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
  (hLN : (litNameC T).Meets 0 (Kraken.Labels.label! "lit_name_ok"))
  (hTW : (byteTowerC T).Meets 0 (Kraken.Labels.label! "byte_tower_ok"))
  (x : AArgsR A (RecK × Nat)) (cv : CValH) (v : Handle) (N : Name) (L : List (Expr × Expr))
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (byteOpCR A F).args x t) (hacc : (byteOpCR A F).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

set_option maxHeartbeats 4000000 in
include hk hP hB hFL hEF hTW hargs hacc hal in
theorem r_tower (g : A.G) (fw : List (BitVec 64)) :
    (cuts A F x cv v N L R ra t).Region ((byteOpCR A F).Outcome 0 x R ra t) (.tower g fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept⟩, hbx, h12, hmid, hfw, ho0, hE⟩ := hpre
  obtain ⟨h14t, h15t, -, -, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  obtain ⟨hsa8, hstk8, hrsp, hwsp, hal0, h1936, hroom⟩ := mid_stack hsp hsa hneed hal
  have hef := tEF_of hP hEF
  have htw := tTW_of hP hTW
  have hH : VHeldR A x.S x.B x.σ g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  slot_at 1701 (14996#64) g hmid.lo hs1 hd1 hn1 by hB.bitVec
  xrunH hk
  test_call Fr1 hef with (⟨x.S, x.B, x.d, x.σ, g, x.lo, ⟨(hs1.getD 1701 0#32).toNat, bitVecName⟩⟩ :
    AArgsR A (Handle × Name)), hmid.lo, ⟨by simp [BitVec.toNat_setWidth]; omega, hn1, hd1⟩
  test_ret b1 g2 hg2 hlo2 env1 hdec1 hb1 hr1 from hmid.lo
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  rename_i hz1
  slot_at 1702 (15000#64) g2 hlo2 hs2 hd2 hn2 by hB.fin
  xrunH hk
  test_call Fr2 hef with (⟨x.S, x.B, x.d, x.σ, g2, x.lo, ⟨(hs2.getD 1702 0#32).toNat, finName⟩⟩ :
    AArgsR A (Handle × Name)), hlo2, ⟨by simp [BitVec.toNat_setWidth]; omega, hn2, hd2⟩
  test_ret b2 g3 hg3 hlo3 env2 hdec2 hb2 hr2 from hlo2
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  rename_i hz2
  test_call Fr3 htw with (⟨x.S, x.B, x.d, x.σ, g3, x.lo, ()⟩ : AArgsR A Unit), hlo3, trivial
  test_ret b3 g4 hg4 hlo4 env3 hdec3 hb3 hr3 from hlo3
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  rename_i hz3
  have hm2 := hmid.step hFL hg2
  have hm3 := hm2.step hFL hg3
  have e1 := hmid.test (φ := fun env => (env.find? bitVecName).isSome) hdec1 hb1
    (hr1.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz1))
  have e2 := hm2.test (φ := fun env => (env.find? finName).isSome) hdec2 hb2
    (hr2.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz2))
  have e3 := hm3.test (φ := byteTowerOk) hdec3 hb3
    (hr3.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz3))
  xcut (.stored g4 fw)
  · refine ⟨⟨hsp, h14, h15, rfl, hkept⟩, hbx, h12, hm3.step hFL hg4, hfw, ?_⟩
    refine (((hE.and e1).and e2).and e3).mono (fun env h => ?_)
    simp only [Bool.and_eq_true] at h
    rw [hmid.nN]
    exact envOk_tower hmid.o3 ho0 h.1.1.1 h.1.1.2 h.1.2 h.2
  · xnorm_at hm
    xsep hm

set_option maxHeartbeats 4000000 in
include hk hP hB hFL hEF hNL hLN hLNe hargs hacc hal in
theorem r_ofnat (g : A.G) (fw : List (BitVec 64)) :
    (cuts A F x cv v N L R ra t).Region ((byteOpCR A F).Outcome 0 x R ra t) (.ofnat g fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept⟩, hbx, h12, hmid, hfw, ho2⟩ := hpre
  obtain ⟨h14t, h15t, -, -, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  obtain ⟨hsa8, hstk8, hrsp, hwsp, hal0, h1936, hroom⟩ := mid_stack hsp hsa hneed hal
  have hef := tEF_of hP hEF
  have hnl := tNL_of hP hNL
  have hln := tLN_of hP hLN
  xrunH hk
  test_call Fr1 hnl with (⟨x.S, x.B, x.d, x.σ, g, x.lo, ()⟩ : AArgsR A Unit), hmid.lo, trivial
  test_ret b1 g2 hg2 hlo2 env1 hdec1 hb1 hr1 from hmid.lo
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  rename_i hz1
  slot_at 98 (8584#64) g2 hlo2 hs1 hd1 hn1 by hB.uint8
  xrunH hk
  test_call Fr2 hln with (⟨x.S, x.B, x.d, x.σ, g2, x.lo, ⟨(hs1.getD 98 0#32).toNat, uint8Name⟩⟩ :
    AArgsR A (Handle × Name)), hlo2, ⟨by simp [BitVec.toNat_setWidth], hn1, hd1⟩
  test_ret b2 g3 hg3 hlo3 env2 hdec2 hb2 hr2 from hlo2
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  rename_i hz2
  slot_at 35 (8332#64) g3 hlo3 hs2 hd2 hn2 by hB.mod
  xrunH hk
  test_call Fr3 hef with (⟨x.S, x.B, x.d, x.σ, g3, x.lo, ⟨(hs2.getD 35 0#32).toNat, natModName⟩⟩ :
    AArgsR A (Handle × Name)), hlo3, ⟨by simp [BitVec.toNat_setWidth]; omega, hn2, hd2⟩
  test_ret b3 g4 hg4 hlo4 env3 hdec3 hb3 hr3 from hlo3
  xrunH hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  rename_i hz3
  have hm2 := hmid.step hFL hg2
  have hm3 := hm2.step hFL hg3
  have e1 := hmid.test (φ := natLitSupported) hdec1 hb1
    (hr1.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz1))
  have e2 := hm2.test (φ := fun env => litNameOk env uint8Name) hdec2 hb2
    (hr2.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz2))
  have e3 := hm3.test (φ := fun env => (env.find? natModName).isSome) hdec3 hb3
    (hr3.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz3))
  xcut (.tower g4 fw)
  · refine ⟨⟨hsp, h14, h15, rfl, hkept⟩, hbx, h12, hm3.step hFL hg4, hfw, by omega, ?_⟩
    refine ((e1.and e2).and e3).mono (fun env h => ?_)
    simp only [Bool.and_eq_true] at h
    simp only [preTower, ho2, show ¬ (2 : Nat) = 1 by decide, ite_false, ← hLNe, h.1.1, h.1.2, h.2, Bool.and_self]
  · xnorm_at hm
    xsep hm

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
