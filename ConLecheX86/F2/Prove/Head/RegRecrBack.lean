import ConLecheX86.F2.Prove.Head.RegRecrBase
import ConLecheX86.F2.Prove.Head.RegConst

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem r_y {k : Nat} (hc : XInfixAt code_wm_run k) (hcal : Callees W K C lr wm n y) {post : MachineState → Prop} (hpost : EndsAt t R post) {g : G W} {r : RcA}
    {q₀ : MachineData} {n₀ : Nat} (h : Facts L hs K C wm n y t b M .recr g q₀) (hx : RcFix y g r) (g' : G W) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.y g') := by
  xenter hc
  obtain ⟨hS, h12, hax, hstep⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hma := hx.args
  have ea : g'.s.a = g.s.a := by rw [hS.s]
  have esb : g'.s.sb = g.s.sb := by rw [hS.s]
  obtain ⟨hsp, hwo, hdl⟩ := hp_at (b := s.regs.rbp.toBitVec) hS.awf (show g.s.a + r.mI < 1024 by omega) (r := slotAt s.regs.rbp.toBitVec (g.s.a + r.mI)) rfl hacb
  have hro := RdOK.of_wr hwo
  have g0 : 0 < (g'.s.A.hp.drop (g.s.a + r.mI)).length := by omega
  have edi : s.regs.r13.toBitVec + s.regs.rax.toBitVec - 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a + r.mI) := by
    rw [hS.r13, hax]; unfold slotAt Area.off
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hmem1 : Mem y R ra t s.regs.rbp.toBitVec g' = Mem y R ra t s.regs.rbp.toBitVec g' := rfl
  conv at hmem1 =>
    lhs
    simp only [Mem, AreaC]
    rw [hsp]
  have ed0 : (g'.s.A.hp.drop (g.s.a + r.mI)).getD 0 0#32 = BitVec.ofNat 32 (g'.s.A.h (g.s.a + r.mI)) := by
    rw [getD_drop, Nat.add_zero, Area.h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hh32 : g'.s.A.h (g.s.a + r.mI) < 2 ^ 32 := (g'.s.A.hp.getD (g.s.a + r.mI) 0#32).isLt
  obtain ⟨X, hX⟩ := hS.slots (g.s.a + r.mI) (by omega) (by omega)
  rw [← hmem1]
  xstep 2
  rw [edi]
  xstep 3
  all_goals rw [ed0] at *
  ·
    rename_i hne
    have hne : g'.s.A.h (g.s.a + r.mI) ≠ 0 := by intro e; rw [e] at hne; exact absurd hne (by decide)
    have hlx : LiveE g'.σ.store (g'.s.A.h (g.s.a + r.mI)) := by
      cases hX with
      | node _ _ hd _ => exact live_of_dec (by rw [hd]; rfl)
      | rcd _ h0 _ _ _ => exact absurd h0 hne
    have hforce : (runP K C n y).C.force g'.s.A (g'.s.a + r.mI) g'.σ = .ok ((g'.s.A.h (g.s.a + r.mI), g'.s.A), g'.σ) := by
      rw [ea, hcal.forceF, wmForceH_eqF2, ite_eq_left hne]; rfl
    refine exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.m g' (g'.s.A.h (g.s.a + r.mI))) rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, ?_, hlx, hstep.trans (rcBack_force hforce)⟩, by show m ⊨ Mem y R ra t s.regs.rbp.toBitVec g'; rw [← hmem1]; exact hm, by show 9000 < 9500; decide⟩
    show BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.h (g.s.a + r.mI))) = _
    exact zx32_nat hh32
  ·
    refine wpS_force (ra := ra) (R := R) hcal h (g' := g') (hS.way.upd g'.s g'.w rfl rfl rfl rfl rfl hS.way.note) hS.awf (by xtgt) (by rw [← hmem1]; exact entails_refl _) (i := g.s.a + r.mI) rfl
      (by rw [esb]; exact hX) hpost (fun _ _ h => Runs.done (Or.inl (Or.inl h))) ?_
    intro s1 x1 A1 nt1 σ1 im1 φ1 hf1 hB1 hd1 hx1 hA1 hax1 w1 hφ1
    xrun hc stops ["wm_run__rec_m"]
    refine exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.m _ x1) rfl fun m hm =>
      ⟨⟨hS.force hB1 (w1.upd _ _ rfl rfl rfl rfl rfl w1.note) rfl, h12, zx32_eax hax1, live_of_dec (by rw [hd1]; rfl),
        hstep.trans (rcBack_force (by rw [ea]; exact hf1))⟩, hm, by show 9000 < 9500; decide⟩

end

end ConLecheX86.F2.Prove.Head
