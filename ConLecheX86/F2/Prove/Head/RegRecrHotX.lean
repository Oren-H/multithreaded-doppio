import ConLecheX86.F2.Prove.Head.RegRecrHotSet
import ConLecheX86.F2.Prove.UwL.RCBase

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
set_option maxHeartbeats 4000000 in
theorem r_x {k : Nat} (hc : XInfixAt code_wm_run k) (hWh : HotNote hs wm) {post : MachineState → Prop} {g : G W} {r : RcA}
    {q₀ : MachineData} {n₀ : Nat} (h : Facts L hs K C wm n y t b M .recr g q₀) (hx : RcFix y g r) (g' : G W) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.x g') := by
  xenter hc
  obtain ⟨hS, h12, hax, hbx, hwt, hstep⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have ea : g'.s.a = g.s.a := by rw [hS.s]
  have esb : g'.s.sb = g.s.sb := by rw [hS.s]
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hS.way.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc hS.way.geom).1.2.1
  have hwt' : r.mI + 1 < g'.s.sb - g'.s.a := by rw [ea, esb]; exact hwt
  have hhp : g'.s.A.hp.length = 2048 := hS.awf.hp
  have hrh : RdOK (s.regs.rbp.toBitVec + 128#64) (4 * g'.s.A.hp.length) := by
    rw [hhp]
    exact RdOK.of_wr (hacb.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; decide))
  have ea1 : s.regs.r13.toBitVec + s.regs.rax.toBitVec * BitVec.ofNat 64 _root_.Kraken.X64.Width.W8.bytes + (-4 : Int64).toBitVec =
      s.regs.rbp.toBitVec + 128#64 + BitVec.ofNat 64 (4 * (g.s.a + r.mI)) := by
    rw [show BitVec.ofNat 64 _root_.Kraken.X64.Width.W8.bytes = 1#64 from rfl, BitVec.mul_one, neg4, ← BitVec.sub_eq_add_neg]
    exact slot_down hS.r13 hax (by omega) (by decide)
  have hmem1 : Mem y R ra t s.regs.rbp.toBitVec g' = Mem y R ra t s.regs.rbp.toBitVec g' := rfl
  conv at hmem1 =>
    lhs
    simp only [Mem, KCells, StoreCells2, AreaC]
    rw [← hr15]
  have ed0 : g'.s.A.hp.getD (g.s.a + r.mI) 0#32 = BitVec.ofNat 32 (g'.s.A.h (g.s.a + r.mI)) := by
    rw [Area.h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hd32 : g'.s.A.h (g.s.a + r.mI) < 2 ^ 32 := (g'.s.A.hp.getD (g.s.a + r.mI) 0#32).isLt
  have hy : ∀ (q : MachineData) (P : DataMem → Prop) (g2 : G W), RcS K C wm n y t s.regs.rbp.toBitVec g r g2 q → q.regs.r12 = s.regs.r12 → q.regs.rax = s.regs.rax →
      wmStepF2 L (runP K C n y) .recr g.s g.σ = rcBack (runP K C n y) g2.s r g2.σ → (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g2) →
      ExitS (fun a s' => Runs a s' ((rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r).Tgt ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post n₀) 14000))
        (Kraken.Labels.label! "wm_run__rec_y") q P := fun q P g2 h1 h2 h3 h4 hP =>
    exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.y g2) rfl fun m hm =>
      ⟨⟨{ h1 with way := h1.way.upd _ _ rfl rfl rfl rfl rfl h1.way.note }, by show q.regs.r12.toBitVec = _; rw [h2]; exact h12, by show q.regs.rax.toBitVec = _; rw [h3]; exact hax, h4⟩,
        hP m hm, by show 9500 < 14000; decide⟩
  obtain ⟨X, hX⟩ := hS.slots (g.s.a + r.mI) (by omega) (by omega)
  rw [← hmem1]
  xstep 1
  refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem (ea := s.regs.rbp.toBitVec + 128#64 + BitVec.ofNat 64 (4 * (g.s.a + r.mI)))
    (ea1 ▸ X86WP.AddrEq.base_idx_disp)
    (X86WP.Heap.MemRd.of_words32_in (vs := g'.s.A.hp) (off := 4 * (g.s.a + r.mI)) (by xent)
      (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega) (by omega) (by omega)) (by xacc))) X86WP.WrM.reg32 ?_
  rw [show 4 * (g.s.a + r.mI) / 4 = g.s.a + r.mI by omega, ed0]
  obtain ⟨d, hdd⟩ : ∃ d, d = g'.s.A.h (g.s.a + r.mI) := ⟨_, rfl⟩
  have hda : g'.s.A.h (g'.s.a + r.mI) = d := by rw [ea]; exact hdd.symm
  rw [← hdd] at hd32 ed0 ⊢
  xstep 2
  ·
    rename_i h0
    have h0 : d = 0 := by
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat] at h1
      exact (Nat.mod_eq_of_lt hd32).symm.trans h1
    exact hy _ _ g' (hS.regs rfl rfl rfl rfl rfl rfl) rfl rfl (hstep.trans (rcHot_none rHot_off)) (fun m hm => hmem1 ▸ hm)
  rename_i h0
  have h0 : d ≠ 0 := by intro e; rw [e] at h0; exact absurd h0 (by decide)
  have hlx : LiveE g'.σ.store d := by
    rw [hdd] at h0 ⊢
    cases hX with
    | node _ _ hd _ => exact live_of_dec (by rw [hd]; rfl)
    | rcd _ h0' _ _ _ => exact absurd h0' h0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlx
  obtain ⟨htb, -, -, hdu, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hv
  have hdl : d < g'.x.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hdu
  have edz : BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := zx32_nat hd32
  have edn : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))
  have hdl' : (BitVec.ofNat 64 d).toNat < g'.x.img.us.length := by rw [edn]; exact hdl
  rw [edz]
  xstep 2
  ·
    exact hy _ _ g' (hS.regs rfl rfl rfl rfl rfl rfl) rfl rfl (hstep.trans (rcHot_none rHot_off)) (fun m hm => hmem1 ▸ hm)
  ·
    rename_i h9
    rw [edn] at h9
    exact absurd ((ConLecheX86.F2.Prove.UwL.tag8_iff (c := 255) htb (by decide)).mp h9) (tag_noHot v)

end

end ConLecheX86.F2.Prove.Head
