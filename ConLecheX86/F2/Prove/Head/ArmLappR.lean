import ConLecheX86.F2.Prove.Head.ArmLapp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmLapp

open WmCode

section
variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
variable {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
variable {M : Except Stop ((Handle × Bool) × RState)} {n₀ : Nat}
variable {post : MachineState → Prop} {i : Nat}

set_option maxHeartbeats 8000000 in
/-- A new record in the slot; without room the levels go into the head. -/
theorem r_rcd {k0 : Nat} (hk0 : XInfixAt code_wm_run k0) (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (g : G W) (f x L' : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.rcd g f x L') := by
  xenter hk
  obtain ⟨⟨⟨q₀, h⟩, hms, hv, hr, hbx, h12, h8, ha0⟩, hcx, h13, h9, hL32, hstR, hstC⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact h.acc.1.2.1
  obtain ⟨-, -, hlf, hlx, -⟩ := nodeApp hok hv
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  obtain ⟨htx, hspx, hx32⟩ := nodeTag hok hvx
  have hx64 := ofNat64_toNat hx32
  have hcx' : s.regs.rcx.toBitVec.toNat = x := by rw [hcx, hx64]
  have hwA := h.safe.wf
  have h13' : s.regs.r13.toBitVec - 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a - 1) := by rw [h13, slotAt_pred (by lia)]
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g.s.a := ⟨h13⟩
  have ha1 := slot_wr hac (by lia) (IsSlot.pred hp1 (by lia))
  have ha2 := slot2_wr hac (by lia) (IsSlot2.pred hp1 (by lia))
  have hlw := h.hw.l rfl
  have hpush : ∀ q, Rg t s.regs.rbp.toBitVec q → q.regs.rbx = s.regs.rbx → q.regs.r12 = s.regs.r12 → q.regs.r8 = s.regs.r8 →
      Push L hs K C wm n y t s.regs.rbp.toBitVec M n₀ g f x q := fun q hq h1 h2 h3 =>
    ⟨⟨q₀, h⟩, hms, hv, hq, by rw [h1]; exact hbx, by rw [h2]; exact h12, by rw [h3]; exact h8, ha0⟩
  have hnx := h.hw.nx (by decide)
  have hnh := hwA.hi
  have hnl := hwA.lo
  simp only [Area.recHi] at hnh
  simp only [Mem, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 4
  ·
    rename_i hrm
    have hrm' : g.s.A.room = false := by
      rw [hnx] at hrm
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hrm
      refine decide_eq_false ?_
      simp only [Area.recHi]; lia
    refine exit_out (conv_exit hk0 keeps falls hend hlv g h hms g.s.c (hstC hrm') ?_ (fun m' hm' => ?_))
    · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15, hbx, h13, h12⟩
    show SepProp.Satisfies _ _
    simp only [Mem, G.cw, KCells, StoreCells2, HwC, ← h.hw.c_eq (.inr rfl)]
    rw [← h15s]
    xsep hm'
  rename_i hrm
  have hrm' : g.s.A.nx ≤ 24848 := by
    rw [hnx] at hrm
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hrm
    lia
  have hst := hstR (decide_eq_true hrm')
  have hrI : RecIn g.s.A.nx := ⟨hnl, hrm', hwA.al⟩
  have hp2 : PtrRec s.regs.rbp.toBitVec g.w.nx s.regs.rbp.toBitVec g.s.A.nx := ⟨by rw [hnx]⟩
  have ha3 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w0 hp2)
  have ha4 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w1 hp2)
  have ha5 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w2 hp2)
  have ha6 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w3 hp2)
  have hoe : (BitVec.setWidth 32 (s.regs.r12.toBitVec - s.regs.rbp.toBitVec)).toNat = Area.off g.s.e := by
    have he := h.safe.e
    rw [h12]; simp only [slotAt]
    rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off g.s.e) - s.regs.rbp.toBitVec = BitVec.ofNat 64 (Area.off g.s.e) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hon : (BitVec.setWidth 32 g.w.nx).toNat = g.s.A.nx := by
    rw [hnx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hov : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = x := by
    simp only [BitVec.toNat_setWidth, hcx']; lia
  have hol : (BitVec.setWidth 32 s.regs.r9.toBitVec).toNat = L' := by
    rw [h9, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hL32
  have hnx' : g.w.nx + 16#64 = BitVec.ofNat 64 (g.s.A.nx + 16) := by rw [hnx, ← BitVec.ofNat_add_ofNat]
  xrunH hk
  xcut (.next g f x ((g.s.A.newRec x g.s.e L').setRec (g.s.a - 1) g.s.A.nx) { g.w with nx := g.w.nx + 16#64 })
  · refine ⟨hpush _ ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ rfl rfl rfl, h13', hst,
      h.hw.next (.inr rfl) rfl (h.hw.sb (by decide)) hnx' rfl (.inl (h.hw.c_eq (.inr rfl))) (fun _ => hlw), fun i h1 h2 => ?_, rfl⟩
    show (((g.s.A.newRec x g.s.e L').setH (g.s.a - 1) 0).setP (g.s.a - 1) g.s.A.nx).h i = _
    rw [Area.h_setP (by simp only [Area.nSlots]; lia), Area.h_setH_ne _ (by lia)]; rfl
  · rw [hoe, hon, hov, hol] at hm
    simp only [Mem, G.put, KCells, StoreCells2, HwC]
    rw [← h15s, area_congr (A := (g.s.A.newRec x g.s.e L').setRec (g.s.a - 1) g.s.A.nx)
      (B := (((((g.s.A.setR g.s.A.nx 0 x).setR g.s.A.nx 1 (Area.off g.s.e)).setR g.s.A.nx 2 0).setR g.s.A.nx 3 L').setH (g.s.a - 1) 0).setP (g.s.a - 1) g.s.A.nx) rfl rfl]
    xsep hm
  all_goals lia

end

end ConLecheX86.F2.Prove.Head.ArmLapp
