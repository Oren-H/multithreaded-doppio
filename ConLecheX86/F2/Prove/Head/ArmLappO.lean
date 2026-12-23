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
theorem r_opn (hk : XInfixAt code i) {T : MachineState → Prop} (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region T (.opn g f x) := by
  xenter hk
  obtain ⟨⟨⟨q₀, h⟩, hms, hv, hr, hbx, h12, h8, ha0⟩, hcx, h13, hlp, hx0⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
  obtain ⟨-, -, hlf, hlx, -⟩ := nodeApp hok hv
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  obtain ⟨htx, hspx, hx32⟩ := nodeTag hok hvx
  have hx64 := ofNat64_toNat hx32
  have hcx' : s.regs.rcx.toBitVec.toNat = x := by rw [hcx, hx64]
  have hwA := h.safe.wf
  have h13' : s.regs.r13.toBitVec - 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a - 1) := by rw [h13, slotAt_pred (by omega)]
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g.s.a := ⟨h13⟩
  have ha1 := slot_wr hac (by omega) (IsSlot.pred hp1 (by omega))
  have ha2 := slot2_wr hac (by omega) (IsSlot2.pred hp1 (by omega))
  have hlw := h.hw.l rfl
  have hpush : ∀ q, Rg t s.regs.rbp.toBitVec q → q.regs.rbx = s.regs.rbx → q.regs.r12 = s.regs.r12 → q.regs.r8 = s.regs.r8 →
      Push L hs K C wm n y t s.regs.rbp.toBitVec M n₀ g f x q := fun q hq h1 h2 h3 =>
    ⟨⟨q₀, h⟩, hms, hv, hq, by rw [h1]; exact hbx, by rw [h2]; exact h12, by rw [h3]; exact h8, ha0⟩
  have hrx : g.σ.store.lbr x ≤ g.σ.store.lbr g.s.t := by
    rw [ConLecheX86.Hand.Prove.Walk.LbrApp.lbr_app hok.wf hv]; exact Nat.le_max_right _ _
  obtain ⟨hsat, hge⟩ := h.safe.range hok.wf (.inr rfl)
  obtain ⟨hge, he⟩ := hge (by omega)
  simp only [Mem, KCells, StoreCells2] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 3
  ·
    rename_i htag
    have hnb : ∀ j, vx ≠ .bvar j := by
      rintro j rfl
      have : BitVec.setWidth 8 (g.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) = 1#8 := by rw [hcx']; exact (tag8 (by decide)).mpr htx
      rw [this] at htag; simp at htag
    xcut (.rec0 g f x)
    · exact ⟨hpush _ ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ rfl rfl rfl, hcx, h13,
        fun hrm => (step_ldisp hv).trans (rLapp_rec ha0 hlp hx0 hvx hnb hrm), fun hrm => (step_ldisp hv).trans (rLapp_rec_full ha0 hlp hx0 hvx hnb hrm)⟩
    · simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega
  rename_i htag
  rw [hcx', tag8 (by decide), htx] at htag
  obtain ⟨j, rfl⟩ := isBvar htag
  obtain ⟨hj, hspj⟩ := nodeBvar hok hvx
  have hjr : j + 1 ≤ g.σ.store.lbr g.s.t := by
    have h1 : g.σ.store.lbr x = min (j + 1) satLbr := by simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hok.wf hvx, hdrOf, lbrSucc]
    clear hx0 hge
    revert h1 hsat hrx
    generalize satLbr = z
    intro h1 h2 h3
    omega
  obtain ⟨u, hu⟩ : ∃ u, u = -BitVec.ofNat 64 j := ⟨_, rfl⟩
  have hp2 := ptrIdx_var h12 (show j + 1 ≤ g.s.e by omega)
  rw [← hu] at hp2
  have ha3 := RdOK.of_wr (slot_wr hac (by omega) (IsSlot.idx hp2))
  have ha4 := RdOK.of_wr (slot2_wr hac (by omega) (IsSlot2.idx hp2))
  xstep 2
  refine wpS_rdx (v := u) ?_ ?_
  · rw [hcx']; exact (congrArg (fun z => -z) hj).trans hu.symm
  clear hWr hRd hu
  xrunH hk
  xcut (.next g f x (g.s.A.copy (g.s.a - 1) (g.s.e - 1 - j)) g.w)
  · exact ⟨hpush _ ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ rfl rfl rfl, h13', (step_ldisp hv).trans (rLapp_bvar ha0 hlp hx0 hvx),
      h.hw.next (.inr rfl) rfl (h.hw.sb (by decide)) (h.hw.nx (by decide)) rfl (.inl (h.hw.c_eq (.inr rfl))) (fun _ => hlw),
      fun i h1 h2 => Area.h_copy_ne _ (by omega) h2, rfl⟩
  · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
    simp only [Mem, G.put, KCells, StoreCells2]
    rw [← h15s]
    xsep hm
  all_goals omega

end

end ConLecheX86.F2.Prove.Head.ArmLapp
