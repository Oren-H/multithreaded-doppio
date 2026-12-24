import ConLecheX86.F2.Prove.Head.ArmApp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmApp

open WmCode

section
variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
variable {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
variable {M : Except Stop ((Handle × Bool) × RState)} {n₀ : Nat}
variable {post : MachineState → Prop} {i : Nat} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
open ConLecheX86.F2.Prove.F7.Infer.Body.App (end_any)

set_option maxHeartbeats 8000000 in
/-- Another open argument: a new record in the slot, if there is room for one. -/
theorem r_rcd (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) {T : MachineState → Prop} (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region T (.rcd g f x) := by
  xenter hk
  obtain ⟨⟨⟨q₀, h⟩, hms, hv, hr, hbx, hcx, h13, h12, h8, ha0, hx0⟩, hnb⟩ := hpre
  obtain rfl := hr.rbp
  obtain ⟨-, -, h12', -⟩ := id h.head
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
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htx, hspx, hx32⟩ := nodeTag hok hvx
  obtain ⟨htf, hspf, hf32⟩ := nodeTag hok hvf
  have hx64 := ofNat64_toNat hx32
  have hf64 := ofNat64_toNat hf32
  have hbx' : s.regs.rbx.toBitVec.toNat = f := by rw [hbx, hf64]
  have hcx' : s.regs.rcx.toBitVec.toNat = x := by rw [hcx, hx64]
  have hwA := h.safe.wf
  have hrx : g.σ.store.lbr x ≤ g.σ.store.lbr g.s.t := by
    rw [ConLecheX86.Hand.Prove.Walk.LbrApp.lbr_app hok.wf hv]; exact Nat.le_max_right _ _
  obtain ⟨hsat, hge⟩ := h.safe.range hok.wf (.inl rfl)
  obtain ⟨hge, he⟩ := hge (by lia)
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec (g.s.a - 1) := ⟨h13⟩
  have ha1 := slot_wr hac (by lia) (IsSlot.here hp1)
  have ha2 := slot2_wr hac (by lia) (IsSlot2.here hp1)
  have hnx := h.hw.nx (by intro h; cases h)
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
    xcut (.full g f x)
    · exact ⟨⟨⟨q₀, h⟩, hms, hv, ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, hcx, h13, h12, h8, ha0, hx0⟩, hnb, hrm'⟩
    · simp only [Mem, KCells, StoreCells2, HwC]
      rw [← h15s]
      xsep hm
    all_goals lia
  rename_i hrm
  have hrm' : g.s.A.nx ≤ 24848 := by
    rw [hnx] at hrm
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hrm
    lia
  have hrI : RecIn g.s.A.nx := ⟨hnl, hrm', hwA.al⟩
  have hp2 : PtrRec s.regs.rbp.toBitVec g.w.nx s.regs.rbp.toBitVec g.s.A.nx := ⟨by rw [hnx]⟩
  have ha3 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w0 hp2)
  have ha4 := rec_wr (m := 4) hac hrI (by lia) (IsRec.w1 hp2)
  have ha5 := rec_wr (m := 8) hac hrI (by lia) (IsRec.w2 hp2)
  have hoe : (BitVec.setWidth 32 (s.regs.r12.toBitVec - s.regs.rbp.toBitVec)).toNat = Area.off g.s.e := by
    have he := h.safe.e
    rw [h12]; simp only [slotAt]
    rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off g.s.e) - s.regs.rbp.toBitVec = BitVec.ofNat 64 (Area.off g.s.e) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hon : (BitVec.setWidth 32 g.w.nx).toNat = g.s.A.nx := by
    rw [hnx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hov : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = x := by
    simp only [BitVec.toNat_setWidth, hcx']; lia
  have hnx' : g.w.nx + 16#64 = BitVec.ofNat 64 (g.s.A.nx + 16) := by rw [hnx, ← BitVec.ofNat_add_ofNat]
  have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = _ := (step_disp hv).trans (rApp_rec ha0 hx0 hvx (hnb vx hvx) (decide_eq_true hrm'))
  have hp := fun q hq h1 h2 h3 => pushed (q := q) (w' := { g.w with nx := g.w.nx + 16#64 }) keeps falls h hq hst h1 h2 h3
    (h.hw.next (.inl rfl) rfl (h.hw.sb (by intro h; cases h)) hnx' rfl (.inl (h.hw.c_eq (.inl rfl))) (by intro h; cases h)) hlf
    (fun i h1 h2 => by
      show (((g.s.A.newRec x g.s.e 0).setH (g.s.a - 1) 0).setP (g.s.a - 1) g.s.A.nx).h i = _
      rw [Area.h_setP (by simp only [Area.nSlots]; lia), Area.h_setH_ne _ (by lia)]; rfl) rfl
  have hmm := (hp s hr hbx h13 h12).2
  dsimp only at hmm
  xrunH hk
  ·
    rename_i htag
    rw [hbx', tag8 (by decide), htf] at htag
    obtain ⟨f', x', rfl⟩ := isApp htag
    xcut (.appL ⟨{ g.s with A := (g.s.A.newRec x g.s.e 0).setRec (g.s.a - 1) g.s.A.nx, a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, { g.w with nx := g.w.nx + 16#64 }⟩ f' x')
    · refine ⟨(hp _ ?_ ?_ ?_ ?_).1, by lia, hvf, h8⟩
      · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩
      · exact hbx
      · exact h13
      · exact h12
    · rw [hoe, hon, hov] at hm
      simp only [Mem, KCells, StoreCells2, HwC]
      rw [← h15s, area_congr (A := (g.s.A.newRec x g.s.e 0).setRec (g.s.a - 1) g.s.A.nx) (B := (((((g.s.A.setR g.s.A.nx 0 x).setR g.s.A.nx 1 (Area.off g.s.e)).setR g.s.A.nx 2 0).setR g.s.A.nx 3 0).setH (g.s.a - 1) 0).setP (g.s.a - 1) g.s.A.nx) rfl rfl]
      xsep hm
    all_goals lia
  ·
    rename_i htag
    have hna : ∀ f' x', vf ≠ .app f' x' := by
      rintro f' x' rfl
      have : BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by rw [hbx']; exact (tag8 (by decide)).mpr htf
      rw [this] at htag; simp at htag
    xcut (.dispC ⟨{ g.s with A := (g.s.A.newRec x g.s.e 0).setRec (g.s.a - 1) g.s.A.nx, a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, { g.w with nx := g.w.nx + 16#64 }⟩ vf)
    · refine ⟨(hp _ ?_ ?_ ?_ ?_).1, by lia, hvf, hna, ?_⟩
      · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩
      · exact hbx
      · exact h13
      · exact h12
      · show BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = _
        rw [hbx']; exact tag32 htf
    · rw [hoe, hon, hov] at hm
      simp only [Mem, KCells, StoreCells2, HwC]
      rw [← h15s, area_congr (A := (g.s.A.newRec x g.s.e 0).setRec (g.s.a - 1) g.s.A.nx) (B := (((((g.s.A.setR g.s.A.nx 0 x).setR g.s.A.nx 1 (Area.off g.s.e)).setR g.s.A.nx 2 0).setR g.s.A.nx 3 0).setH (g.s.a - 1) 0).setP (g.s.a - 1) g.s.A.nx) rfl rfl]
      xsep hm
    all_goals lia
end

end ConLecheX86.F2.Prove.Head.ArmApp
