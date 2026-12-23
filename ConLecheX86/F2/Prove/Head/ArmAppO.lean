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
theorem r_opn (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) {T : MachineState → Prop} (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region T (.opn g f x) := by
  xenter hk
  obtain ⟨⟨q₀, h⟩, hms, hv, hr, hbx, hcx, h13, h12, h8, ha0, hx0⟩ := hpre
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
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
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
  obtain ⟨hge, he⟩ := hge (by omega)
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec (g.s.a - 1) := ⟨h13⟩
  have ha1 := slot_wr hac (by omega) (IsSlot.here hp1)
  have ha2 := slot2_wr hac (by omega) (IsSlot2.here hp1)
  simp only [Mem, KCells, StoreCells2] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 3
  ·
    rename_i htag
    have hnb : ∀ j, vx ≠ .bvar j := by
      rintro j rfl
      have : BitVec.setWidth 8 (g.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) = 1#8 := by rw [hcx']; exact (tag8 (by decide)).mpr htx
      rw [this] at htag; simp at htag
    xcut (.rcd g f x)
    · exact ⟨⟨⟨q₀, h⟩, hms, hv, ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, hcx, h13, h12, h8, ha0, hx0⟩, fun v hv' j => by rw [hvx] at hv'; cases hv'; exact hnb j⟩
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
  have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = _ := (step_disp hv).trans (rApp_bvar ha0 hx0 hvx)
  have hp := fun q hq h1 h2 h3 => pushed (q := q) (w' := g.w) keeps falls h hq hst h1 h2 h3
    (h.hw.next (.inl rfl) rfl (h.hw.sb (by intro h; cases h)) (h.hw.nx (by intro h; cases h)) rfl (.inl (h.hw.c_eq (.inl rfl))) (by intro h; cases h)) hlf
    (fun i h1 h2 => Area.h_copy_ne _ (by omega) h2) rfl
  have hmm := (hp s hr hbx h13 h12).2
  dsimp only at hmm
  xstep 2
  refine wpS_rdx (v := u) ?_ ?_
  · rw [hcx']; exact (congrArg (fun z => -z) hj).trans hu.symm
  xrunH hk
  ·
    rename_i htag
    rw [hbx', tag8 (by decide), htf] at htag
    obtain ⟨f', x', rfl⟩ := isApp htag
    xcut (.appL ⟨{ g.s with A := g.s.A.copy (g.s.a - 1) (g.s.e - 1 - j), a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, g.w⟩ f' x')
    · refine ⟨(hp _ ?_ ?_ ?_ ?_).1, by omega, hvf, h8⟩
      · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩
      · exact hbx
      · exact h13
      · exact h12
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
      simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i htag
    have hna : ∀ f' x', vf ≠ .app f' x' := by
      rintro f' x' rfl
      have : BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by rw [hbx']; exact (tag8 (by decide)).mpr htf
      rw [this] at htag; simp at htag
    xcut (.dispC ⟨{ g.s with A := g.s.A.copy (g.s.a - 1) (g.s.e - 1 - j), a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, g.w⟩ vf)
    · refine ⟨(hp _ ?_ ?_ ?_ ?_).1, by omega, hvf, hna, ?_⟩
      · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩
      · exact hbx
      · exact h13
      · exact h12
      · show BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = _
        rw [hbx']; exact tag32 htf
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
      simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega
end

end ConLecheX86.F2.Prove.Head.ArmApp
