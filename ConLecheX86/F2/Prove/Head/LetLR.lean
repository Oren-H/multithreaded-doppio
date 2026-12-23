import ConLecheX86.F2.Prove.Head.LetL

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.LamL

open WmCode

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)

variable {L hs K C n y R ra t b g}
variable {T : MachineState → Prop} {M : Except Stop ((Handle × Bool) × RState)} {i : Nat} {wm : WMem (KView.withEnv W)}
variable {post : MachineState → Prop} {n₀ : Nat}

omit [XHost] in
/-- The mark of the level names in a node's first word. -/
theorem bit9 {w : BitVec 32} : w &&& 512#32 = 0#32 ↔ w.toNat / 2 ^ 9 % 2 = 0 := by
  rw [show (512#32 : BitVec 32) = BitVec.twoPow 32 9 by decide, BitVec.and_twoPow, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : w.toNat / 2 ^ 9 % 2 = 1
  · simp only [h, decide_true, ite_true]
    exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨fun _ => by omega, fun _ => by first | rfl | trivial⟩

set_option maxHeartbeats 8000000 in
/-- The let's entry: the room, the step, the value's record. -/
theorem r_let (hk : XInfixAt code i) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y)) {q₀ : MachineData}
    {kW : Nat} (hkW : XInfixAt WmCode.code_wm_run kW) (hend : EndsAt t R post)
    (hlvC : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "wm_lv"))
    (h : Facts L hs K C wm n y t b M .ldisp g q₀) (hms : wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1) (v bd : Handle) :
    (cuts L K C n y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.lett v bd) := by
  xenter hk
  obtain ⟨hr, hbx, h13, h12, ty, hv⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hlow := h.run.low
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hc4 := h.safe.c
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
  obtain ⟨hlbr, hlbr16⟩ := nodeLbr hok hv
  have hr16 : rng g < 65536 := hlbr16
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hvv, hbd, hlv, hlb, hsp8⟩ := nodeLet hok hv
  obtain ⟨vv, hvv'⟩ := Option.isSome_iff_exists.mp hlv
  obtain ⟨htgv, hspv, hv32⟩ := nodeTag hok hvv'
  obtain ⟨hlbv, hlbv16⟩ := nodeLbr hok hvv'
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have hsbw := h.hw.sb (by intro h; cases h)
  have hnx := h.hw.nx (by intro h; cases h)
  have hcw := h.hw.c_eq (.inr rfl)
  have hv64 := ofNat64_toNat hv32
  simp only [Mem, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 2
  refine wpS_rdx (v := BitVec.ofNat 64 (rng g)) ?_ ?_
  · exact rangeW (by rw [hbx']; exact hlbr)
  xstep 15
  ·
    rename_i hroom
    rw [hsbw, h13, let_need _ hab, slot_room hac.2 hlow (by omega) (by omega)] at hroom
    simp only [decide_eq_true_eq] at hroom
    have hst : wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) { g.s with c := g.s.c } g.σ := (step_ldisp hv).trans (rLlet_conv (.inl (fun hh => by have h9 : g.s.sb - g.s.a + 1 + rng g ≤ g.s.a := hh.1; omega)))
    refine exit_out (conv_exit hkW hkp hfl hend hlvC g h hms g.s.c hst ?_ (fun m' hm' => ?_))
    · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15, hbx, h13, h12⟩
    simp only [Mem, KCells, StoreCells2, HwC, G.cw]
    rw [← h15s, ← hcw]
    xsep hm'
  ·
    rename_i _ hrec
    rw [hnx] at hrec
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hrec
    have hnh := h.safe.wf.hi
    simp only [Area.recHi] at hnh
    have hst : wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) { g.s with c := g.s.c } g.σ := (step_ldisp hv).trans (rLlet_conv (.inl (fun hh => by have := hh.2; simp only [Area.recHi] at this; omega)))
    refine exit_out (conv_exit hkW hkp hfl hend hlvC g h hms g.s.c hst ?_ (fun m' hm' => ?_))
    · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15, hbx, h13, h12⟩
    simp only [Mem, KCells, StoreCells2, HwC, G.cw]
    rw [← h15s, ← hcw]
    xsep hm'
  ·
    rename_i _ _ hz
    have hc0 : g.s.c = 0 := by
      rw [hcw] at hz
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hz
      omega
    have hst : wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) g.s g.σ := (step_ldisp hv).trans (rLlet_conv (.inr hc0))
    refine exit_out (conv0_exit hkW hkp hfl hend hlvC g h hms hc0 hst ?_ (g.w.c - 1#64) (fun m' hm' => ?_))
    · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15, hbx, h13, h12⟩
    simp only [Mem, KCells, StoreCells2, HwC, G.cw]
    rw [← h15s]
    xsep hm'
  rename_i hroom hrec hz
  rw [hsbw, h13, let_need _ hab, slot_room hac.2 hlow (by omega) (by omega)] at hroom
  simp only [decide_eq_false_iff_not, Nat.not_lt] at hroom
  have hnh := h.safe.wf.hi
  have hnl := h.safe.wf.lo
  simp only [Area.recHi] at hnh
  rw [hnx] at hrec
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hrec
  have hrm : g.s.A.nx ≤ 24848 := by omega
  have hrI : RecIn g.s.A.nx := ⟨hnl, hrm, h.safe.wf.al⟩
  have hc0 : g.s.c ≠ 0 := by
    intro hc0
    rw [hcw, hc0] at hz
    exact absurd hz (by decide)
  have hcw' : g.w.c - 1#64 = BitVec.ofNat 64 (g.s.c - 1) := by
    rw [hcw]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hst := (step_ldisp (L := L) (P := runP K C n y) hv).trans (rLlet_go (v := v) (b := bd) hroom hrm hc0)
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g.s.a := ⟨h13⟩
  have hp2 : PtrRec s.regs.rbp.toBitVec g.w.nx s.regs.rbp.toBitVec g.s.A.nx := ⟨by rw [hnx]⟩
  have ha2 := slot2_wr hac (by omega) (IsSlot2.pred hp1 (by omega))
  have ha3 := rec_wr (m := 4) hac hrI (by omega) (IsRec.w0 hp2)
  have ha4 := rec_wr (m := 4) hac hrI (by omega) (IsRec.w1 hp2)
  have ha5 := rec_wr (m := 8) hac hrI (by omega) (IsRec.w2 hp2)
  have hwA := h.safe.wf
  have hL32 : g.s.L < 2 ^ 32 := by
    obtain ⟨⟨T, T', V, X, hT, -, hL, -⟩, -⟩ := h.safe.at'
    exact lvS_lt h.rep.1.wf hL
  rw [hcw']
  refine wpS_rcx (v := BitVec.ofNat 64 v) ?_ ?_
  · rw [hbx']; exact zext hvv
  xstep 4
  ·
    rename_i hlp0
    have hlp : g.σ.store.hasLP v = true := by
      have h1 := nodeLP hok hvv'
      rw [hv64] at hlp0
      rcases hh : g.σ.store.hasLP v with _ | _
      · rw [hh] at h1
        exact absurd (bit9.mpr h1) (by simpa using hlp0)
      · rfl
    rw [hlp] at hst
    simp only [letA, ite_eq_right (show ¬ (true = false ∧ g.σ.store.lbr v = 0) by simp), ite_true] at hst
    have hl9 : BitVec.setWidth 64 (BitVec.setWidth 32 g.w.l) = BitVec.ofNat 64 g.s.L := by
      rw [h.hw.l rfl]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL32]
    xcut (.letRec g.s.L v bd)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, h12, hsbw, rfl, by rw [h13, slotAt_pred (by omega)], rfl, hnx, hl9, hL32, hv32, hroom, hrm, ⟨ty, hv⟩, hst⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc]
      rw [← h15s]
      xsep hm
    all_goals omega
  rename_i hlp0
  have hlp : g.σ.store.hasLP v = false := by
    have h1 := nodeLP hok hvv'
    rw [hv64] at hlp0
    rw [bit9.mp hlp0] at h1
    rcases hh : g.σ.store.hasLP v with _ | _
    · rfl
    · rw [hh] at h1; exact absurd h1 (by decide)
  rw [hlp] at hst
  simp only [letA, true_and, Bool.false_eq_true, ite_false] at hst
  xstep 3
  ·
    rename_i hz0
    have hz0' : g.σ.store.lbr v = 0 := by rw [← hlbv, ← range0, ← hv64]; exact hz0
    rw [ite_eq_left hz0'] at hst
    xcut (.letPut g.s.A (wc g) v bd)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, h12, hsbw, rfl, by rw [h13, slotAt_pred (by omega)], rfl, hv32, hroom, hwA, ⟨ty, v, hv⟩,
        g.s.A.setH (g.s.a - 1) v, rfl, rfl, hwA.setH _ _, ⟨fun i h1 h2 => Area.h_setH_ne _ (by omega), rfl⟩, hst, h.hw.next (.inr rfl) rfl hsbw hnx rfl (.inl rfl) (fun _ => h.hw.l rfl)⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i hz0
    have hz0' : g.σ.store.lbr v ≠ 0 := by
      intro h0
      rw [← hlbv, ← range0, ← hv64] at h0
      rw [h0] at hz0; simp at hz0
    rw [ite_eq_right hz0'] at hst
    xrun hk stops ["wm_run__llet_rec"]
    xcut (.letRec 0 v bd)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, h12, hsbw, rfl, by rw [h13, slotAt_pred (by omega)], rfl, hnx, by first | rfl | trivial, by decide, hv32, hroom, hrm, ⟨ty, hv⟩, hst⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc]
      rw [← h15s]
      xsep hm
    all_goals omega

end

end ConLecheX86.F2.Prove.Head.LamL
