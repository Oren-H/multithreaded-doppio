import ConLecheX86.F2.Prove.Head.ArmLam

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmLam

open WmCode

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)

variable {L hs K C n y R ra t b g}
variable {T : MachineState → Prop} {M : Except Stop ((Handle × Bool) × RState)} {i : Nat} {wm : WMem (KView.withEnv W)}
variable {post : MachineState → Prop} {n₀ : Nat}

/-- The lambda's step, where its environment has room. -/
theorem lam_go (hv : ∃ ty bd, g.σ.store.viewE? g.s.t = some (.lam ty bd)) (hab : g.s.a < g.s.sb) (hc : g.s.c ≠ 0) (hna : rng g ≤ g.s.a) {t' : Handle} {e' : Nat}
    (hp : peelTo (g.s.sb - g.s.a) g.s.t g.s.a g.σ = .ok ((t', e'), g.σ)) :
    wmStepF2 L (runP K C n y) .disp g.s g.σ = (
      if e' = g.s.sb then pure (.disp, { g.s with A := g.s.A.copyDown g.s.a g.s.e (rng g), t := t', e := e', a := g.s.a - rng g, sb := g.s.a - rng g, c := g.s.c - 1 })
      else if g.s.a - rng g < g.s.sb - e' then pure (.hand, { g.s with A := g.s.A.copyDown g.s.a g.s.e (rng g), t := t', e := e', a := e', c := g.s.c - 1 })
      else pure (.disp, { g.s with
        A := (g.s.A.copyDown g.s.a g.s.e (rng g)).copyDown (g.s.a - rng g) g.s.sb (g.s.sb - e'), t := t', e := e'
        a := g.s.a - rng g - (g.s.sb - e'), sb := g.s.a - rng g, c := g.s.c - 1 }) : RM Next) g.σ := by
  obtain ⟨ty, bd, hv⟩ := hv
  rw [step_disp hv]
  show rLam g.s g.σ = _
  rw [rLam_go (by omega) hc, lamStep_go (s := { g.s with c := g.s.c - 1 }) hna hp]

set_option maxHeartbeats 8000000 in
/-- One lambda peeled; the last one: what is left of the arguments. -/
theorem r_peel (hk : XInfixAt code i) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y)) {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .disp g q₀) (hms : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (t' : Handle) (e' : Nat) :
    (cuts L K C n y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.peel t' e') := by
  xenter hk
  obtain ⟨hr, hbx, h13, hdi, h10, h12, hna, hae, hes, hc, ⟨ty, bd, hv⟩, hpeel, hv0⟩ := hpre
  obtain rfl := hr.rbp
  have hac := h.run.acc
  have hlow := h.run.low
  have hsb := h.safe.sb
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hbd, hlb⟩ := nodeLam hok hv
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  obtain ⟨htgb, hsp3b, hb32⟩ := nodeTag hok hvb
  have hbx' : s.regs.rbx.toBitVec.toNat = t' := by rw [hbx, ofNat64_toNat ht32]
  have hb64 := ofNat64_toNat hb32
  have h12' : s.regs.r12.toBitVec + 4#64 = slotAt s.regs.rbp.toBitVec (e' + 1) := by rw [h12, slotAt_succ]
  have hpe1 : peelTo (g.s.sb - g.s.a) g.s.t g.s.a g.σ = peelTo (g.s.sb - (e' + 1)) bd (e' + 1) g.σ := by
    rw [hpeel, show g.s.sb - e' = (g.s.sb - (e' + 1)) + 1 by omega, peelTo_lam hv]
  simp only [Mem, G.put, KCells, StoreCells2, HwC, wc] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 2
  refine wpS_rbx (v := BitVec.ofNat 64 bd) ?_ ?_
  · rw [hbx']; exact zext hbd
  xrun hk
  ·
    rename_i hne htag
    have hne' : e' + 1 ≠ g.s.sb := by
      intro he'
      rw [h12', hdi, he'] at hne
      simp at hne
    rw [hb64, tag8 (by decide), htgb] at htag
    obtain ⟨ty', bd', rfl⟩ := isLam htag
    xcut (.peel bd (e' + 1))
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, rfl, h13, hdi, h10, h12', hna, by omega, by omega, hc, ⟨ty', bd', hvb⟩, hpe1, hv0⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i hne htag hroom
    have hne' : e' + 1 ≠ g.s.sb := by
      intro he'
      rw [h12', hdi, he'] at hne
      simp at hne
    have hnl : ∀ ty' bd', vb ≠ .lam ty' bd' := by
      rintro ty' bd' rfl
      have : BitVec.setWidth 8 (g.x.img.us.getD (BitVec.ofNat 64 bd).toNat 0#32) = 6#8 := by rw [hb64]; exact (tag8 (by decide)).mpr htgb
      rw [this] at htag
      simp at htag
    rw [h12', hdi, h10, slotAt_shift _ (by omega), slot_room hac.2 hlow (by omega) (by omega)] at hroom
    simp only [decide_eq_false_iff_not] at hroom
    have hst := lam_go (L := L) (K := K) (C := C) (n := n) (y := y) hv0 (by omega) hc hna (hpe1.trans (peelTo_other hvb hnl))
    rw [ite_eq_right hne', ite_eq_right hroom] at hst
    xcut (.rest (g.s.A.copyDown g.s.a g.s.e (rng g)) { wc g with sb := s.regs.r10.toBitVec } bd (e' + 1) (g.s.a - rng g) 0)
    · exact ⟨⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩, rfl, h12', hdi, h10, by omega, by omega, by omega, hlb, Area.wf_copyDown h.safe.wf _ _ _, by omega,
        ⟨fun i h1 h2 => Area.h_copyDown _ (by omega) hna h2, rfl⟩, hst,
        h.hw.next (.inl rfl) rfl h10 ((h.hw.nx (by intro h; cases h)).trans (by simp only [Area.copyDown_nx])) rfl (.inl rfl) (by intro h; cases h)⟩
    · simp only [Mem, G.put, KCells, StoreCells2, HwC, wc, Area.copyDown]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i heq
    have heq' : e' + 1 = g.s.sb := (slotAt_inj hac.2 (by omega) (by omega)).mp (by rw [← h12', heq, hdi])
    have hst := lam_go (L := L) (K := K) (C := C) (n := n) (y := y) hv0 (by omega) hc hna
      (hpe1.trans (by rw [show g.s.sb - (e' + 1) = 0 by omega]; exact peelTo_zero bd (e' + 1)))
    rw [ite_eq_left heq'] at hst
    refine exit_out (exit_lab hkp hfl h hms .disp rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, { wc g with sb := s.regs.r10.toBitVec }⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨rfl, h10, h12', trivial⟩
      (h.hw.next (.inl rfl) rfl h10 ((h.hw.nx (by intro h; cases h)).trans (by simp only [Area.copyDown_nx])) rfl (.inl rfl) (by intro h; cases h)) hlb
      (fun i h1 h2 => Area.h_copyDown _ (by omega) hna h2) (by first | exact Nat.le_refl _ | (show g.s.a - rng g ≤ g.s.sb; omega)) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC, wc]
    rw [← h15s]
    xsep hm'
  ·
    rename_i hne htag hroom
    have hne' : e' + 1 ≠ g.s.sb := by
      intro he'
      rw [h12', hdi, he'] at hne
      simp at hne
    have hnl : ∀ ty' bd', vb ≠ .lam ty' bd' := by
      rintro ty' bd' rfl
      have : BitVec.setWidth 8 (g.x.img.us.getD (BitVec.ofNat 64 bd).toNat 0#32) = 6#8 := by rw [hb64]; exact (tag8 (by decide)).mpr htgb
      rw [this] at htag
      simp at htag
    rw [h12', hdi, h10, slotAt_shift _ (by omega), slot_room hac.2 hlow (by omega) (by omega)] at hroom
    simp only [decide_eq_true_eq] at hroom
    have hst := lam_go (L := L) (K := K) (C := C) (n := n) (y := y) hv0 (by omega) hc hna (hpe1.trans (peelTo_other hvb hnl))
    rw [ite_eq_right hne', ite_eq_left hroom] at hst
    refine exit_out (exit_lab hkp hfl h hms .hand rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, wc g⟩, Did.same (.inl rfl) h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨rfl, h12', h12', trivial⟩
      (h.hw.next (.inl rfl) rfl (h.hw.sb (by intro h; cases h)) ((h.hw.nx (by intro h; cases h)).trans (by simp only [Area.copyDown_nx])) rfl (.inl rfl) (by intro h; cases h)) hlb
      (fun i h1 h2 => Area.h_copyDown _ (by omega) hna h2) (by first | exact Nat.le_refl _ | (show g.s.a - rng g ≤ g.s.sb; omega)) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC, wc]
    rw [← h15s]
    xsep hm'

end

end ConLecheX86.F2.Prove.Head.ArmLam
