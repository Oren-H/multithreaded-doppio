import ConLecheX86.F2.Prove.Head.ArmCuts
import ConLecheX86.F2.Prove.Head.Lconv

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

/-- The text of the two arms. -/
def code : Program := r97 ++ r98 ++ r99 ++ r100 ++ r101 ++ r102 ++ r103 ++ r104 ++ r105 ++ r106 ++ r107 ++ r108 ++ r109

/-- The arms' own cuts. -/
inductive ACut
  | lam
  | lett (v bd : Handle)
  | env (k : Nat)
  | peel (t' : Handle) (e' : Nat)
  | rest (A1 : Area) (w1 : HW) (t' : Handle) (e' b0 k : Nat)
  /-- `A0`, `w1`: the area with the value's slot, the header; `bd` the body -/
  | letEnv (A0 : Area) (w1 : HW) (bd : Handle) (k : Nat)
  | letBody (A1 : Area) (w1 : HW) (bd : Handle)
  /-- the value's slot is still to be written: `cx` its first word; `A'` the area before that -/
  | letPut (A' : Area) (w1 : HW) (cx : Nat) (bd : Handle)
  /-- the value's record is made next, `lw` its word for the levels -/
  | letRec (lw v bd : Handle)

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)

/-- The range of the head. -/
abbrev rng : Nat := g.σ.store.lbr g.s.t

/-- The header with one step taken. -/
def wc : HW := { g.w with c := BitVec.ofNat 64 (g.s.c - 1) }

/-- The slots at or above the arguments' end are as they were, and the walk's note. -/
def Low (A1 : Area) (w1 : HW) : Prop := (∀ i, g.s.sb ≤ i → i < 1024 → A1.h i = g.s.A.h i) ∧ w1.nt = g.w.nt

/-- The arms' cut table. -/
def cuts : Cuts ACut where
  lab
    | .lam => "wm_run__llam"
    | .lett .. => "wm_run__llet"
    | .env _ => "wm_run__llam_env_l"
    | .peel .. => "wm_run__llam_l"
    | .rest .. => "wm_run__llam_rest"
    | .letEnv .. => "wm_run__llet_env_l"
    | .letBody .. => "wm_run__llet_body"
    | .letPut .. => "wm_run__llet_put"
    | .letRec .. => "wm_run__llet_rec"
  pre
    | .lam => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.r12.toBitVec = slotAt b g.s.e ∧ ∃ ty bd, g.σ.store.viewE? g.s.t = some (.lam ty bd)
    | .lett v bd => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.r12.toBitVec = slotAt b g.s.e ∧ ∃ ty, g.σ.store.viewE? g.s.t = some (.letE ty v bd)
    | .env k => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.rdi.toBitVec = slotAt b g.s.sb ∧ q.regs.rdx.toBitVec = slotAt b (g.s.a - rng g) ∧ q.regs.r10.toBitVec = slotAt b (g.s.a - k) ∧
        q.regs.r10.toBitVec + q.regs.r11.toBitVec = slotAt b (g.s.e - k) ∧ k < rng g ∧ rng g ≤ g.s.a ∧ g.s.a < g.s.sb ∧ g.s.c ≠ 0 ∧
        ∃ ty bd, g.σ.store.viewE? g.s.t = some (.lam ty bd)
    | .peel t' e' => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 t' ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.rdi.toBitVec = slotAt b g.s.sb ∧ q.regs.r10.toBitVec = slotAt b (g.s.a - rng g) ∧ q.regs.r12.toBitVec = slotAt b e' ∧
        rng g ≤ g.s.a ∧ g.s.a ≤ e' ∧ e' < g.s.sb ∧ g.s.c ≠ 0 ∧ (∃ ty bd, g.σ.store.viewE? t' = some (.lam ty bd)) ∧
        peelTo (g.s.sb - g.s.a) g.s.t g.s.a g.σ = peelTo (g.s.sb - e') t' e' g.σ ∧ ∃ ty bd, g.σ.store.viewE? g.s.t = some (.lam ty bd)
    | .rest A1 w1 t' e' b0 k => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 t' ∧ q.regs.r12.toBitVec = slotAt b e' ∧
        q.regs.rdi.toBitVec = slotAt b (g.s.sb - k) ∧ q.regs.r13.toBitVec = slotAt b (b0 - k) ∧ k < g.s.sb - e' ∧ g.s.sb - e' ≤ b0 ∧ b0 ≤ 1024 ∧
        LiveE g.σ.store t' ∧ A1.Wf ∧ b0 ≤ g.s.sb ∧ Low g A1 w1 ∧
        let s' : MS := { g.s with A := A1.copyDown b0 g.s.sb (g.s.sb - e'), t := t', e := e', a := b0 - (g.s.sb - e'), sb := b0, c := g.s.c - 1 }
        wmStepF2 L (runP K C n y) .ldisp g.s g.σ = .ok ((.ldisp, s'), g.σ) ∧ HwOK (runP K C n y) b .ldisp s' w1
    | .letEnv A0 w1 bd k => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.rdi.toBitVec = slotAt b g.s.sb ∧ q.regs.rdx.toBitVec = slotAt b (g.s.a - 1 - rng g) ∧ q.regs.r10.toBitVec = slotAt b (g.s.a - 1 - k) ∧
        q.regs.r10.toBitVec + q.regs.r11.toBitVec = slotAt b (g.s.e - k) ∧ k < rng g ∧ g.s.sb - g.s.a + 1 + rng g ≤ g.s.a ∧ A0.Wf ∧ Low g A0 w1 ∧
        (∃ ty v, g.σ.store.viewE? g.s.t = some (.letE ty v bd)) ∧
        wmStepF2 L (runP K C n y) .ldisp g.s g.σ = .ok (letStep .ldisp { g.s with c := g.s.c - 1 } A0 (rng g) bd, g.σ) ∧
        HwOK (runP K C n y) b .ldisp { g.s with A := A0, c := g.s.c - 1 } w1
    | .letBody A1 w1 bd => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.rdi.toBitVec = slotAt b g.s.sb ∧ q.regs.r10.toBitVec = slotAt b (g.s.a - 1 - rng g) ∧ g.s.sb - g.s.a + 1 + rng g ≤ g.s.a ∧ A1.Wf ∧ Low g A1 w1 ∧
        (∃ ty v, g.σ.store.viewE? g.s.t = some (.letE ty v bd)) ∧
        ∃ A0 : Area, A1 = A0.copyDown (g.s.a - 1) g.s.e (rng g) ∧
          wmStepF2 L (runP K C n y) .ldisp g.s g.σ = .ok (letStep .ldisp { g.s with c := g.s.c - 1 } A0 (rng g) bd, g.σ) ∧
          HwOK (runP K C n y) b .ldisp { g.s with A := A0, c := g.s.c - 1 } w1
    | .letPut A' w1 cx bd => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rdi.toBitVec = slotAt b g.s.sb ∧ q.regs.rdx.toBitVec = BitVec.ofNat 64 (rng g) ∧
        q.regs.r10.toBitVec = slotAt b (g.s.a - 1) ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 cx ∧ cx < 2 ^ 32 ∧ g.s.sb - g.s.a + 1 + rng g ≤ g.s.a ∧ A'.Wf ∧
        (∃ ty v, g.σ.store.viewE? g.s.t = some (.letE ty v bd)) ∧
        ∃ A0 : Area, A0.hp = (A'.setH (g.s.a - 1) cx).hp ∧ A0.rc = A'.rc ∧ A0.Wf ∧ Low g A0 w1 ∧
          wmStepF2 L (runP K C n y) .ldisp g.s g.σ = .ok (letStep .ldisp { g.s with c := g.s.c - 1 } A0 (rng g) bd, g.σ) ∧
          HwOK (runP K C n y) b .ldisp { g.s with A := A0, c := g.s.c - 1 } w1
    | .letRec lw v bd => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rdi.toBitVec = slotAt b g.s.sb ∧ q.regs.rdx.toBitVec = BitVec.ofNat 64 (rng g) ∧
        q.regs.r10.toBitVec = slotAt b (g.s.a - 1) ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 v ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 g.s.A.nx ∧
        q.regs.r9.toBitVec = BitVec.ofNat 64 lw ∧ lw < 2 ^ 32 ∧ v < 2 ^ 32 ∧ g.s.sb - g.s.a + 1 + rng g ≤ g.s.a ∧ g.s.A.nx ≤ Area.recHi ∧
        (∃ ty, g.σ.store.viewE? g.s.t = some (.letE ty v bd)) ∧
        wmStepF2 L (runP K C n y) .ldisp g.s g.σ =
          .ok (letStep .ldisp { g.s with c := g.s.c - 1 } ((g.s.A.newRec v g.s.e lw).setRec (g.s.a - 1) g.s.A.nx) (rng g) bd, g.σ)
  mem
    | .lam => fun _ => SepProp.Satisfies (Mem y R ra t b g)
    | .lett .. => fun _ => SepProp.Satisfies (Mem y R ra t b g)
    | .env k => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put (g.s.A.copyDown g.s.a g.s.e k) (wc g)))
    | .peel .. => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put (g.s.A.copyDown g.s.a g.s.e (rng g)) (wc g)))
    | .rest A1 w1 _ _ b0 k => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put (A1.copyDown b0 g.s.sb k) w1))
    | .letEnv A0 w1 _ k => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put (A0.copyDown (g.s.a - 1) g.s.e k) w1))
    | .letBody A1 w1 _ => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put A1 w1))
    | .letPut A' w1 _ _ => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put A' w1))
    | .letRec .. => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put g.s.A (wc g)))
  meas
    | .lam => fun _ => 200000
    | .lett .. => fun _ => 200000
    | .env k => fun _ => 100000 + (rng g - k)
    | .letEnv _ _ _ k => fun _ => 100000 + (rng g - k)
    | .letBody .. => fun _ => 50000
    | .letPut .. => fun _ => 190000
    | .letRec .. => fun _ => 195000
    | .peel _ e' => fun _ => 10000 + (g.s.sb - e')
    | .rest _ _ _ _ _ k => fun _ => 1024 - k

variable {L hs K C n y R ra t b g}
variable {T : MachineState → Prop} {M : Except Stop ((Handle × Bool) × RState)} {i : Nat} {wm : WMem (KView.withEnv W)}

set_option maxHeartbeats 4000000 in
theorem r_env (hk : XInfixAt code i) {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .ldisp g q₀) (k : Nat) :
    (cuts L K C n y R ra t b g).Region T (.env k) := by
  xenter hk
  obtain ⟨hr, hbx, h13, hdi, hdx, h10, h11, hkn, hna, hab, hc, hv⟩ := hpre
  have hac := h.run.acc
  have hsb := h.safe.sb
  obtain ⟨hge, he⟩ : rng g + g.s.sb ≤ g.s.e ∧ g.s.e ≤ 1024 := (h.safe.range h.rep.1.wf (.inr rfl)).2 (by show rng g ≠ 0; omega)
  have hwA : (g.s.A.copyDown g.s.a g.s.e k).Wf := Area.wf_copyDown h.safe.wf _ _ _
  simp only [Area.nSlots] at hsb
  have hp1 : PtrAt s.regs.r10.toBitVec b (g.s.a - k) := ⟨h10⟩
  have hp2 : PtrSum s.regs.r10.toBitVec s.regs.r11.toBitVec b (g.s.e - k) := ⟨h11⟩
  have ha1 := slot_wr hac (by omega) (IsSlot.pred hp1 (by omega))
  have ha2 := slot2_wr hac (by omega) (IsSlot2.pred hp1 (by omega))
  have ha3 := RdOK.of_wr (slot_wr hac (by omega) (IsSlot.predSum hp2 (by omega)))
  have ha4 := RdOK.of_wr (slot2_wr hac (by omega) (IsSlot2.predSum hp2 (by omega)))
  have h10' : s.regs.r10.toBitVec - 4#64 = slotAt b (g.s.a - (k + 1)) := by rw [h10, slotAt_pred (by omega)]; congr 1
  have h11' : s.regs.r10.toBitVec - 4#64 + s.regs.r11.toBitVec = slotAt b (g.s.e - (k + 1)) := by
    rw [(IsSlot.predSum hp2 (by omega)).eq]; congr 1
  simp only [Mem, G.put] at hmem ⊢
  xrun hk
  ·
    rename_i hne
    have hne' : k + 1 ≠ rng g := by
      rintro he'
      rw [h10', hdx, ← he'] at hne
      simp at hne
    xcut (.env (k + 1))
    · exact ⟨⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hdi, hdx, h10', h11', by omega, hna, hab, hc, hv⟩
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
      simp only [Mem, G.put]
      rw [Area.copyDown_snoc]
      xsep hm
    all_goals omega
  ·
    rename_i heq
    have heq' : k + 1 = rng g := by
      rw [h10', hdx] at heq
      have := (slotAt_inj hac.2 (by omega) (by omega)).mp heq
      omega
    xcut (.peel g.s.t g.s.a)
    · exact ⟨⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h13, hdi, by rw [← heq']; exact h10', h13, hna, Nat.le_refl _, hab, hc, hv, rfl, hv⟩
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
      simp only [Mem, G.put]
      rw [← heq', Area.copyDown_snoc]
      xsep hm
    all_goals omega

variable {post : MachineState → Prop} {n₀ : Nat}

set_option maxHeartbeats 4000000 in
theorem r_rest (hk : XInfixAt code i) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y)) {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .ldisp g q₀) (hms : wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1) (A1 : Area) (w1 : HW) (t' : Handle) (e' b0 k : Nat) :
    (cuts L K C n y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.rest A1 w1 t' e' b0 k) := by
  xenter hk
  obtain ⟨hr, hbx, h12, hdi, h13, hkn, hnb, hb0, hlv, hwA, hbs, hlw, hstep, hhw⟩ := hpre
  have hac := h.run.acc
  have hsb := h.safe.sb
  have hwA' : (A1.copyDown b0 g.s.sb k).Wf := Area.wf_copyDown hwA _ _ _
  simp only [Area.nSlots] at hsb
  have hp1 : PtrAt s.regs.r13.toBitVec b (b0 - k) := ⟨h13⟩
  have hp2 : PtrAt s.regs.rdi.toBitVec b (g.s.sb - k) := ⟨hdi⟩
  have ha1 := slot_wr hac (by omega) (IsSlot.pred hp1 (by omega))
  have ha2 := slot2_wr hac (by omega) (IsSlot2.pred hp1 (by omega))
  have ha3 := RdOK.of_wr (slot_wr hac (by omega) (IsSlot.pred hp2 (by omega)))
  have ha4 := RdOK.of_wr (slot2_wr hac (by omega) (IsSlot2.pred hp2 (by omega)))
  have h13' : s.regs.r13.toBitVec - 4#64 = slotAt b (b0 - (k + 1)) := by rw [h13, slotAt_pred (by omega)]; congr 1
  have hdi' : s.regs.rdi.toBitVec - 4#64 = slotAt b (g.s.sb - (k + 1)) := by rw [hdi, slotAt_pred (by omega)]; congr 1
  simp only [Mem, G.put] at hmem ⊢
  xrun hk
  ·
    rename_i hne
    have hne' : k + 1 ≠ g.s.sb - e' := by
      rintro he'
      rw [hdi', h12, show g.s.sb - (k + 1) = e' by omega] at hne
      simp at hne
    xcut (.rest A1 w1 t' e' b0 (k + 1))
    · exact ⟨⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h12, hdi', h13', by omega, hnb, hb0, hlv, hwA, hbs, hlw, hstep, hhw⟩
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm
      simp only [Mem, G.put]
      rw [Area.copyDown_snoc]
      xsep hm
    all_goals omega
  ·
    rename_i heq
    have heq' : k + 1 = g.s.sb - e' := by
      rw [hdi', h12] at heq
      have := (slotAt_inj hac.2 (by omega) (by omega)).mp heq
      omega
    refine exit_out (exit_lab hkp hfl h hms .ldisp rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, w1⟩, Did.same (.inr rfl) h ⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩ hstep ⟨hbx, ?_, h12, trivial⟩ hhw hlv
      (fun i h1 h2 => (Area.h_copyDown _ (by omega) hnb h2).trans (hlw.1 i h1 h2)) hbs hlw.2, ?_⟩
    · show s.regs.r13.toBitVec - 4#64 = slotAt b (b0 - (g.s.sb - e'))
      rw [← heq']; exact h13'
    · rw [Area.h_val, Area.p_val, Area.copy_eq] at hm'
      simp only [Mem]
      rw [← heq', Area.copyDown_snoc]
      xsep hm'

end

end ConLecheX86.F2.Prove.Head.LamL
