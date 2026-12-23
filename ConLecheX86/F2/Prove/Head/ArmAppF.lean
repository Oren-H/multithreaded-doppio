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
/-- No room for a record: the argument is built under the environment. -/
theorem r_full (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hC : ForceInst C lr) (hlr : LrOK (LvS y.fe) (lr y.fe)) {ni : Nat} (hinst : (instC GdS LvS lr (KView.withEnv W) wm ni).Meets 0 (Kraken.Labels.label! "wm_inst"))
    (hni : ∀ r : BitVec 64, r.toNat ≤ ni) (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.full g f x) := by
  xenter hk
  obtain ⟨⟨⟨q₀, h⟩, hms, hv, hr, hbx, hcx, h13, h12, h8, ha0, hx0⟩, hnb, hrm⟩ := hpre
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
  obtain ⟨T, T', V, X, hd, -, hlv, hgd, henv, -⟩ := h.safe.at'
  have hTT := (relOK_safe y.fe).zero hlv
  subst hTT
  obtain ⟨F, X', hF, hX', hT⟩ := ConLecheX86.Link.opt2_eq_some.mp ((ConLecheX86.Link.decodeE_of_view hok.wf hv).symm.trans hd)
  subst hT
  have hgx : GdS V.length X' := by
    obtain ⟨h1, h2⟩ := hgd
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at h1
    exact ⟨h1.2, h2.2⟩
  have h14' : s.regs.r14.toBitVec = y.S := by rw [hr.r14]; exact h.run.h14
  obtain ⟨hal, hlo, harea⟩ := h.stk (r := s.regs.rsp.toBitVec) hr.rsp (u := 0) (by decide)
  xrun hk
  refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, ⟨⟨x, g.s.e, 0⟩, s.regs.rbp.toBitVec, g.s.A, g.w.nt, g.s.sb⟩⟩)
    (F := HwR s.regs.rbp.toBitVec g.w ∗ (WFrame ra t ∗ R)) (by xtgt) hinst ?_ h14' h15s rfl ⟨?_, rfl, .inr ?_⟩ h.rep (Nat.le_trans h.fuel h.run.top) h.run.slack hlo
    ⟨_, _, X', X', V, hX', Nat.lt_of_le_of_lt hrx hsat, .inl ⟨rfl, rfl⟩, henv, hgx⟩ hwA ?_ h.note h.acc hac harea hal (by first | rfl | exact hr.df) ?_ ?_
  · show Mem y R ra t s.regs.rbp.toBitVec g ⊢ _
    simp only [ArAt, Mem, HwC, HwR, hr.rsp]
    xent
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = x
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx']; omega
  · exact h12
  · have := hni s.regs.rsp.toBitVec; exact Nat.le_trans this (Nat.le_add_right _ _)
  · intro s' v A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
    replace hrun : wmInstHF2 (lr y.fe) g.s.A x g.s.e g.σ = .ok ((v, A1), σ1) := hrun
    obtain ⟨hbt, hvv⟩ := (all_specF2 (bt := placeLo g.s.mode) (relOK_safe y.fe) hlr).2.2.2 _ _ _ _ _ _ hrun _ _ _ hok.wf hwA hX' (Nat.lt_of_le_of_lt hrx hsat) henv hgx
    have hlv1 : LiveE σ1.store v := live_of_dec (by rw [hvv]; rfl)
    have hlf1 : LiveE σ1.store f := by show (σ1.store.viewE? f).isSome; rw [viewE_grow hext1 hvf]; rfl
    obtain ⟨vv, hvv1⟩ := Option.isSome_iff_exists.mp hlv1
    have hv32 := (nodeTag hrep1.1 hvv1).2.2
    have hwA1 : A1.Wf := hbt.awf
    let g1 : G W := ⟨{ g.s with A := A1.setH (g.s.a - 1) v, a := g.s.a - 1, t := f }, σ1, x1, φ1, { g.w with nt := nt1 }⟩
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.disp, g1.s), σ1) :=
      (step_disp hv).trans (rApp_full ha0 hx0 hvx (hnb vx hvx) hrm (by
        show (C y.fe y.e (K y.fe n y.e)).inst g.s.A x g.s.e g.σ = _
        rw [hC.inst]; exact hrun))
    have hd1 : ∀ q : MachineData, Rg t s.regs.rbp.toBitVec q → q.regs.rbx.toBitVec = BitVec.ofNat 64 f → q.regs.r13.toBitVec = slotAt s.regs.rbp.toBitVec (g.s.a - 1) →
        q.regs.r12.toBitVec = slotAt s.regs.rbp.toBitVec g.s.e → Did L K C wm n y t s.regs.rbp.toBitVec .disp g .disp g1 q := by
      intro q hq e1 e2 e3
      exact { step := hst, live := hlf1, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := hq.rbp, rsp := hq.rsp, df := hq.df,
              r14 := hq.r14, r15 := hq.r15, head := ⟨e1, e2, e3, trivial⟩,
              hw := h.hw.next (.inl rfl) rfl (h.hw.sb (by intro h; cases h)) ((h.hw.nx (by intro h; cases h)).trans (by rw [show g1.s.A.nx = g.s.A.nx from hbt.nx])) rfl
                (.inl (h.hw.c_eq (.inl rfl))) (by intro h; cases h),
              note := noteAt_step (l := .disp) (.inl rfl) (s := { g.s with A := A1 }) (w := { g.w with nt := nt1 }) hnt1
                (fun i h1 h2 _ => Area.h_setH_ne _ (by have h1' : g.s.sb ≤ i := h1; omega)) (Nat.le_refl _) rfl rfl rfl hrep1.1.wf2 hrep1.1.wf2 (Store.Ext.refl _),
              rep := hrep1, geom := hgeo1, ext := hext1, fuel := hφ1, pads := hpk1 }
    have hrax : (afterCall _ s').regs.rax.toBitVec.toNat = v := hres
    have hrax' : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = v := by
      rw [BitVec.toNat_setWidth, show s'.regs.rax.toBitVec.toNat = v from hrax]; omega
    have hmm := (Did.out keeps falls h (hd1 s hr hbx h13 h12)).2
    simp only [ArAt]
    xrunH hk
    xcut (.next g1)
    case pre =>
      refine ⟨(Did.out keeps falls h (hd1 _ ?_ ?_ ?_ ?_)).1, by omega, rfl⟩
      · exact ⟨rfl, hr.rsp, by first | rfl | exact hr.df, hr.r14, hr.r15⟩
      · exact hbx
      · exact h13
      · exact h12
    case mem =>
      rw [hrax'] at hm
      simp only [Mem, HwC, ← hr.rsp]
      simp only [HwR] at hm
      xsep hm
    case meas => omega
  · intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' hr.r14 hr.r15 Kept.intro) (end_any hm' (by xent)))))
end

end ConLecheX86.F2.Prove.Head.ArmApp
