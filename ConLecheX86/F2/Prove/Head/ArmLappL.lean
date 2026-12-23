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
/-- The argument looked at: no slot left, level names, variables, or closed. -/
theorem r_appL {k0 : Nat} (hk0 : XInfixAt code_wm_run k0) (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "wm_lv")) (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.appL g f x) := by
  xenter hk
  obtain ⟨h, hms, hv, h8⟩ := hpre
  obtain rfl := h.rbp
  have hr : Rg t s.regs.rbp.toBitVec s := h.rg
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  have hac := h.run.acc
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨-, hx1, hlf, hlx, -⟩ := nodeApp hok hv
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  obtain ⟨-, hspx, hx32⟩ := nodeTag hok hvx
  obtain ⟨hlbx, -⟩ := nodeLbr hok hvx
  have hlpx := nodeLP hok hvx
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have hx64 := ofNat64_toNat hx32
  have hwA := h.safe.wf
  have hL0 := h.safe.at'.2
  obtain ⟨⟨T, T', V, X, hT, -, hLv, -⟩, -⟩ := h.safe.at'
  have hL32 := lvS_lt hok.wf hLv
  have hlw := h.hw.l rfl
  have h13' : s.regs.r13.toBitVec - 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a - 1) ∨ g.s.a = 0 := by
    by_cases h0 : g.s.a = 0
    · exact .inr h0
    · exact .inl (by rw [h13, slotAt_pred (by omega)])
  simp only [Mem, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 3
  ·
    rename_i hjbe
    have ha0 : g.s.a = 0 := by
      have h1 := slotAt_toNat hac.2 (show g.s.a ≤ 1024 by omega)
      have h2 := hac.2
      rw [h8, h13] at hjbe
      simp only [BitVec.ult, decide_eq_false_iff_not, h1, BitVec.toNat_add, BitVec.toNat_ofNat] at hjbe
      omega
    refine exit_out (conv_exit hk0 keeps falls hend hlv g h hms g.s.c ((step_ldisp hv).trans (rLapp_zero ha0)) ?_ (fun m' hm' => ?_))
    · exact ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15, hbx, h13, h12⟩
    show SepProp.Satisfies _ _
    simp only [Mem, G.cw, KCells, StoreCells2, HwC, ← h.hw.c_eq (.inr rfl)]
    rw [← h15s]
    xsep hm'
  rename_i hjbe
  have ha0 : g.s.a ≠ 0 := by
    intro ha0
    rw [h8, h13, ha0, show slotAt s.regs.rbp.toBitVec 0 = s.regs.rbp.toBitVec + 128#64 from rfl] at hjbe
    simp [BitVec.ult] at hjbe
  have h13' := h13'.resolve_right ha0
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g.s.a := ⟨h13⟩
  have ha1 := slot_wr hac (by omega) (IsSlot.pred hp1 (by omega))
  have hpush : ∀ q, Rg t s.regs.rbp.toBitVec q → q.regs.rbx = s.regs.rbx → q.regs.r12 = s.regs.r12 → q.regs.r8 = s.regs.r8 →
      Push L hs K C wm n y t s.regs.rbp.toBitVec M n₀ g f x q := fun q hq h1 h2 h3 =>
    ⟨⟨s, h⟩, hms, hv, hq, by rw [h1]; exact hbx, by rw [h2]; exact h12, by rw [h3]; exact h8, ha0⟩
  xstep 1
  refine wpS_rcx (v := BitVec.ofNat 64 x) ?_ ?_
  · rw [hbx']; exact zext hx1
  xrun hk
  ·
    rename_i _ hlp
    have hlp' : g.σ.store.hasLP x = true := by
      rw [hx64] at hlp
      cases hc : g.σ.store.hasLP x with
      | true => rfl
      | false => rw [hc] at hlpx; rw [bit9.mpr hlpx] at hlp; simp at hlp
    xcut (.rcd g f x g.s.L)
    · refine ⟨hpush _ ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ rfl rfl rfl, rfl, h13, ?_, hL32,
        fun hrm => (step_ldisp hv).trans (rLapp_lp ha0 hlp' hrm), fun hrm => (step_ldisp hv).trans (rLapp_lp_full ha0 hlp' hrm)⟩
      exact hlw
    · simp only [Mem, KCells, StoreCells2, HwC]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i _ hlp hz
    have hlp' : g.σ.store.hasLP x = false := by
      rw [hx64, bit9, hlpx] at hlp
      cases hc : g.σ.store.hasLP x with
      | false => rfl
      | true => rw [hc] at hlp; cases hlp
    have hz' : g.σ.store.lbr x ≠ 0 := by
      intro h0
      rw [← hlbx, ← range0, ← hx64] at h0
      rw [h0] at hz; simp at hz
    xcut (.opn g f x)
    · exact ⟨hpush _ ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ rfl rfl rfl, rfl, h13, hlp', hz'⟩
    · simp only [Mem, KCells, StoreCells2, HwC]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i _ hlp hz
    have hlp' : g.σ.store.hasLP x = false := by
      rw [hx64, bit9, hlpx] at hlp
      cases hc : g.σ.store.hasLP x with
      | false => rfl
      | true => rw [hc] at hlp; cases hlp
    have hz' : g.σ.store.lbr x = 0 := by rw [← hlbx, ← range0, ← hx64]; exact hz
    have hxv : (BitVec.setWidth 32 (BitVec.ofNat 64 x)).toNat = x := by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    xcut (.next g f x (g.s.A.setH (g.s.a - 1) x) g.w)
    · exact ⟨hpush _ ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ rfl rfl rfl, h13', (step_ldisp hv).trans (rLapp_closed ha0 hlp' hz'),
        h.hw.next (.inr rfl) rfl (h.hw.sb (by decide)) (h.hw.nx (by decide)) rfl (.inl (h.hw.c_eq (.inr rfl))) (fun _ => hlw),
        fun i h1 _ => Area.h_setH_ne _ (by omega), rfl⟩
    · rw [hxv] at hm
      simp only [Mem, G.put, KCells, StoreCells2, HwC]
      rw [← h15s]
      xsep hm
    all_goals omega

end

end ConLecheX86.F2.Prove.Head.ArmLapp
