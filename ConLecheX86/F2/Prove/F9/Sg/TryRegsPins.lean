import ConLecheX86.F2.Prove.F9.Sg.TryCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg.Try

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR} {W S : BitVec 64} {T2 : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T2) (hV : PinsVIR A T2 W) (hFL : DmCertCheck.FvLiftR A) (hGE : DivModPin.GrowsExt A)
  (x : AArgsR A TryA) (R : SepProp) (ra : Int64) (t : MachineData) (ha : ArgOK A W S x t)

include hk hP hV hFL hGE ha in
/-- **From `sg_try__pins`**: the type pins' guards, then the pin's guard where the task has a stored value. -/
theorem r_pins (hTG : (tpGuardA A W).Meets 0 (Kraken.Labels.label! "dm_tp_guard"))
    (hMG : (termGuardA A).Meets 0 (Kraken.Labels.label! "pin_term_guard")) (σ : DS A.C) (g : A.G) :
    (cuts A W S x R ra t).Region ((tryA A W S).Outcome 0 x R ra t) (.pins σ g) := by
  xenter hk
  obtain ⟨hr, hkp, hmod⟩ := hpre
  obtain ⟨hrd, hwr, -, -, -, -⟩ := stk ha hr.rsp
  have hH : VHeldR A x.S x.B σ g := by
    have h := hmem
    simp only [MemF, ACellsR] at h
    exact vheld_ofR A h (by xent)
  have hrdT : RdOK s.regs.rbx.toBitVec 32 := by rw [hr.rbx]; exact ha.rdT
  have hrdB : RdOK s.regs.rbp.toBitVec 128 := by rw [hr.rbp]; exact (blk_words hV ha hkp hH).1
  simp only [MemF, TryX, TaskCells]
  rw [← hr.rbx]
  xrun hk
  refine wpS_try hTG X86WP.tgt_label ha (σ := σ) (g := g) (R := R) (ra := ra)
    ⟨hr.rsp, hr.r14, hr.r15, hr.df, hr.kept, hr.rbx, hr.rbp, hr.r13⟩ hkp (Nat.le_of_ble_eq_true rfl)
    (fun _ _ _ h => h) x.a.b ?hregs ?hmem ?hret
  case hregs => exact ⟨(hr.rbp ▸ hkp.blk ha : _), hkp.flo hGE ha⟩
  case hmem =>
    simp only [MemF, TryX, TaskCells]
    rw [← hr.rbx]
    xent
  case hret =>
  intro s1 b σ1 g1 hm1 hrax hg1 hH1
  obtain ⟨hc2, hs1⟩ := hkp.ans (fun V => NatPins.typePinsGuardHF2 A.C V x.a.b.fl
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.b.q x.a.b.f)) hm1
  have hk1 := hkp.step hFL hs1 hg1
  have hmod1 := hmod.trans (aCg_ok (d := dOf A x) hc2)
  simp only [MemF, TryX, TaskCells]
  rw [← hr.rbx]
  xrun hk
  ·
    rename BitVec.ofNat 32 (x.a.k.u.getD 0) = 0#32 => hu
    rename (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false => h1
    rw [ans_true hrax h1] at hmod1
    have hup := up_none (A := A) (u_none ha.task hu)
    xcut (.types σ1 g1)
    · exact ⟨⟨hr.rsp, hr.r14, hr.r15, rfl, hr.kept, hr.rbx, hr.rbp, hr.r13⟩, hk1, 
        hmod1.trans (aTg_none (d := dOf A x) hup)⟩
    · simp only [MemF, TryX, TaskCells]
      rw [← hr.rbx]
      xsep hm
  ·
    rename (BitVec.ofNat 32 (x.a.k.u.getD 0) == 0#32) = false => hu
    rename (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false => h1
    rw [ans_true hrax h1] at hmod1
    obtain ⟨u, hu⟩ := u_some hu
    have hup := up_some ha hu
    obtain ⟨-, hmb⟩ := blk_words hV ha hk1 hH1
    rw [← hr.rbp] at hmb
    refine wpS_rd (hmb _ ?Rn ?hentb).1 (fun hw => ?_)
    case hentb =>
      simp only [ACellsR]
      xent
    have hpl := pin_live hP hV ha hk1 hH1
    xrun hk
    refine wpS_try hMG X86WP.tgt_label ha (σ := σ1) (g := g1) (R := R) (ra := ra)
      ⟨hr.rsp, hr.r14, hr.r15, rfl, hr.kept, hr.rbx, hr.rbp, hr.r13⟩ hk1 (Nat.le_of_ble_eq_true rfl)
      (fun _ _ _ h => h) ⟨x.a.b.q.pins.getD x.a.b.f 0, x.a.b.fl⟩ ?hregs2 ?hmem2 ?hret2
    case hregs2 =>
      exact ⟨zx32 (A.live_lt hpl.1), hpl, hk1.flo hGE ha⟩
    case hmem2 =>
      simp only [MemF, TryX, TaskCells]
      rw [← hr.rbx]
      xent
    case hret2 =>
    intro s2 b2 σ2 g2 hm2 hrax2 hg2 _
    obtain ⟨hc4, hs2⟩ := hk1.ans (fun V => NatPins.termGuardH A.C V x.a.b.fl (x.a.b.q.pins.getD x.a.b.f 0)) hm2
    have hk2 := hk1.step hFL hs2 hg2
    have hmod2 := hmod1.trans (aTg_some (d := dOf A x) hup hc4)
    simp only [MemF, TryX, TaskCells]
    rw [← hr.rbx]
    xrun hk
    ·
      rename (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false => h2
      rw [ans_true hrax2 h2] at hmod2
      xcut (.types σ2 g2)
      · exact ⟨⟨hr.rsp, hr.r14, hr.r15, rfl, hr.kept, hr.rbx, hr.rbp, hr.r13⟩, hk2, 
          hmod2⟩
      · simp only [MemF, TryX, TaskCells]
        rw [← hr.rbx]
        xsep hm
    ·
      rename BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 => h0
      rw [ans_false hrax2 h0] at hmod2
      xend
      refine ret_try ha hk2 (hmod2.trans aPg_false) hr.rsp rfl rfl ⟨rfl, rfl, rfl, rfl, hr.r14, hr.r15⟩ hr.kept
        res_no ?_
      simp only [MemF, TryX, TaskCells]
      rw [← hr.rbx]
      xsep hm
  ·
    rename BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 => h0
    rw [ans_false hrax h0] at hmod1
    xend
    refine ret_try ha hk1 (hmod1.trans aTg_false) hr.rsp rfl rfl ⟨rfl, rfl, rfl, rfl, hr.r14, hr.r15⟩ hr.kept
      res_no ?_
    simp only [MemF, TryX, TaskCells]
    rw [← hr.rbx]
    xsep hm

end

end ConLecheX86.F2.Prove.F9.Sg.Try
