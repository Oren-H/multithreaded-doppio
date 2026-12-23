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

include hk hV hFL hGE ha in
/-- **From `sg_try__cg`**: the guard of the pair `i`, or the end of the loop. -/
theorem r_cg (hC : (certGuardA A).Meets 0 (Kraken.Labels.label! "sg_cert_guard")) (σ : DS A.C) (g : A.G) (i : Nat) :
    (cuts A W S x R ra t).Region ((tryA A W S).Outcome 0 x R ra t) (.cg σ g i) := by
  xenter hk
  obtain ⟨hr, hkp, h12, him, hmod⟩ := hpre
  obtain ⟨hrd, hwr, -, -, -, -⟩ := stk ha hr.rsp
  have hH : VHeldR A x.S x.B σ g := by
    have h := hmem
    simp only [MemF, ACellsR] at h
    exact vheld_ofR A h (by xent)
  have hrdT : RdOK s.regs.rbx.toBitVec 32 := by rw [hr.rbx]; exact ha.rdT
  have hm8 := ha.m8
  simp only [MemF, TryX, TaskCells]
  rw [← hr.rbx]
  xrun hk
  ·
    rename_i hge
    rw [h12, ult_lt (Nat.le_trans him hm8) hm8, decide_eq_false_iff_not, Nat.not_lt] at hge
    xcut (.pins σ g)
    · exact ⟨⟨hr.rsp, hr.r14, hr.r15, hr.df, hr.kept, hr.rbx, hr.rbp, hr.r13⟩, hkp,
        hmod.trans (cg_stop (d := dOf A x) hge)⟩
    · simp only [MemF, TryX, TaskCells]
      rw [← hr.rbx]
      xsep hm
    · omega
  ·
    rename_i hlt
    rw [h12, ult_lt (Nat.le_trans him hm8) hm8, decide_eq_true_eq] at hlt
    have hiQ : i < x.a.k.Q.length := (Nat.lt_min.mp hlt).1
    have hiP : i < x.a.sps.length := (Nat.lt_min.mp hlt).2
    obtain ⟨hrp, hmp⟩ := prf_rd hV ha hkp hH hiP
    rw [← prf_addr h12, ← hr.r13] at hrp hmp
    refine wpS_rd (hmp _ ?Rm ?hent) (fun hw => ?_)
    case hent =>
      simp only [ACellsR, TryX, TaskCells]
      rw [← hr.rbx]
      xent
    xrun hk
    have ht := hkp.task ha
    have hlp := hkp.prf ha hiP
    refine wpS_try hC X86WP.tgt_label ha (σ := σ) (g := g) (R := R) (ra := ra)
      ⟨hr.rsp, hr.r14, hr.r15, hr.df, hr.kept, hr.rbx, hr.rbp, hr.r13⟩ hkp (Nat.le_of_ble_eq_true rfl)
      (fun _ _ _ h => h) ⟨x.a.sps[i], x.a.k.i0 + 16 * i, x.a.k.Q[i], x.a.k.s, x.a.b.fl⟩ ?hregs ?hmem ?hret
    case hregs =>
      exact ⟨zx32 (A.live_lt hlp.1), hlp, (rec_addr h12).trans (by rw [ha.hS]), ht.2.2.2.2 i hiQ, sb_regs ht,
        hkp.flo hGE ha⟩
    case hmem =>
      simp only [MemF, TryX, TaskCells]
      rw [← hr.rbx]
      xent
    case hret =>
    intro s1 b σ1 g1 hm1 hrax hg1 _
    obtain ⟨hc2, hs1⟩ := hkp.ans (fun V => teleGuardHF2 A.C V x.a.b.fl x.a.k.s x.a.k.Q[i] x.a.sps[i]) hm1
    have hk1 := hkp.step hFL hs1 hg1
    simp only [MemF, TryX, TaskCells]
    rw [← hr.rbx]
    xrun hk
    ·
      rename (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false => h1
      rw [ans_true hrax h1] at hc2
      xcut (.cg σ1 g1 (i + 1))
      · exact ⟨⟨hr.rsp, hr.r14, hr.r15, rfl, hr.kept, hr.rbx, hr.rbp, hr.r13⟩, hk1, idx_succ h12, hlt,
          hmod.trans (cg_true (d := dOf A x) hiQ hiP hc2)⟩
      · simp only [MemF, TryX, TaskCells]
        rw [← hr.rbx]
        xsep hm
      · omega
    ·
      rename BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 => h0
      rw [ans_false hrax h0] at hc2
      xend
      refine ret_try ha hk1 (hmod.trans (cg_false (d := dOf A x) hiQ hiP hc2)) hr.rsp rfl rfl
        ⟨rfl, rfl, rfl, rfl, hr.r14, hr.r15⟩ hr.kept res_no ?_
      simp only [MemF, TryX, TaskCells]
      rw [← hr.rbx]
      xsep hm

end

end ConLecheX86.F2.Prove.F9.Sg.Try
