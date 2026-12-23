import ConLecheX86.F2.Prove.UwL.RBBase

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack HFD)

namespace ConLecheX86.F2.Prove.UwL

namespace RB end RB
open RB

variable [XHost] {W : KView} {E : Env}

/-- The ghost of the tail call `whnf_core(a, 1, d)`. -/
def RB.tailArg (x : KArgs (KView.withEnv W) HDL) (g : St (KView.withEnv W)) (a : Handle) : KArgs (KView.withEnv W) HFD :=
  ⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨a, true, x.a.d⟩⟩

/-- **The tail call's outcome is the routine's.** -/
theorem RB.tail_out {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t s s0 : MachineData} {st : MachineState} {g : St (KView.withEnv W)} {a : Handle}
    (h : (whnfCoreC (KView.withEnv W) E.K E.n).Outcome 0 (tailArg x g a) R ra s st) (hw : Way E x t g (tailX E x a) s0)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) : (Ct W E).Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : ∀ mm : DataMem, Satisfies ((whnfCoreC (KView.withEnv W) E.K E.n).post (tailArg x g a) s.noMem st.data.noMem ∗ R) mm →
      Satisfies ((Ct W E).post x t.noMem st.data.noMem ∗ R) mm := by
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [whnfCoreC, rmC, sepExists_sepConj_left] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    simp only [sepConj_assoc] at hh1
    rw [pure_sepConj] at hh1
    obtain ⟨⟨hrun, hres', hrep, hgeo, hext, hle, hpk⟩, hh1⟩ := hh1
    refine ⟨hh, ?_, hh2⟩
    simp only [tailArg, MachineData.noMem] at hh1 hrun hres' hgeo hext hle hpk
    rw [hsp] at hh1
    have hassoc : (KCells (KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) ⊢
        ((KCells (KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by xent
    simp only [Ct, uwlC, Loop.rmCJ, rmC, MachineData.noMem]
    have hm : E.UW x.e (E.K x.fe E.n x.e) x.fe x.a.d x.a.lim x.a.i x.σ = .ok (some (v, 0), σ') := by
      show unfoldLimHF2 E.L E.C x.fe x.e (kn E x) (E.lr x.fe) x.a.d x.a.lim x.a.i x.σ = _
      rw [hw.step]; exact tail_run hrun
    exact (sepConj_mono_left (Entails.sepExists_right (some (v, 0)) (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ'
      (SepProp.pure_intro ⟨hm, hres', hrep, KGeom.trans hw.geo hgeo, hw.ext.trans hext, by simpa [costUW] using Nat.le_trans hle hw.fuel,
        KPadsKept.trans hw.ext hext hw.pads hpk⟩)))))) hh (hassoc hh hh1)
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13, h14'.trans h14, h15'.trans h15⟩, ?_⟩, Kept.intro, trivial⟩
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh) (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh') hent hh) hm
  · exact out_exh_of hend h14 h15 hm

set_option maxHeartbeats 4000000 in
theorem r_tailv {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (a : Handle) :
    Reg W E (.tailv g a) := by
  intro x R ra t hE hU
  have F := hE.factsB
  xenter hk
  obtain ⟨hw, hsp, hlive, hrax⟩ := hpre
  have hal := hE.al
  have hneed := F.need
  have hnu := hE.nu
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := ConLecheX86.Prove.F7.Whnf.t_of_s hsp
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := F.area.guard (by omega)
  rw [hb] at hsr hsw
  have ha32 : a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hw.rep.1.wf2 hlive
  have hrd0 := rd_d0 (b := s.regs.rsp.toBitVec) (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec)
    (v4 := t.regs.r13.toBitVec) (v5 := t.regs.rdx.toBitVec) (Q := Knot x g s.regs.rsp.toBitVec ∗ R)
  simp only [MemA, TailFr]
  xrun hk
  refine ConLecheX86.F2.Prove.F7.IotaB.ISpine.exitS_tail hC.wc (x := tailArg x g a) (R := R) (ra := ra) (by decide) ?_ ?_ hw.df ?_ ?_ ?_ ?_
  · exact tail_ent (by rw [← hb]; omega)
  · show (s.regs.rsp.toBitVec + 40#64).toNat % 16 = 8
    rw [← hb]; exact hal
  · refine ⟨?_, ?_, ⟨?rdi, rfl, F.rdx, hlive⟩, hw.rep, Nat.le_trans hw.fuel F.n, Nat.le_trans hw.fuel F.top, F.lo, ?_⟩
    · show s.regs.r14.toBitVec = x.S
      rw [hw.r14]; exact F.S
    · show s.regs.r15.toBitVec = x.B
      rw [hw.r15]; exact F.B
    case rdi =>
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = a
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt ha32]
      exact Nat.mod_eq_of_lt (Nat.lt_trans ha32 (by decide))
    · show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 40#64).toNat
      rw [← hb]; omega
  · refine ⟨hw.accB F, trivial, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec + 40#64)
    rw [← hb]; exact F.area
  · show StackAt 0 (s.regs.rsp.toBitVec + 40#64)
    rw [← hb]; exact F.area.guard (by omega)
  · intro m st _ ho
    refine Or.inl (tail_out ho hw ?_ ⟨rfl, rfl, rfl, rfl, hw.r14, hw.r15⟩)
    show s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec
    rw [hb]

end ConLecheX86.F2.Prove.UwL
