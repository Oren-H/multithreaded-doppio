import ConLecheX86.F2.Prove.F7.Infer.AppPlain
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

set_option maxHeartbeats 1000000 in
theorem r_sn {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (g : G W) (ta : Handle) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.sn g ta) := by
  xenter hk
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hi', dom, body, hv, hM⟩ := hpre
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hpw := pi_word hok.arena hv
  obtain ⟨-, hlb⟩ := pi_live hok.wf hv
  have hb32 := (live_facts hok hlb).2.2.2.2
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  rw [← h15', ← h14']
  have hrbx : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = body :=
    zx_unit hpw.2 hb32
  have hr13 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := add1_toNat (by omega)
  have hL : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false →
      q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 →
      q.regs.r13.toBitVec = s.regs.r13.toBitVec + 1#64 →
      q.regs.rbx.toBitVec.toNat = body → LoopRegs W n y t g q := by
    intro q e1 e2 e3 e5 e6 e7 e8 e9
    refine ⟨by rw [e1, e2]; exact hbp, by rw [e2]; exact hsp, e3, hkept, by rw [e5]; exact h14, by rw [e6]; exact h15,
      by rw [e7]; exact h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hnd16, hnd,
      by rw [e2]; exact hlim, by rw [e8, hr13]; omega, by rw [e9]; exact hlb,
      hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩
  have hfn := hf.next hok.wf hv
  xrun hk
  case ht =>
    rename_i hlt
    have hlt' : s.regs.r13.toBitVec.toNat + 1 < g.args.length := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hr13] at hlt
      exact hlt
    xcut (.st g)
    case pre =>
      refine ⟨⟨hL _ rfl rfl (by first | rfl | exact hdf) rfl rfl rfl rfl hrbx, ?_, ?_⟩, ?_⟩
      · show PlainLoop W y g (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat (s.regs.r13.toBitVec + 1#64).toNat
        rw [hrbx, hr13]; exact hfn
      · show _ = spW L W K n y
          (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
          (pend W g (s.regs.r13.toBitVec + 1#64).toNat) (g.args.drop (s.regs.r13.toBitVec + 1#64).toNat) g.σ
        rw [hrbx, hr13]; exact hM
      · show (s.regs.r13.toBitVec + 1#64).toNat < g.args.length
        rw [hr13]; exact hlt'
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14']
      xsep hm
    case meas =>
      show 4294967296 * (4 * (g.args.length - (s.regs.r13.toBitVec + 1#64).toNat) + 3) <
        4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat))
      rw [hr13]; omega
  rename_i hge
  have hik' : s.regs.r13.toBitVec.toNat + 1 = g.args.length := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hr13] at hge
    omega
  xcut (.send g)
  case pre =>
    refine ⟨⟨hL _ rfl rfl (by first | rfl | exact hdf) rfl rfl rfl rfl hrbx, ?_, ?_⟩, ?_⟩
    · show (s.regs.r13.toBitVec + 1#64).toNat = g.args.length
      rw [hr13]; exact hik'
    · show _ = instListRevHF2 (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
        (pend W g (s.regs.r13.toBitVec + 1#64).toNat) 0 g.σ
      rw [hrbx, hr13, hM, hik', List.drop_length, spW_nil]
    · show PlainLoop W y g (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat (s.regs.r13.toBitVec + 1#64).toNat
      rw [hrbx, hr13]; exact hfn
  case mem =>
    simp only [LoopMem, KCells_eq, free24]
    rw [← h15', ← h14']
    xsep hm
  case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
