import ConLecheX86.F2.Prove.F11.G2.SumCtorCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.SumCtorR2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree am_get_bind
  am_bind_ok am_bind_inv am_pure_inv am_pure_eq am_unwrap am_fail_ne viewApp_eq viewFVarTy_eq etag tagOf_eq
  tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok r_pins_at16 r_pins_eq32 r_pins_take r_pins_drop)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section R2

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_pins_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T SumA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((sumC T nd).Outcome 0 a R ra t) (.pins g) := by
  xenter hk
  obtain ⟨hb, hrbx, hrsi, hrdi, hrcx, hjP, hpref, hσ⟩ := hpre
  have hb' := hb
  obtain ⟨htsp, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh, hinE, hel,
    hnidx, hinC, hcl, hnF, hpm, hxq, hcq, hxa, hext0, hext9, hrep, hgeo, hka, hext, hφ, hext_pk, hr1, hr2, hr3, hr4,
    hroom, henvB⟩ := hb'
  obtain ⟨-, hra, ⟨hRacc, -⟩, harea⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (96 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
  rw [hts] at hsr hsw
  have hpm' := hpm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlx, hlc, -⟩ := hpm'
  have hinH' : InRO a.a.R s.regs.rbx.toBitVec g.st.hdr := by rw [hrbx]; exact hinH
  have hrh : RdOK s.regs.rbx.toBitVec (8 * g.st.hdr.length) := roAcc_rd hRacc hinH'
  obtain ⟨hhl, -, -, hRS, -⟩ := id hsh
  have hhl8 : 8 < g.st.hdr.length := by rw [hhl]; decide
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hrA : RdOK s.regs.rsi.toBitVec (4 * (a.a.p.nP + (sms a.a).nIdx)) := by
    rw [hrsi]
    have := RdOK.of_wr (hwr.sub (g.st.A.toNat - a.rt.toNat) (4 * (a.a.p.nP + (sms a.a).nIdx)) (by
      have := hroom.le2; omega))
    rwa [show a.rt + BitVec.ofNat 64 (g.st.A.toNat - a.rt.toNat) = g.st.A by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := g.st.A.isLt; omega] at this
  have hrC : RdOK s.regs.rdi.toBitVec (4 * a.a.p.nP) := by
    rw [hrdi]
    have := RdOK.of_wr (hwr.sub (g.st.cqL.toNat - a.rt.toNat) (4 * a.a.p.nP) (by
      have := hroom.le2; omega))
    rwa [show a.rt + BitVec.ofNat 64 (g.st.cqL.toNat - a.rt.toNat) = g.st.cqL by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := g.st.cqL.isLt; omega] at this
  have hlA : (u32s g.st.xargs).length = a.a.p.nP + (sms a.a).nIdx := by simp [u32s, hlx]
  have hlC : (u32s g.st.cq.1).length = a.a.p.nP := by simp [u32s, hlc]
  delta LoopMem
  refine wpS_conseq (fun m hm => Satisfies.mono (r_pins_at16 (ro_take hinH')) hm) ?_
  rw [← hrsi, ← hrdi]
  have hNP32 : a.a.p.nP < 2 ^ 32 := by
    obtain ⟨-, -, hNP, -⟩ := id hsh
    rw [← hNP]; exact BitVec.isLt _
  have hnF32 : (sc a.a).2 < 2 ^ 32 := by rw [← hnF]; exact BitVec.isLt _
  have hwf : g.st.σ9.store.WF := by rw [← hσ]; exact hrep.1.wf
  xrun hk
  case ht.h =>
    have heq : s.regs.rcx.toBitVec = s.regs.r13.toBitVec := by assumption
    have hjn : g.j = a.a.p.nP := by
      have := congrArg BitVec.toNat heq
      omega
    xrun hk
    have hrs : BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.hdr.getD 2 0#64 >>> 32)) =
        BitVec.ofNat 64 a.a.p.resSort := by
      apply BitVec.eq_of_toNat_eq
      have e1 : (BitVec.setWidth 32 (g.st.hdr.getD 2 0#64 >>> 32)).toNat = a.a.p.resSort := hRS
      rw [zx, BitVec.toNat_ofNat, e1, Nat.mod_eq_of_lt]
      rw [← e1]; exact Nat.lt_trans (BitVec.isLt _) (by decide)
    xcut (.doms ⟨g.st, 0, g.σ, g.x, g.φ⟩)
    · refine ⟨hb, rfl, Nat.zero_le _, r_pins_take hlc (fun i hi => hpref i (by omega)), ?_⟩
      show @DoneF RState T.I a.fe g.st.xq.1 g.st.σ9 0 g.σ
      rw [hσ]; exact @DoneF.zero RState T.I a.fe g.st.xq.1 g.st.σ9
    · rw [hrsi, hrdi, hrs] at hm
      delta LoopMem
      dsimp only
      refine Satisfies.mono (r_pins_at16 (ro_give hinH')) ?_
      xsep hm
    · show 2 ^ 62 + ((sc a.a).2 - 0) < 2 ^ 63 + (a.a.p.nP - g.j)
      omega
  case h.hf =>
    have hne : (s.regs.rcx.toBitVec == s.regs.r13.toBitVec) = false := by assumption
    have hjn : s.regs.rcx.toBitVec.toNat < a.a.p.nP := by
      have h0 : s.regs.rcx.toBitVec ≠ s.regs.r13.toBitVec := by simpa using hne
      have : s.regs.rcx.toBitVec.toNat ≠ s.regs.r13.toBitVec.toNat := fun h => h0 (BitVec.eq_of_toNat_eq h)
      omega
    xrun hk
    case ht =>
      xend
      exact ibXC.out_end T GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept (r_pins_drop hm)
    case h.h.hf.h =>
      have hv : (u32s g.st.xargs).getD s.regs.rcx.toBitVec.toNat 0#32 =
          (u32s g.st.cq.fst).getD s.regs.rcx.toBitVec.toNat 0#32 := by assumption
      rw [hrcx] at hv hjn
      have hpj := r_pins_eq32 (xs := g.st.xargs) (ys := g.st.cq.1) (j := g.j) (by rw [hlx]; omega) (by rw [hlc]; omega) (fun h hh => (hxa h hh).lt32 hwf) (fun h hh => (hcq h hh).lt32 hwf) hv
      xcut (.pins ⟨g.st, g.j + 1, g.σ, g.x, g.φ⟩)
      · refine ⟨hb, hrbx, hrsi, hrdi, ?_, (show g.j + 1 ≤ a.a.p.nP by omega), ?_, hσ⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat = g.j + 1
          rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact hpref i hi
          · exact hpj
      · rw [hrsi, hrdi] at hm
        delta LoopMem
        dsimp only
        refine Satisfies.mono (r_pins_at16 (ro_give hinH')) ?_
        xsep hm
      · show 2 ^ 63 + (a.a.p.nP - (g.j + 1)) < 2 ^ 63 + (a.a.p.nP - g.j)
        omega

end R2

end ConLecheX86.F2.Prove.F11.G2.SumCtor
