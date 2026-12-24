import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveLs u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

variable [XHost] (T : TierI) (L : EnvLink T.V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_nbv {k : Nat} (hk : XInfixAt code k) (nd n0 : Nat) (h0 : 112 + n0 ≤ nd)
    (hal0 : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (lvls : Handle) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.nbv g lvls) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hnest, hrax, hqrt, hw4, hlvs, hlv⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; lia
  have hw48 := rec_wr hra hrbx hrl 48 (by lia)
  have hw40 := rec_wr hra hrbx hrl 40 (by lia)
  have hr48 := rec_rd hra hrbx hrl 48 (by lia)
  have hn32 : min (aCnP T a) (aRP T a) < 2 ^ 32 := by lia
  have hraxv : s.regs.rax.toBitVec = BitVec.ofNat 64 (min (aCnP T a) (aRP T a)) := by
    apply BitVec.eq_of_toNat_eq; rw [hrax, BitVec.toNat_ofNat]; lia
  have hgrt := g.rt.isLt
  have hnn : ∀ lv pins, a.a.rl.fire ≠ .nested lv pins := by
    intro lv pins h; rw [h] at hnest; simp [isNested] at hnest
  delta FrameA FrameB RoomU
  rw [words9 hrbx.symm hwl, RecC]
  xrun hk
  xcallKWa hal0 with
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨4 * min (aCnP T a) (aRP T a)⟩⟩ : IArgs T AlA)
    (frame := F1)
  case hmem =>
    simp only [IAt]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    show (s.regs.rax.toBitVec * 4#64).toNat = 4 * min (aCnP T a) (aRP T a)
    rw [hraxv, BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl]
    lia
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + n0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hw => trivial
  case hacc => exact hka
  case hracc => exact roomAcc_mono hra (show a.rt.toNat ≤ g.rt.toNat by lia) hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    have hσ1 : σ1 = g.σ := by
      have h : (pure () : RM Unit) g.σ = .ok (v1, σ1) := hm1
      cases h; rfl
    subst hσ1
    have hgeo1' : IGeom T g.x x1 := hgeo1
    have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
    have hφ1' : φ1 ≤ g.φ := hφ1
    have henv1' : x1.env = g.x.env := henv1
    simp only [IAt]
    simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
    refine wpS_pure_front' ?_
    rintro ⟨hrax1, hrtn⟩
    have hrax1' : s1.regs.rax.toBitVec = g.rt := hrax1
    xrun hk
    xcut (.bv ⟨g.σ, x1, φ1, rt1, [g.w.getD 0 0#64, g.w.getD 1 0#64, g.w.getD 2 0#64, g.w.getD 3 0#64,
      g.w.getD 4 0#64, g.rt, BitVec.ofNat 64 (min (aCnP T a) (aRP T a)), g.w.getD 7 0#64, g.w.getD 8 0#64], g.rt⟩
      lvls [])
    · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1', henv1'.trans henv, hka1, hext.trans hext1, Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
        by rw [← hqrt]; exact hq1, hrt1', hroom1, rfl, hcnP, hmI, hrP, hnF⟩, hnest, ?_, Nat.zero_le _, ?_, hw4, rfl, rfl,
        ?_, Leaf.LiveLs.ext hext1 hlv, fun h hh => absurd hh (List.not_mem_nil)⟩
      · show (0#64 : BitVec 64).toNat = 0
        rfl
      · show rt1.toNat = g.rt.toNat + round8 (4 * min (aCnP T a) (aRP T a))
        exact hrtn
      · intro v σ' h
        refine headRun_ok T hlvs ?_
        rw [params_bvars T hnn, ← @bvRest_start RState T.I]
        exact h
    · delta FrameA FrameB RoomU LPart
      dsimp only
      rw [words9 hrbx.symm rfl, RecC]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_nil, Nat.mul_zero, Nat.sub_zero,
        BitVec.add_zero, show IbList g.rt (u32s []) = emp from rfl, emp_sepConj]
      rw [hrax1', hraxv] at hm
      rw [← hqrt] at hm ⊢
      xsep hm
    · show 4 + (min (aCnP T a) (aRP T a) - ([] : List Handle).length) < 2 ^ 34 + 4
      simp only [List.length_nil]
      lia

end ConLecheX86.F2.Prove.F11.Iota.PA
