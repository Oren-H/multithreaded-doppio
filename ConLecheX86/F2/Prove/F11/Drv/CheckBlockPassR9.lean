import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassModel
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.TierXW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.Pass

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)
variable {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}
set_option maxRecDepth 8192 in
theorem r9 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (nd na : Nat) (hna : na ≤ nd)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) (h10 : Reg10 T L FA nd k a R ra t) :
    Reg9 T L FA nd k a R ra t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 σ5 σ6 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms s5 rt4 outs nsF2 O Q seeds ns' Lt as
    E0 hrc hbx hbp h12 hax hdx hok hf4 hnp hcls hpos hcs hkl hns hx5 hroomN hQL hrtL hasl hgrt hlive hnf hcv hE0
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal0⟩ := id hrc
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, hrbP⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hok
  have hrl := s.regs.rsp.toBitVec.isLt
  rw [hs0] at harea hneed
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨hsr, hsw⟩ : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells
  simp only [b0, List.drop_succ_cons, List.drop_zero]
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F9) (by xtgt) hal (⟨a.S, a.B, fe1, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨56⟩⟩ : IArgs T G2.AlA)

    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => rfl
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 13 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ7 x7 φ7 rt7 hM7 hres7 hrep7 hgeo7 hka7 hext7 hφ7 hext7_pk hrt7 hroom7 hkeep
    intro m hm
    have hσ7 : σ7 = g.σ := by cases hM7; rfl
    subst hσ7
    delta IAt at hm
    dsimp only at hm
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
    obtain ⟨⟨hax1, hrt1⟩, hm⟩ := sat_pure_front hm
    rw [show round8 56 = 56 from rfl] at hrt1 hm
    rw [hdx] at hm
    refine h10 _ ⟨g.σ, x7, φ7, rt7⟩ fe1 p1 σ1 σ2 σ3 σ4 σ5 σ6 r1 hdr0 hdr1 C ctx holes cw rt2 rt3
      x rd ms s5 rt4 outs nsF2 O Q seeds ns' Lt as g.rt E0
      ?rc ?bx ?bp ?r12 ?r13 ?ax ?ok hf4 hnp hcls hpos hcs hkl hns hx5 hroomN hQL hrtL hasl hgrt hrt1 hlive hnf hcv
      (hE0.trans (Nest.EnvPfxKeep.of_eq (congrArg L.img hkeep))) m ?mem
    case rc => exact ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal0⟩
    case bx => exact hbx
    case bp => exact hbp
    case r12 => exact h12
    case r13 => exact hax
    case ax => exact hax1
    case ok =>
      exact ⟨hrep7, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo7, hka7, ConLecheX86.Model.Store.Ext.trans hext hext7, Nat.le_trans hφ7 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext7 hext_pk hext7_pk),
        Nat.le_trans hrt (by lia), hroom7⟩
    case mem =>
      delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells
      dsimp only [afterCall]
      refine any_frame (A := anyHeap) ?_
      xsep hm

end ConLecheX86.F2.Prove.F11.Drv.Pass
