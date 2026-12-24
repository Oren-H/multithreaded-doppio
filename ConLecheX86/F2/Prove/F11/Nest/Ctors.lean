import ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
import ConLecheX86.F2.Prove.F11.Nest.CtorsCs
import ConLecheX86.Prove.F11.Nest.NestLemmas
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Ctors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)

variable [XHost] (T : TierI)

theorem meas_u4n_u4 (x : IArgs T NCsA) (i j : Nat) (g g' : Gh T.V) (cv cv' : CValH) (nF nF' : Nat)
    (cs1 cs2 : List (CValH × Nat)) (ks ks' : List NestFieldKind) (cur cur' : Handle)
    (ns2 ns2' : NestState) (cl cl' : Handle) (kw kw' nl nl' : List (BitVec 32)) (hj : j < 2 ^ 32) :
    meas T x (.u4 i (j + 1) g' cv' nF' cs2 ks' cur' ns2' cl' kw' nl') <
      meas T x (.u4n i j g cv nF cs1 ks cur ns2 cl kw nl) := by
  simp only [meas]; lia

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_u4n (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (root : Bool) (Fb : Nat) : Stmt.r_u4n T EL nd root Fb := by
  intro k hk x R ra t i j g cv nF cs' ks cur ns2 closed kw nl
  xenter hk
  obtain ⟨hb, hfr, hent, hse, hlcur, hlcl, hj8, hjnF, hak, hacc, hns2, hrun⟩ := hpre
  obtain ⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩ := id hb
  have hj32 : j < 2 ^ 32 := by have := hak.2.2.2; lia
  have hslot : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have h1 := hcom.guard
    have h2 := hcom.slack
    unfold cStackSlack at h2
    lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard hslot
  have e8 : t.regs.rsp.toBitVec - 40#64 = s.regs.rbp.toBitVec + 64#64 := by rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ediff : ((s.regs.rbp.toBitVec + 64#64) - (t.regs.rsp.toBitVec - 104#64)).toNat = 64 := by
    rw [← e8]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hw8 : WrOK (s.regs.rbp.toBitVec + 64#64) 8 := hsw.within (by rw [ediff]; lia)
  have hr8 : RdOK (s.regs.rbp.toBitVec + 64#64) 8 := RdOK.of_wr hw8
  refine ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent (P' := ((s.regs.rbp.toBitVec + 64#64) ↦₆₄ g.sl.getD 8 0#64) ∗
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 104#64) ↦₆₄ g.sl.getD 0 0#64) ∗
      ((t.regs.rsp.toBitVec - 96#64) ↦₆₄ g.sl.getD 1 0#64) ∗
      ((t.regs.rsp.toBitVec - 88#64) ↦₆₄ g.sl.getD 2 0#64) ∗
      ((t.regs.rsp.toBitVec - 80#64) ↦₆₄ g.sl.getD 3 0#64) ∗
      ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ g.sl.getD 4 0#64) ∗
      ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ g.sl.getD 5 0#64) ∗
      ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ g.sl.getD 6 0#64) ∗
      ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ g.sl.getD 7 0#64) ∗
      ((ImgU T nd x g i nF s.regs.rsp.toBitVec ∗ Arrays g.sl kw nl) ∗ R))) ?_ ?_
  · simp only [FrameC, e8]
    xent
  xrun hk
  xcut (Cut.u4 i (j + 1) { g with sl := g.sl.set 8 (BitVec.ofNat 64 (j + 1)) } cv nF cs' ks cur ns2 closed kw nl)
  · refine ⟨⟨⟨hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom,
      ⟨hre.rep, hre.geom, hre.ext, hre.fuel, hre.ext_pk, hre.acc, hre.rtle, hre.roomOK, hre.racc, hre.nsroom,
        hre.olive, hre.tie, hre.env⟩, hr12, hile, hr13, houts, ?_, ?_, ?_⟩, hfr, hent, ⟨?_, ?_⟩, hlcur, hlcl, ?_, by lia, hak,
      (by unfold ArraysAcc at hacc ⊢; rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 4 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 5 _ (by decide)]; exact hacc),
      hns2, hrun⟩
    · simpa using hlen
    · rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ _ _ _ (by decide)]; exact hs0
    · rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ _ _ _ (by decide)]; exact hs1
    · rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ _ _ _ (by decide)]; exact hse.1
    · rw [ConLecheX86.Prove.F11.Nest.getD_set_ne _ _ _ _ (by decide)]; exact hse.2
    · rw [ConLecheX86.Prove.F11.Nest.getD_set_eq _ _ _ (by lia)]
  ·
    have eimg : ∀ r, ImgU T nd x { g with sl := g.sl.set 8 (BitVec.ofNat 64 (j + 1)) } i nF r =
        ImgU T nd x g i nF r := fun _ => by
      simp only [ImgU, spanU_mk T x g nF (ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 4 _ (by decide)) (ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 5 _ (by decide)) rfl]
    have earr : Arrays (g.sl.set 8 (BitVec.ofNat 64 (j + 1))) kw nl = Arrays g.sl kw nl := by
      simp only [Arrays, ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 4 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 5 _ (by decide)]
    simp only [FrameC, eimg, earr, e8, ConLecheX86.Prove.F11.Nest.getD_set_eq _ _ _ (show 8 < g.sl.length by lia),
      ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 0 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 1 _ (by decide),
      ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 2 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 3 _ (by decide),
      ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 4 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 5 _ (by decide),
      ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 6 _ (by decide), ConLecheX86.Prove.F11.Nest.getD_set_ne _ 8 7 _ (by decide)]
    rw [show BitVec.ofNat 64 (j + 1) = g.sl.getD 8 0#64 + 1#64 by
      rw [hj8]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia]
    xsep hm
  · exact meas_u4n_u4 T x i j g _ cv cv nF nF cs' cs' ks ks cur cur ns2 ns2 closed closed kw kw nl nl hj32
