import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code)

theorem mo_room_acc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 4000000 in
theorem r_outside {k : Nat} (hk : XInfixAt code k) (nd nN : Nat) (hnN : 112 + nN ≤ nd)
    (hq : QuotSlot T.V)
    (hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L nN).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) :
    (cuts T L nd a R ra t g).Region ((majorOfC T L nd).Outcome 0 a R ra t) .outside := by
  xenter hk
  obtain ⟨⟨hsp104, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hbx, hbp, h12, h13, hcx, hI32, hspk, hroomA, htopA, hmodel⟩⟩ := hpre
  obtain ⟨⟨-, -, ⟨hdi, hsi, hdx, hcx0, hr8, hr9, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, -⟩, hrep, hφ, hlim,
    hneed, hroom⟩, hxE⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrh, hrm⟩, harea⟩ := id hacc
  obtain ⟨hhs, hqn⟩ := hq a.fe a.σ.store a.x.hs hrep.2.2.2.1
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  rw [outMem_eq, ← hS']
  simp only [FindMemS, F7.KCells, StoreCells2]
  have hH11 : RdOK (s.regs.r14.toBitVec + 8236#64) 4 := by
    have e : s.regs.r14.toBitVec + 8236#64 = a.S + 8192#64 + BitVec.ofNat 64 44 := by rw [hS']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; exact RdOK.sub hka.2.2.2.1 44 4 (by lia)
  have hb104 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := by rw [hsp104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  obtain ⟨hsr, hsw⟩ := (hs0 ▸ harea : StackArea a.lo t.regs.rsp.toBitVec).guard (slack := 104) (by lia)
  rw [← hb104, show 104 + 8 = 112 from rfl] at hsr hsw
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, any_rest (by xent) hm⟩
  rename_i hnq
  have hne : g.I ≠ hslotN a.x.hs 11 := by
    intro e
    have h1 : BitVec.setWidth 32 s.regs.rcx.toBitVec = a.x.hs.getD 11 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, hslotN] at e ⊢
      rw [hcx, e, Nat.mod_eq_of_lt (BitVec.isLt _)]
    rw [h1] at hnq; simp at hnq
  have hwf : a.σ.store.WF := hrep.1.wf
  obtain ⟨hIN, -, -, -, -⟩ := const_facts hrep.1.wf2 hspk.2.2.2
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp104, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hareaC : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := (hs0 ▸ harea : StackArea a.lo t.regs.rsp.toBitVec).below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hle1 : a.rt.toNat ≤ (topA a.rt g.args.length).toNat := by rw [htopA]; lia
  refine wpS_callIE T (F := FrameF ra t s.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec + 56#64) 8 ∗
      ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ BitVec.ofNat 64 a.a.mty) ∗ memRegion (s.regs.rsp.toBitVec + 40#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 g.hd) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.a.fvA) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.pfvs.length) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.pfA) ∗
      cells a.a ∗ memRegion a.rt 64 ∗ IbList (a.rt + 64#64) (g.args.map (BitVec.ofNat 32)) ∗
      memRegion (a.rt + 64#64 + BitVec.ofNat 64 (4 * g.args.length))
        (round8 (4 * g.args.length) - 4 * g.args.length) ∗ R) (by xtgt) hnc
    (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, topA a.rt g.args.length, a.rl, ⟨g.I, a.a.E⟩⟩ :
      IArgs T ConLecheX86.F2.Prove.F11.Nest.NC)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [IAt, F7.KCells, StoreCells2, ConLecheX86.F2.Prove.F11.Nest.ctnSig]
    rw [hS']
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs =>
    refine ⟨?_, hIN⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = g.I
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), hcx, Nat.mod_eq_of_lt hI32]
  case hxargs => exact hxE
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nN + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroomA
  case hacc => exact hka
  case hracc => exact mo_room_acc_mono hra hle1 (hroomA.le2)
  case hxacc => trivial
  case harea => exact hareaC
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 13 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM hres hrep1 hg1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp1
    simp only [IAt, ConLecheX86.F2.Prove.F11.Nest.ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.out, emp_sepConj]
    cases v with
    | none =>
      dsimp only [ConLecheX86.F2.Prove.F11.Nest.ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.res] at hres
      xrun hk
      all_goals try (xend; exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, rfl, hkept⟩,
        any_rest (by xent) hm⟩)
    | some nc =>
      obtain ⟨n, cs⟩ := nc
      dsimp only [ConLecheX86.F2.Prove.F11.Nest.ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.res] at hres
      xrun hk
      all_goals try (xend; exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, rfl, hkept⟩,
        any_rest (by xent) hm⟩)
      rename_i hje hjb haf
      have hr1 : s1.regs.rax.toBitVec.toNat = n := hres.1
      have hn : n ≤ g.args.length := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hjb
        lia
      have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq; rw [hr1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      xcut (.closed ⟨n, cs, s1.regs.rdx.toBitVec, rt1, σ1⟩ ⟨x1, σ1, φ1⟩)
      · exact ⟨⟨hsp104, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
          ⟨hI32, hspk, hroomA, htopA, hmodel⟩,
          ⟨⟨hslotN a.x.hs 11, hqn, hne⟩, hM, hn, hres.2.1, hroom1, hrt1, hext1, hres.2.2.1, hres.2.2.2.2⟩,
          ⟨hrep1, ⟨hg1, hxp1⟩, hacc1, hext1, hφ1, hext1_pk⟩, ⟨hbx, hbp, h12, Nat.zero_le _, rfl⟩⟩
      · rw [hrax] at hm
        simp only [CMem, Slots, Recs]
        xsep hm
      · lia

/-! ## Segment 1, and the outside arm from the four segments -/

theorem seg_outside {k : Nat} (hk : XInfixAt code k) (nd nN : Nat) (hnN : 112 + nN ≤ nd) (hq : QuotSlot T.V)
    (hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L nN).Meets 0 (Kraken.Labels.label! "ib_nest_container")) :
    SegOutside T L nd :=
  fun a R ra t g => r_outside T L hk nd nN hnN hq hnc a R ra t g

theorem major_of_outside {k : Nat} (hk : XInfixAt code k) (nd nN : Nat) (hnN : 112 + nN ≤ nd) (hq : QuotSlot T.V)
    (hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L nN).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hC : SegClosed T L nd) (hN : SegNames T L nd) (hA : SegAny T L nd) :
    OutsideRegion T L nd :=
  outside_of_segs T L nd (seg_outside T L hk nd nN hnN hq hnc) hC hN hA

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
