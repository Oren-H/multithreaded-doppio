import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideOkCut
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideNone
import ConLecheX86.F2.Prove.F11.G4T.MajorOfMemok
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
import ConLecheX86.F2.Prove.F5.Spine2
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
import ConLecheX86.F2.Prove.F11.Blk.CGModel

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
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)

/-- A memory assertion's witness, taken out. -/
theorem ok_wpS_ex [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- A pure fact of the memory assertion, taken out. -/
theorem ok_wpS_pure [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem seg_outok {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd) : SegOutok T L nd := by
  intro a R ra t g c kk rt2 nIdx
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hfix, hnc, hkok, hok⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, hmroom⟩, hrep, -, -, hneed, hroom0⟩,
    hxa⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrh, hrm⟩, harea⟩ := id hacc
  obtain ⟨hbx, hbp, h12, hroom2, h12le, hnI32, hmod, hnIroom⟩ := hok
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 104) (by omega)
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec := by
    rw [hsp]; exact BitVec.add_sub_cancel _ _
  rw [e104] at hsr hsw
  have hle2 : (topA a.rt g.args.length).toNat ≤ a.rl.toNat := hfix.2.2.1.le2
  have htopA : (topA a.rt g.args.length).toNat = a.rt.toNat + 64 + round8 (4 * g.args.length) := hfix.2.2.2.1
  have htop1 : (topA a.rt g.args.length).toNat ≤ c.rt1.toNat := hnc.2.2.2.2.2.1
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hr8le : 4 * g.args.length ≤ round8 (4 * g.args.length) := by unfold round8; omega
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hwt : WrOK s.regs.rbp.toBitVec 64 := by
    rw [hbp]; refine WrOK.within hwr ?_
    rw [BitVec.sub_self, BitVec.toNat_zero]; omega
  have hv3 : kk.σ.store.viewE? g.hd = some (.const g.I g.us) := hkok.2.2.2.1.viewE? hfix.2.1.2.2.2
  have hlf := F5.Spine.live_facts hkok.1.1 hv3
  obtain ⟨hcgI, hcgU, hcg4⟩ := ConLecheX86.F2.Prove.F11.Blk.cgNode_const hkok.1.1.wf2 hkok.1.1.arena hv3
  have hidx : g.hd + 3 < kk.x.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcg4
  have hidx4 := (fun (n : Nat) (h : n + 4 ≤ kk.x.img.us.length) => h) g.hd hcg4
  have hhd64 : (BitVec.ofNat 64 g.hd).toNat = g.hd := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hlf.2.2.2.2; omega)
  have hrd15 : RdOK s.regs.r15.toBitVec (4 * kk.x.img.us.length) := by
    rw [hB15]; exact RdOK.of_wr hkok.2.2.1.1.2.1
  simp only [OkMem, Recs, ConLecheX86.F2.Prove.F11.Nest.CtsOut, IbTargetMajorOf.cells, IbList, FrameF, F7.KCells, StoreCells2]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine ok_wpS_ex (entails_refl _) fun cw => ?_
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine ok_wpS_pure (entails_refl _) fun ⟨hrep_cs, hloc, hc1, hc2⟩ => ?_
  have hrl1 : c.rt1.toNat ≤ a.rl.toNat := hnc.2.2.2.2.1.le2
  have hrtc : a.rt.toNat ≤ c.cA.toNat := by omega
  have hrdc : RdOK c.cA 8 := by
    refine RdOK.within (RdOK.of_wr hwr) ?_
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hrtc)]
    omega
  rw [tmaj_split a.rt, ← hbp, ← hbx, ← hB15, pointsToWords64_cons]
  have hI32 : g.I < 2 ^ 32 := hfix.1
  have hhd32 : g.hd < 2 ^ 32 := hlf.2.2.2.2
  have hus32 : g.us < 2 ^ 32 := Nat.lt_trans (const_kids hkok.1.1.wf2 hv3).2 hhd32
  have hx0 : (kk.x.img.us.getD ((BitVec.ofNat 64 g.hd).toNat + 2) 0#32).toNat = g.I := by
    rw [hhd64]; exact hcgI
  have hy0 : (kk.x.img.us.getD ((BitVec.ofNat 64 g.hd).toNat + 3) 0#32).toNat = g.us := by
    rw [hhd64]; exact hcgU
  have hn32 : c.n < 2 ^ 32 := hnc.2.2.2.1
  have hcs32 : c.cs.length < 2 ^ 32 := hnc.2.2.2.2.2.2.2.1
  have hctors : ∀ c' ∈ c.cs, 3 * c'.2 < 2 ^ 32 := hnc.2.2.2.2.2.2.2.2
  have hx1 : (BitVec.setWidth 32 (BitVec.ofNat 64 c.n)).toNat = c.n :=
    sw32_toNat (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) hn32
  have hy1 : (BitVec.setWidth 32 (BitVec.ofNat 64 nIdx)).toNat = nIdx :=
    sw32_toNat (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) hnI32
  have hy2 : (BitVec.setWidth 32 (BitVec.ofNat 64 a.a.pfvs.length)).toNat = a.a.pfvs.length :=
    sw32_toNat (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) hpf
  have hx7 : (BitVec.setWidth 32 (BitVec.ofNat 64 c.cs.length)).toNat = c.cs.length :=
    sw32_toNat (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) hcs32
  have hsl := spine_live hrep.1.wf2 hlive hfix.2.1.2.2.1
  have hargs32 : ∀ x ∈ g.args, x < 2 ^ 32 := fun x hx => (hsl x hx).2
  have hb104 : (s.regs.rsp.toBitVec + 104#64).toNat = s.regs.rsp.toBitVec.toNat + 104 := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    have := harea'.2.1
    rw [← hsp]; omega
  have hlo104 : a.lo.toNat + 104 ≤ (s.regs.rsp.toBitVec + 104#64).toNat := by rw [← hsp]; omega
  xrun hk
  xend
  rw [hbp, h12, hB15, hbx] at hm
  refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (outV T a g c nIdx) kk.σ kk.x kk.φ rt2 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmod, ⟨hnIroom, fun _ => hctors⟩, hkok.1, hkok.2.1.1, hkok.2.2.1, hkok.2.2.2.1, hkok.2.2.2.2.1, hkok.2.2.2.2.2, ?_,
      hroom2⟩ hkok.2.1.2 ?_
  · show s.regs.rsp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp, BitVec.add_assoc]; rfl
  · omega
  · rw [hsp, frame13b hlo104 hb104]
    refine SepProp.Satisfies.mono (entails_trans ?_ (post_mono (entails_refl _) (entails_refl _)
      (out_none a.a _ a.rt c.cA c.rt1 rt2 g.args c.n nIdx g.I g.us c.cs cw
        (kk.x.img.us.getD ((BitVec.ofNat 64 g.hd).toNat + 2) 0#32)
        (kk.x.img.us.getD ((BitVec.ofNat 64 g.hd).toNat + 3) 0#32)
        (BitVec.setWidth 32 (BitVec.ofNat 64 c.n)) (BitVec.setWidth 32 (BitVec.ofNat 64 nIdx))
        4294967295#32 (BitVec.setWidth 32 (BitVec.ofNat 64 a.a.pfvs.length))
        (BitVec.setWidth 32 (BitVec.ofNat 64 c.cs.length)) 0#32 0#64
        hx0 hy0 hx1 hy1 rfl hy2 hx7 rfl rfl hbp hnc.2.2.1 hargs32 hrep_cs hloc htopA hc1 hc2 h12le))) hm
    simp only [sig, IbTargetMajorOf.cells, F7.KCells, StoreCells2, IbList, pointsToWords64_cons]
    xent

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
