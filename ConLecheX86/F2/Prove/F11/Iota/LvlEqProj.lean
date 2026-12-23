import ConLecheX86.F2.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.LvlEqCuts

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

set_option maxHeartbeats 4000000 in
theorem r_proj [I : IndCtx RState] (hI : ILaw I) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n N : Nat)
    (x : KArgs V LE) (R : SepProp) (ra : Int64) (t : MachineData) (a b sn i e sn' i' e' F : Nat) (σc : RState)
    (xc : KImg V) (φc : Nat) :
    (cuts2 V n (N + 1) x R ra t).Region ((lvlEqB V n (N + 1)).Outcome 0 x R ra t)
      (.proj a b sn i e sn' i' e' F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hN, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk⟩, hab, hva, hvb, hF, hFx, hM⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have hBw : WrOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hB]; exact hacc'.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := RdOK.of_wr hBw
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have e : cStackSlack = 1048576 := rfl; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by bv_omega] at hsr hsw
  have hwf := hrep.1.wf
  obtain ⟨-, hfla, -, hsA, ha32⟩ := live_facts2 hrep.1 hva
  obtain ⟨-, hflb, -, hsB, hb32⟩ := live_facts2 hrep.1 hvb
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hsA hsB
  obtain ⟨hfa1, hfa3⟩ : u64At xc.img.us (a + 2) = pack sn e ∧ u64At xc.img.us (a + 6) = BitVec.ofNat 64 i := hfla
  obtain ⟨hfb1, hfb3⟩ : u64At xc.img.us (b + 2) = pack sn' e' ∧ u64At xc.img.us (b + 6) = BitVec.ofNat 64 i' := hflb
  have hle : LiveE σc.store e ∧ e + 3 ≤ a := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hva
  have hle' : LiveE σc.store e' ∧ e' + 3 ≤ b := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hvb
  have hsn : sn < a := ConLecheX86.Prove.F11.Iota.proj_kid hwf hva
  have hsn' : sn' < b := ConLecheX86.Prove.F11.Iota.proj_kid hwf hvb
  have hi64 : i < 2 ^ 64 := ConLecheX86.Prove.F11.Iota.LvlEq.proj_i hwf hva
  have hi'64 : i' < 2 ^ 64 := ConLecheX86.Prove.F11.Iota.LvlEq.proj_i hwf hvb
  have he32 : e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hle.1
  have he'32 : e' < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hle'.1
  have hja : s.regs.rbx.toBitVec.toNat + 8 ≤ xc.img.us.length := by omega
  have hjb : s.regs.rbp.toBitVec.toNat + 8 ≤ xc.img.us.length := by omega
  have hM0 := hM.trans (lvlEq_proj_eq hI hab hva hvb)
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hS, ← hB]
  have hsn32 : sn < 2 ^ 32 := by omega
  have hsn'32 : sn' < 2 ^ 32 := by omega
  have hsa : xc.img.us.getD (a + 2) 0#32 = BitVec.ofNat 32 sn := (u64At_pack hfa1 hsn32 he32).1
  have hsb : xc.img.us.getD (b + 2) 0#32 = BitVec.ofNat 32 sn' := (u64At_pack hfb1 hsn'32 he'32).1
  have hea : xc.img.us.getD (a + 3) 0 = BitVec.ofNat 32 e := (u64At_pack hfa1 hsn32 he32).2
  have heb : xc.img.us.getD (b + 3) 0 = BitVec.ofNat 32 e' := (u64At_pack hfb1 hsn'32 he'32).2
  xstep 9
  ·
    rename_i h1
    simp only [beq_eq_false_iff_ne, ne_eq] at h1
    have e1 : ¬ (sn = sn' ∧ i = i') := by
      rintro ⟨rfl, -⟩
      apply h1
      rw [hbx, hbp, hsa, hsb]
    rw [if_neg e1] at hM0
    xrun hk
    xend
    exact le_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
      ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 hM0 rfl hrep hgeo hext hφ hext_pk
      (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)
  ·
    rename_i _ h2
    simp only [beq_eq_false_iff_ne, ne_eq] at h2
    have e1 : ¬ (sn = sn' ∧ i = i') := by
      rintro ⟨-, rfl⟩
      apply h2
      rw [hbx, hbp, hfa3, hfb3]
    rw [if_neg e1] at hM0
    clear h2 hfa1 hfa3 hfb1 hfb3
    generalize u64At xc.img.us (s.regs.rbx.toBitVec.toNat + 6) = A
    generalize u64At xc.img.us (s.regs.rbp.toBitVec.toNat + 6) = A'
    xrun hk
    xend
    exact le_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
      ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 hM0 rfl hrep hgeo hext hφ hext_pk
      (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)
  ·
    rename_i h1 h2
    rw [hbx, hbp, hsa, hsb] at h1
    rw [hbx, hbp, hfa3, hfb3] at h2
    have e1 : sn = sn' := by
      have := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at this
      omega
    have e2 : i = i' := by
      have := congrArg BitVec.toNat h2
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [if_pos ⟨e1, e2⟩] at hM0
    have hrbx : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = e := by
      rw [hbx]; exact unit_val hea he32
    have hrbp : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = e' := by
      rw [hbp]; exact unit_val heb he'32
    xrun hk
    xcut (Cut.top e e' F σc xc φc)
    case pre =>
      exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt,
        hacc, harea, hN, hrbx, hrbp, hrep, hgeo, hext, hφ, hext_pk⟩, hle.1, hle'.1, by omega, by omega, hM0⟩
    case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
    case meas => simp only [hrbx]; omega

end ConLecheX86.F2.Prove.F11.Iota.LvlEq
