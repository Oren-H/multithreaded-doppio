import ConLecheX86.F2.Prove.F11.Iota.LvlEqCuts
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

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

theorem r_entry [I : IndCtx RState] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n N : Nat) (x : KArgs V LE) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts2 V n N x R ra t).Region ((lvlEqB V n N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hsi, hla, hlb, hF⟩, hN⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (F7.any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by have e : cStackSlack = 331776 := rfl; lia
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
    rw [ConLecheX86.Prove.F11.Iota.LvlEq.split24 h24]
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    xcut (Cut.top x.a.a x.a.b x.a.F x.σ x.x x.φ)
    case pre =>
      refine ⟨⟨?_, ?_, h12, h13, h14', h15', hdf, hkept, h14, h15, hlim, hsp ▸ hge, hφn, hφt, hacc, hsp ▸ harea,
        hN, zx32 hdi ha32, zx32 hsi hb32, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩, hla, hlb, hF,
        Nat.le_refl _, rfl⟩
      · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    case mem =>
      rw [hbx, hbp, h14] at hm
      simp only [LoopMem]
      rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
    case meas =>
      have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).isLt
      lia

omit [XHost] in
/-- An expression node's tag fits a byte. -/
theorem top_tag_lt (v : NodeE) : Store.tagOf (.e v) < 256 := by cases v <;> simp [Store.tagOf]

set_option maxHeartbeats 4000000 in
theorem r_top [I : IndCtx RState] (hI : ILaw I) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n N : Nat)
    (x : KArgs V LE) (R : SepProp) (ra : Int64) (t : MachineData) (a b F : Nat) (σc : RState) (xc : KImg V)
    (φc : Nat) :
    (cuts2 V n (N + 1) x R ra t).Region ((lvlEqB V n (N + 1)).Outcome 0 x R ra t) (.top a b F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hN, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk⟩, hla, hlb, hF, hFx, hM⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hB]; exact hacc'.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBw
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have e : cStackSlack = 331776 := rfl; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hwf := hrep.1.wf
  have har := hrep.1.arena
  have hlen := har.len
  have ha32 : a < 2 ^ 32 := hla.lt32 hwf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hwf
  obtain ⟨F1, rfl⟩ : ∃ F1, F = F1 + 1 := ⟨F - 1, by lia⟩
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  obtain ⟨htA, hflA, -, hsA, -⟩ := live_facts2 hrep.1 hva
  obtain ⟨htB, hflB, -, hsB, -⟩ := live_facts2 hrep.1 hvb
  have hja : s.regs.rbx.toBitVec.toNat < xc.img.us.length := by
    have := Node.units_pos (.e va); lia
  have hjb : s.regs.rbp.toBitVec.toNat < xc.img.us.length := by
    have := Node.units_pos (.e vb); lia
  have hA8 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = BitVec.ofNat 8 (Store.tagOf (.e va)) := by
    rw [hbx]; exact tag8u htA (top_tag_lt va)
  have hB8 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = BitVec.ofNat 8 (Store.tagOf (.e vb)) := by
    rw [hbp]; exact tag8u htB (top_tag_lt vb)
  have hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (Store.tagOf (.e va)) := by
    rw [hbx]; exact tagXu htA (top_tag_lt va)
  have hbase : Base V n (N + 1) x t s a b σc xc φc := ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge,
    hφn, hφt, hacc, harea, hN, hbx, hbp, hrep, hgeo, hext, hφ, hext_pk⟩
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hS, ← hB]
  by_cases hab : a = b
  · subst hab
    have hE : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.setWidth 32 s.regs.rbp.toBitVec := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hbx, hbp]
    have E2 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hφ,
        h24, hF⟩, ⟨hFx, hva, htA, hsA, hA8, hB8, hbp, hM, hvb⟩, ⟨htB, hsB⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _))
    clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hφ h24 hF hFx hva htA hsA hA8 hB8 hbp hM hvb htB
      hsB
    xrun hk
    all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hφ, h24, hF⟩, ⟨hFx,
                hva, htA, hsA, hA8, hB8, hbp, hM, hvb⟩, ⟨htB, hsB⟩⟩ := E2 ()
    xend
    exact le_ret V s.regs.rsp.toBitVec true σc xc φc hsp rfl (by first | rfl | exact hdf) ⟨rfl, rfl, h12, h13, h14, h15⟩
      hkept h24 (hM.trans (lvlEq_same F1 a σc)) rfl hrep hgeo hext hφ hext_pk
      (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)
  · have hE : ¬ BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.setWidth 32 s.regs.rbp.toBitVec := by
      intro h; apply hab; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, hbx, hbp] at this; lia
    by_cases htag : Store.tagOf (.e va) = Store.tagOf (.e vb)
    · have hT : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) =
          BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) := by
        rw [hA8, hB8, htag]
      have E1 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩,
          ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
          ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩,
          ⟨htB, hsB, hB8, hA32, ha32, hb32⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
      clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24
        hF hFx hM hab hva htA hsA hA8 hvb htB hsB hB8 hA32 ha32 hb32
      xstep 3
      all_goals first
        | exact absurd (by assumption) hE
        | skip
      xstep 3
      all_goals first
        | (rename_i hz; exact absurd (hz.symm.trans (beq_iff_eq.mpr hT)) (by decide))
        | skip
      all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩,
          ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
          ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩,
          ⟨htB, hsB, hB8, hA32, ha32, hb32⟩⟩ := E1 ()
      cases va <;> cases vb <;> simp [Store.tagOf] at htag
      case bvar.bvar =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 1 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        have E3 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E3 ()
        xend
        exact le_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
          ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM.trans (lvlEq_no hI hab hva hvb rfl)) rfl hrep hgeo hext hφ hext_pk
          (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)
      case fvar.fvar =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 2 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        have E4 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E4 ()
        xend
        exact le_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
          ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM.trans (lvlEq_no hI hab hva hvb rfl)) rfl hrep hgeo hext hφ hext_pk
          (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)
      case natLit.natLit =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 9 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        have E5 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E5 ()
        xend
        exact le_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
          ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM.trans (lvlEq_no hI hab hva hvb rfl)) rfl hrep hgeo hext hφ hext_pk
          (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)
      case strLit.strLit =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 10 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        have E6 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E6 ()
        xend
        exact le_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
          ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM.trans (lvlEq_no hI hab hva hvb rfl)) rfl hrep hgeo hext hφ hext_pk
          (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)
      case app.app f y g y' =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 5 := hA32
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        obtain ⟨hfa1, hfa2⟩ : xc.img.us.getD (a + 1) 0 = BitVec.ofNat 32 f ∧
            xc.img.us.getD (a + 2) 0 = BitVec.ofNat 32 y := hflA
        obtain ⟨hfb1, hfb2⟩ : xc.img.us.getD (b + 1) 0 = BitVec.ofNat 32 g ∧
            xc.img.us.getD (b + 2) 0 = BitVec.ofNat 32 y' := hflB
        obtain ⟨⟨hlf, hf3⟩, hly, hy3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hva
        obtain ⟨⟨hlg, -⟩, hly', -⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hvb
        have hwA : a + 3 ≤ xc.img.us.length := by
          rw [units_small rfl] at hsA; exact hsA
        have hwB : b + 3 ≤ xc.img.us.length := by
          rw [units_small rfl] at hsB; exact hsB
        have E7 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8, hfa1, hfa2, hfb1, hfb2, hlf,
            hf3⟩, ⟨hly, hy3, hlg, hly'⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8 hfa1 hfa2 hfb1 hfb2 hlf hf3 hly hy3 hlg hly'
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8, hfa1, hfa2, hfb1, hfb2, hlf, hf3⟩,
                    ⟨hly, hy3, hlg, hly'⟩⟩ := E7 ()
        xcut (Cut.bin a b f y g y' F1 σc xc φc)
        case pre =>
          exact ⟨hbase, hfa1, hfa2, hfb1, hfb2, hwA, hwB, hlf, hly, hlg, hly', hf3, hy3, hF, hFx,
            hM.trans (lvlEq_app_eq hI hab hva hvb)⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      case lam.lam f y g y' =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 6 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        obtain ⟨hfa1, hfa2⟩ : xc.img.us.getD (a + 1) 0 = BitVec.ofNat 32 f ∧
            xc.img.us.getD (a + 2) 0 = BitVec.ofNat 32 y := hflA
        obtain ⟨hfb1, hfb2⟩ : xc.img.us.getD (b + 1) 0 = BitVec.ofNat 32 g ∧
            xc.img.us.getD (b + 2) 0 = BitVec.ofNat 32 y' := hflB
        obtain ⟨⟨hlf, hf3⟩, hly, hy3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hva
        obtain ⟨⟨hlg, -⟩, hly', -⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hvb
        have hwA : a + 3 ≤ xc.img.us.length := by
          rw [units_small rfl] at hsA; exact hsA
        have hwB : b + 3 ≤ xc.img.us.length := by
          rw [units_small rfl] at hsB; exact hsB
        have E8 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8, hfa1, hfa2, hfb1, hfb2, hlf,
            hf3⟩, ⟨hly, hy3, hlg, hly'⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8 hfa1 hfa2 hfb1 hfb2 hlf hf3 hly hy3 hlg hly'
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8, hfa1, hfa2, hfb1, hfb2, hlf, hf3⟩,
                    ⟨hly, hy3, hlg, hly'⟩⟩ := E8 ()
        xcut (Cut.bin a b f y g y' F1 σc xc φc)
        case pre =>
          exact ⟨hbase, hfa1, hfa2, hfb1, hfb2, hwA, hwB, hlf, hly, hlg, hly', hf3, hy3, hF, hFx,
            hM.trans (lvlEq_lam_eq hI hab hva hvb)⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      case forallE.forallE f y g y' =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 7 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        obtain ⟨hfa1, hfa2⟩ : xc.img.us.getD (a + 1) 0 = BitVec.ofNat 32 f ∧
            xc.img.us.getD (a + 2) 0 = BitVec.ofNat 32 y := hflA
        obtain ⟨hfb1, hfb2⟩ : xc.img.us.getD (b + 1) 0 = BitVec.ofNat 32 g ∧
            xc.img.us.getD (b + 2) 0 = BitVec.ofNat 32 y' := hflB
        obtain ⟨⟨hlf, hf3⟩, hly, hy3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hva
        obtain ⟨⟨hlg, -⟩, hly', -⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hvb
        have hwA : a + 3 ≤ xc.img.us.length := by
          rw [units_small rfl] at hsA; exact hsA
        have hwB : b + 3 ≤ xc.img.us.length := by
          rw [units_small rfl] at hsB; exact hsB
        have E9 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8, hfa1, hfa2, hfb1, hfb2, hlf,
            hf3⟩, ⟨hly, hy3, hlg, hly'⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8 hfa1 hfa2 hfb1 hfb2 hlf hf3 hly hy3 hlg hly'
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8, hfa1, hfa2, hfb1, hfb2, hlf, hf3⟩,
                    ⟨hly, hy3, hlg, hly'⟩⟩ := E9 ()
        xcut (Cut.bin a b f y g y' F1 σc xc φc)
        case pre =>
          exact ⟨hbase, hfa1, hfa2, hfb1, hfb2, hwA, hwB, hlf, hly, hlg, hly', hf3, hy3, hF, hFx,
            hM.trans (lvlEq_pi_eq hI hab hva hvb)⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      case letE.letE t1 v y t' v' y' =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 8 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        have E10 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E10 ()
        xcut (Cut.let_ a b t1 v y t' v' y' F1 σc xc φc)
        case pre => exact ⟨hbase, hab, hva, hvb, hF, hFx, hM⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      case proj.proj sn i e sn' i' e' =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 11 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have E11 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E11 ()
        xcut (Cut.proj a b sn i e sn' i' e' F1 σc xc φc)
        case pre => exact ⟨hbase, hab, hva, hvb, hF, hFx, hM⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      case sort.sort u v =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 3 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n4 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 4
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        have E12 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E12 ()
        xcut (Cut.sort a b u v F1 σc xc φc)
        case pre => exact ⟨hbase, hab, hva, hvb, hF, hFx, hM⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      case const.const nm us nm' vs =>
        replace hA32 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
            BitVec.ofNat 32 4 := hA32
        have n5 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 5
        have n7 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 7
        have n6 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 6
        have n3 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 3
        have n8 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 8
        have n11 := ConLecheX86.Prove.F11.Iota.LvlEq.tagNe hA32 11
        have E13 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx,
            hbp, hφ, h24⟩, ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hab hva htA hsA hA8 hvb
          htB hsB hB8
        xrun hk
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                    ⟨hF, hFx, hM, hab, hva, htA, hsA, hA8, hvb⟩, ⟨htB, hsB, hB8⟩⟩ := E13 ()
        xcut (Cut.const a b nm us nm' vs F1 σc xc φc)
        case pre => exact ⟨hbase, hab, hva, hvb, hF, hFx, hM⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
    · have hT : ¬ BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) =
          BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) := by
        rw [hA8, hB8]; intro h; apply htag
        have := congrArg BitVec.toNat h
        have h1 : Store.tagOf (.e va) < 256 := by cases va <;> simp [Store.tagOf]
        have h2 : Store.tagOf (.e vb) < 256 := by cases vb <;> simp [Store.tagOf]
        simp only [BitVec.toNat_ofNat] at this; lia
      have E14 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp,
          hφ, h24⟩, ⟨hF, hFx, hM, hva, hvb, htA, hsA, htB, hsB⟩, ⟨hA8, hB8, hab, htag⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _))
      clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hN hbx hbp hφ h24 hF hFx hM hva hvb htA hsA htB hsB hA8
        hB8 hab htag
      xrun hk
      all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hN, hbx, hbp, hφ, h24⟩,
                  ⟨hF, hFx, hM, hva, hvb, htA, hsA, htB, hsB⟩, ⟨hA8, hB8, hab, htag⟩⟩ := E14 ()
      xend
      exact le_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM.trans (lvlEq_no hI hab hva hvb (lvlArm_of_tag_ne htag))) rfl
        hrep hgeo hext hφ hext_pk (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)

end ConLecheX86.F2.Prove.F11.Iota.LvlEq
