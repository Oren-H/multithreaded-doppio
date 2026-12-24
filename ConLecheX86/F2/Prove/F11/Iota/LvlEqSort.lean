import ConLecheX86.F2.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.F2.Prove.Lvl.EquivC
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
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.LvlEqSort
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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
theorem r_sort [I : IndCtx RState] (hI : ILaw I) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n N : Nat)
    (heq : (F2.Prove.Lvl.Equiv.equivK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (x : KArgs V LE) (R : SepProp) (ra : Int64) (t : MachineData) (a b u v F : Nat) (σc : RState)
    (xc : KImg V) (φc : Nat) :
    (cuts2 V n (N + 1) x R ra t).Region ((lvlEqB V n (N + 1)).Outcome 0 x R ra t) (.sort a b u v F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hN, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk⟩, hab, hva, hvb, hF, hFx, hM⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hB]; exact hacc'.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBw
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have e : cStackSlack = 331776 := rfl; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := s.regs.rsp.toBitVec.isLt
    have e : cStackSlack = 331776 := rfl
    rw [hsp] at hge ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hge ⊢; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h32 := StackArea.below (n := 32) harea (by have e : cStackSlack = 331776 := rfl; lia)
    rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h32
    exact h32
  have hwf := hrep.1.wf
  have har := hrep.1.arena
  have hlen := har.len
  obtain ⟨-, -, -, hsA, ha32⟩ := live_facts2 hrep.1 hva
  obtain ⟨-, -, -, hsB, hb32⟩ := live_facts2 hrep.1 hvb
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hsA hsB
  have hfa1 : u64At xc.img.us (a + 2) = pack u 0 := ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hva
  have hfb1 : u64At xc.img.us (b + 2) = pack v 0 := ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hvb
  have hu : u < a := ConLecheX86.Prove.F11.Iota.LvlEq.sort_lt hwf hva
  have hv : v < b := ConLecheX86.Prove.F11.Iota.LvlEq.sort_lt hwf hvb
  obtain ⟨hua2, -⟩ := u64At_pack hfa1 (by lia) (by decide)
  obtain ⟨hub2, -⟩ := u64At_pack hfb1 (by lia) (by decide)
  have hdu := ConLecheX86.Prove.F11.Iota.sort_kid hwf hva
  have hdv := ConLecheX86.Prove.F11.Iota.sort_kid hwf hvb
  have hja : s.regs.rbx.toBitVec.toNat + 6 ≤ xc.img.us.length := by lia
  have hjb : s.regs.rbp.toBitVec.toNat + 6 ≤ xc.img.us.length := by lia
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hS, ← hB]
  xrun hk
  have hrdi : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = u := by
    rw [hbx]; exact unit_val hua2 (by lia)
  have hrsi : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = v := by
    rw [hbp]; exact unit_val hub2 (by lia)
  xcallK heq with ({ x with x := xc, σ := σc, φ := φc, a := ⟨u, v⟩ } : KArgs V ConLecheX86.Prove.Lvl.Equiv.HH)
    (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.F2.Prove.F7.KCells, StoreCells2,
      ConLecheX86.Prove.Lvl.Equiv.sigEqv, sepConj_emp, emp_sepConj]
    rw [← hS, ← hB]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hacc => exact hacc'
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hregs =>
    simp only [ConLecheX86.Prove.Lvl.Equiv.sigEqv, ConLecheX86.Prove.Lvl.LvlC.LArg, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    refine ⟨hrdi, hrsi, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hrdi, hrsi] <;> first | lia | assumption
  case hneed =>
    show _ ≤ _
    simp only [ConLecheX86.Prove.Lvl.Equiv.sigEqv]
    have e : cStackSlack = 331776 := rfl; lia
  case hret =>
    intro s1 r σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.Prove.Lvl.Equiv.sigEqv, emp_sepConj]
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hrax : s1.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode r := hres1
    have hMr : (lvlEq x.a.F x.a.a x.a.b : AM RState Bool) x.σ = .ok (r == some true, σ1) :=
      hM.trans (lvlEq_sort_eq hI hab hva hvb hm1)
    xrun hk
    ·
      rename_i hb1
      have hr : r = some true := ConLecheX86.Prove.F11.Iota.LvlEq.ocode_one hrax hb1
      subst hr
      xend
      exact le_ret V s.regs.rsp.toBitVec true σ1 x1 φ1 hsp rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (by rw [hMr]; rfl) rfl hrep1 hG1 hX1 hΦ1 hX1_pk (by xsep hm)
    ·
      rename_i hb1 _
      have hr : (r == some true) = false := ConLecheX86.Prove.F11.Iota.LvlEq.ocode_ne_one hrax hb1
      xend
      exact le_ret V s.regs.rsp.toBitVec false σ1 x1 φ1 hsp rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (by rw [hMr, hr]) rfl hrep1 hG1 hX1 hΦ1 hX1_pk (by xsep hm)

end ConLecheX86.F2.Prove.F11.Iota.LvlEq
