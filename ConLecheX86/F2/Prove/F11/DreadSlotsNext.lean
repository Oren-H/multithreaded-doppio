import ConLecheX86.F2.Prove.F11.DreadSlotsCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsNext
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.Prove.F11.Dread.SlotsModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_none {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 144 ≤ nd)
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (x : KImg T.V) (φ : Nat)
    (top : BitVec 64) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.none σ x φ top g) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hfix, hrun, hrep, hgeo, hka, hext, hφ, hext_pk, hroom, hrt⟩ := hpre
  have hS : a.S = s.regs.r14.toBitVec := by rw [h14, hfix.S]
  have hneed := hfix.need
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 136) (by lia)
  rw [← hsp] at hsr hsw
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := hS ▸ hfix.racc.2.1
  simp only [MemN, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core, IbRoom]
  rw [← hsp, hS, ht]
  xnormt
  xrun hk
  xend
  have hrl := a.rl.isLt
  have h136 : a.lo.toNat + 136 ≤ t.regs.rsp.toBitVec.toNat := by lia
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ x φ a.rt ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hrun, ⟨rfl, rfl, rfl⟩, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hfix.room⟩ ?_
  · simp only
    rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [slotsSig, slotsOut, IbRoom, Nat.sub_self, memRegion_zero, emp_sepConj]
    rw [ConLecheX86.Prove.F11.Dread.SlotsProof.region_cut (b := top) hrt hroom.le2 (by lia), ConLecheX86.Prove.F11.Dread.SlotsProof.frame136 h136, hS, ← hsp, ht]
    xnormt
    xsep hm

set_option maxHeartbeats 8000000 in
theorem r_next {k : Nat} (hk : XInfixAt code k) {nd nf ni : Nat} (hnd : 144 ≤ nd)
    (hnf : nf + 144 ≤ nd) (hni : ni + 144 ≤ nd)
    (hmf : (F2.Prove.F11.Leaf.mkFVarIK T nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1C T ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : It T) (dom body : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.next i dom body g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix, hj0, hjn, hnext, hdl, hbl, hg48, hg56⟩ := hpre
  have hS : a.S = s.regs.r14.toBitVec := by rw [h14, hfix.S]
  have hB : a.B = s.regs.r15.toBitVec := by rw [h15, hfix.B]
  have hneed := hfix.need
  have hn32 := hfix.n32
  have hnpn := hfix.npn
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 144) (by lia)
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by have := hfix.al; lia
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 144) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrw : RdOK (s.regs.rsp.toBitVec) 136 := by
    have := (hfix.area.guard (slack := 136) (by lia)).1
    rw [← hsp] at this; exact this.within (by simp)
  have hφt : i.φ ≤ fuelTop := Nat.le_trans hok.φle hfix.top
  obtain ⟨-, -, -, -, hdom32⟩ := sl_live hok.rep.1 hdl
  obtain ⟨-, -, -, -, hbody32⟩ := sl_live hok.rep.1 hbl
  simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
  rw [← hsp, hg48, hg56]
  xnormt
  xrun hk
  have hj1 : i.j - 1 < a.a.n := by lia
  xcallK hmf with (⟨a.S, a.B, a.fe, i.x, i.σ, i.φ, false, a.lo, a.lim,
      ⟨a.a.p.nP + (i.j - 1), dom⟩⟩ : KArgs T.V NH) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, ?_, hdl⟩
    · show (s.regs.rbx.toBitVec + BitVec.ofNat 64 a.a.p.nP).toNat = a.a.p.nP + (i.j - 1)
      rw [BitVec.toNat_add, hbx, BitVec.toNat_ofNat]; lia
    · show (BitVec.ofNat 64 dom).toNat = dom
      rw [BitVec.toNat_ofNat]; lia
  case hrep => exact hok.rep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hfix.slack
  case hneed => show a.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hok.acc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg (by rw [F7.callEntry_r14]; exact h14)
      (by rw [F7.callEntry_r15]; exact h15) hkept (ConLecheX86.Prove.F11.Dread.SlotsProof.sl_end hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
    have hl1 : LiveE σ1.store v1 := hres1.2
    obtain ⟨-, -, -, -, hv132⟩ := sl_live hrep1.1 hl1
    have hφ1' : φ1 ≤ i.φ := hφ1
    have hX1 : i.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hG1 : KGeom T.V i.x x1 := hgeo1
    xrun hk
    xcallK hin with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨body, v1, 0⟩⟩ : KArgs T.V HHN)
      (frame := F2)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨?_, ConLecheX86.Prove.F11.Dread.SlotsProof.sl_zext32 hr1 hv132, rfl, LiveE.ext hX1 hbl, hl1⟩
      show (BitVec.ofNat 64 body).toNat = body
      rw [BitVec.toNat_ofNat]; lia
    case hrep => exact hrep1
    case hn => show φ1 ≤ fuelTop; lia
    case htop => show φ1 ≤ fuelTop; lia
    case hlo => exact hfix.slack
    case hneed => show a.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hok.acc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg (by rw [F7.callEntry_r14]; exact h14)
        (by rw [F7.callEntry_r15]; exact h15) hkept (ConLecheX86.Prove.F11.Dread.SlotsProof.sl_end hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hr2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
      have hl2 : LiveE σ2.store v2 := hres2.2
      obtain ⟨-, -, -, -, hv232⟩ := sl_live hrep2.1 hl2
      have hφ2' : φ2 ≤ φ1 := hφ2
      have hX2 : σ1.store.Ext σ2.store := hext2
      have hX2_pk := hext2_pk
      have hG2 : KGeom T.V x1 x2 := hgeo2
      have hinv : @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.Inv RState T.I a.a.p a.fe a.a.p.nP a.a.n a.a.e a.σ i.j i.sls v2 σ2 := hnext v1 v2 σ1 σ2 hm1 hm2
      xrun hk
      xcut (.loop ⟨i.j, i.sls, i.Ps, σ2, x2, φ2, i.top, v2⟩ g)
      · refine ⟨⟨hsp, rfl, hkept, h14, h15, ?_, h12, ?_⟩, ConLecheX86.Prove.F11.Dread.SlotsProof.sl_zext32 hr2 hv232, ⟨hok.len, hok.plen, hrep2,
          IGeom.trans' T hok.geo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (hG1.trans hG2)), hok.acc.of_geom (hG1.trans hG2),
          hok.ext.trans (hX1.trans hX2), by show φ2 ≤ a.φ; have := hok.φle; lia, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) (hX1.trans hX2) hok.ext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hX1_pk hX2_pk)), hok.room, hok.top⟩, hfix, hjn, hinv, hl2⟩
        · show (s.regs.rbx.toBitVec + 1#64).toNat = i.j
          rw [BitVec.toNat_add, hbx, BitVec.toNat_ofNat]; lia
        · show s.regs.r13.toBitVec + 24#64 = a.rt + BitVec.ofNat 64 (24 * i.j)
          rw [h13, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
        rw [← hsp, hg48, hg56]
        xnormt
        xsep hm
      · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]
        have : a.a.n - (i.j - 1) = (a.a.n - i.j) + 1 := by lia
        rw [this]; lia

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof
