import ConLecheX86.F2.Prove.F11.G4T.K53D
import ConLecheX86.F2.Prove.F11.G4T.K53ECuts
import ConLecheX86.F2.Prove.F11.G4T.K53EMacros
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.F2.Prove.F11.G4T.K53DEq
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

local syntax "k53ed_lend " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
local macro_rules
  | `(tactic| k53ed_lend $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callIE_lend _ (F := ?$f:ident) $hout ?htgt $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
      ?hdf ?hret ?hend)

section DE

variable (T : TierI) [XHost]

set_option hygiene false in
local notation "dQ" => (fun s' : MachineData => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 +
  List.length ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1)) s' ((cutsE T nd x R ra t).Tgt ((k53EC T nd).Outcome 0 x R ra t) (2 ^ 63)))

set_option hygiene false in
local notation "dE" => (fun (a : Int64) (s' : MachineData) => Runs a s'
  ((cutsE T nd x R ra t).Tgt ((k53EC T nd).Outcome 0 x R ra t) (2 ^ 63)))

set_option maxHeartbeats 8000000 in
theorem reg_d_eqE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd ndc : Nat} (hnc : 160 + ndc ≤ nd)
    (hmc : (mkConstK T ndc).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (lh I' us' : Handle) (la ma : List Handle) (tA : BitVec 64)
    (w : FrW) (d88 : BitVec 64) (σ3 σ4 : RState) (x4 : KImg T.V) (φ4 : Nat) (v1 v2 : List Handle)
    (rt1 rt2 : BitVec 64) (s : MachineData)
    (hc : CRegs T x t s) (hfix : Fix T nd x t) (hok : DOK T x σ2 x2 φ2 lh I' us' la ma tA w)
    (hd88 : d88.toNat = min x.a.Mc.nPc la.length)
    (h3 : (la.drop x.a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ2 = .ok (v1, σ3))
    (h4 : (ma.drop x.a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ3 = .ok (v2, σ4))
    (hlv1 : AllLiveH σ3.store v1) (hlv2 : AllLiveH σ4.store v2)
    (hlen1 : v1.length = (la.drop (min x.a.Mc.nPc la.length)).length)
    (hlen2 : v2.length = (ma.drop (min x.a.Mc.nPc la.length)).length)
    (himg4 : ImgOK T x σ4 x4 φ4) (hext24 : σ2.store.Ext σ4.store) (hext34 : σ3.store.Ext σ4.store)
    (hrt1 : rt1.toNat = (nx (nx tA la.length) la.length).toNat + round8 (4 * (la.drop (min x.a.Mc.nPc la.length)).length))
    (hrt2 : rt2.toNat = rt1.toNat + round8 (4 * (ma.drop (min x.a.Mc.nPc la.length)).length))
    (hroom2 : IbRoomOK x.rb rt2 x.rl)
    (heq : v1.map (BitVec.ofNat 32) = v2.map (BitVec.ofNat 32))
    (hrax : s.regs.rax.toBitVec = 1#64) (henv : x4.env = x.x.env) :
    wpS (List.drop 20 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1) dQ dE s
      (MemC T x t ra R s.regs.rsp.toBitVec x4 φ4 rt2
        (memRegion x.rt (tA.toNat - x.rt.toNat) ∗ Lst tA (G0.cells32 la) ∗ Lst (nx tA la.length) (G0.cells32 ma) ∗
          Lst (nx (nx tA la.length) la.length) (v1.map (BitVec.ofNat 32)) ∗ Lst rt1 (v2.map (BitVec.ofNat 32)))
        { w with f88 := d88 }).Satisfies := by
  conv in List.drop 20 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1 => dsimp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1, List.drop]
  generalize hw' : { w with f88 := d88 } = w'
  have hw56 : w'.f56 = w.f56 := by rw [← hw']
  have hw80 : w'.f80 = w.f80 := by rw [← hw']
  have hw88 : w'.f88 = d88 := by rw [← hw']
  obtain ⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩ := hc
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have hneed := hfix.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hal16 := hfix.al
  have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 152) (by lia)
  have ht : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [ht] at hsr hsw
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 160) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hwf4 : σ4.store.WF2 := himg4.rep.1.wf2
  have hv12 : v1 = v2 := dq_cells32_inj (fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf4 ((hlv1 a ha).ext hext34))
    (fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf4 (hlv2 a ha)) heq
  subst hv12
  have hv4 : σ4.store.viewE? lh = some (.const I' us') := hext24.viewE? hok.hhead
  obtain ⟨-, hfl, -, hl2, hl32⟩ := ConLecheX86.Prove.Store.live_facts2 himg4.rep.1 hv4
  have hw1 : u64At x4.img.us (lh + 2) = pack I' us' := hfl
  obtain ⟨hIl, hul, hdN, hdL⟩ := dq_const_kids hwf4 hv4
  have hu4 := const_units4 I' us'
  have hidx : w.f56.toNat + 3 < x4.img.us.length := by rw [hok.hlh]; lia
  have hBw : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := by rw [h15']; exact himg4.acc.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := hBw
  clear hBw
  have hz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false := by rw [hrax]; decide
  simp only [MemC, Fr, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, hw56]
  rw [show X86WP.Heap.pointsToWords32 x.B x4.img.us = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x4.img.us by
    rw [h15']]
  xrun hk
  have hhl32 : lh < 2 ^ 32 := hl32
  xcallK hmc with (⟨x.S, x.B, x.fe, x4, σ4, φ4, false, x.lo, x.lim, ⟨I', us'⟩⟩ : KArgs T.V NuArgs) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, emp_sepConj]
    rw [h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨?_, ?_, hdN, hdL⟩
    · show (BitVec.setWidth 64 (x4.img.us.getD (w.f56.toNat + 2) 0#32)).toNat = I'
      rw [hok.hlh]; exact unit_lo hw1 (Nat.lt_trans hIl hhl32) (Nat.lt_trans hul hhl32)
    · show (BitVec.setWidth 64 (x4.img.us.getD (w.f56.toNat + 3) 0#32)).toNat = us'
      rw [hok.hlh]; exact unit_hi hw1 (Nat.lt_trans hIl hhl32) (Nat.lt_trans hul hhl32)
  case hrep => exact himg4.rep
  case hn => exact Nat.le_trans himg4.φle hfix.top
  case htop => exact Nat.le_trans himg4.φle hfix.top
  case hlo => exact hfix.slack
  case hneed => show x.lo.toNat + ndc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact himg4.acc
  case hxacc => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · first
      | exact any_absorb hm'
      | (simp only [← sepConj_assoc] at hm'
         exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm')
  case hret =>
    intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
    obtain ⟨hrax5, hlv5⟩ := hres5
    have hgeo5' : KGeom T.V x4 x5 := hgeo5
    have hext5' : σ4.store.Ext σ5.store := hext5
    have hext5'_pk := hext5_pk
    have hφ5' : φ5 ≤ φ4 := hφ5
    have hm5' : @internConstEF2 RState T.I I' us' σ4 = .ok (v5, σ5) := hm5
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    have hrlx := x.rl.isLt
    have hfit := hok.hfit
    have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * la.length)
    have htM : (nx tA la.length).toNat = tA.toNat + round8 (4 * la.length) := nx_toNat (by lia)
    have htp0 : (nx (nx tA la.length) la.length).toNat = tA.toNat + 2 * round8 (4 * la.length) := by
      rw [nx_toNat (by lia), htM]; lia
    rw [← hlen1] at hrt1
    rw [← hlen2] at hrt2
    have hrt2l := rt2.isLt
    have hrtA := hok.hrtA
    have hmaL : (G0.cells32 ma).length = la.length := by simp only [G0.cells32, List.length_map, hok.hlen]
    xcut (.app lh us' la tA rt2 0 v5 σ5 x5 φ5 w')
    · refine ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix, ⟨?_, ⟨hrep5, ConLecheX86.F2.Prove.F11.IGeom.trans T himg4.geo
        (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo5'), himg4.acc.of_geom hgeo5', himg4.ext.trans hext5',
        Nat.le_trans hφ5' himg4.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (himg4.ext) hext5' himg4.ext_pk hext5'_pk)⟩, ⟨I', hext5'.viewE? hv4⟩, by rw [hw56]; exact hok.hlh, hok.hc32,
        fun h hh => ((hok.hliveA h hh).ext hext24).ext hext5', hlv5, Nat.zero_le _, ?_, by rw [hw80]; exact hok.htA,
        ⟨hroom2, by lia⟩, by lia, hok.hrtA, hok.htAal⟩, ?_, hrax5, hgeo5'.2.2.1.trans henv⟩
      · rw [hok.hmodel, kD_eq T h3 h4 hm5', List.drop_zero]
      · rw [hw88, hd88, List.length_take]
      · first | rfl | simp
    · have hb : nx (nx tA la.length) la.length = nx (nx tA la.length) (G0.cells32 ma).length := by rw [hmaL]
      have hc : rt1 = nx (nx (nx tA la.length) la.length) (List.map (BitVec.ofNat 32) v1).length := by
        apply BitVec.eq_of_toNat_eq
        rw [List.length_map, nx_toNat (by rw [← hrt1]; exact rt1.isLt)]; exact hrt1
      have he : rt2 = nx rt1 (List.map (BitVec.ofNat 32) v1).length := by
        apply BitVec.eq_of_toNat_eq
        rw [List.length_map, nx_toNat (by rw [← hrt2]; exact rt2.isLt)]; exact hrt2
      have h3l := dq_three (nx tA la.length) (nx (nx tA la.length) la.length) rt1 rt2 (G0.cells32 ma)
        (List.map (BitVec.ofNat 32) v1) (List.map (BitVec.ofNat 32) v1) hb hc he
        (by rw [hmaL, List.length_map, htM]; lia)
      refine SepProp.Satisfies.mono ?_ hm
      simp only [MemC, JApp, Fr, hw56]
      refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right h3l)))))))
      xent
    · have := hok.hc32
      simp only [List.length_take, Nat.sub_zero]; lia

set_option maxHeartbeats 8000000 in
theorem reg_d_neE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat}
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (lh I' us' : Handle) (la ma : List Handle) (tA : BitVec 64)
    (w : FrW) (d88 : BitVec 64) (σ3 σ4 : RState) (x4 : KImg T.V) (φ4 : Nat) (v1 v2 : List Handle)
    (rt1 rt2 : BitVec 64) (s : MachineData)
    (hc : CRegs T x t s) (hfix : Fix T nd x t) (hok : DOK T x σ2 x2 φ2 lh I' us' la ma tA w)
    (h3 : (la.drop x.a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ2 = .ok (v1, σ3))
    (h4 : (ma.drop x.a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ3 = .ok (v2, σ4))
    (hlen1 : v1.length = (la.drop (min x.a.Mc.nPc la.length)).length)
    (hlen2 : v2.length = (ma.drop (min x.a.Mc.nPc la.length)).length)
    (himg4 : ImgOK T x σ4 x4 φ4)
    (hrt1 : rt1.toNat = (nx (nx tA la.length) la.length).toNat + round8 (4 * (la.drop (min x.a.Mc.nPc la.length)).length))
    (hrt2 : rt2.toNat = rt1.toNat + round8 (4 * (ma.drop (min x.a.Mc.nPc la.length)).length))
    (hroom2 : IbRoomOK x.rb rt2 x.rl)
    (hne : ¬ v1.map (BitVec.ofNat 32) = v2.map (BitVec.ofNat 32))
    (hrax : s.regs.rax.toBitVec = 0#64) (henv : x4.env = x.x.env) :
    wpS (List.drop 20 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1) dQ dE s
      (MemC T x t ra R s.regs.rsp.toBitVec x4 φ4 rt2
        (memRegion x.rt (tA.toNat - x.rt.toNat) ∗ Lst tA (G0.cells32 la) ∗ Lst (nx tA la.length) (G0.cells32 ma) ∗
          Lst (nx (nx tA la.length) la.length) (v1.map (BitVec.ofNat 32)) ∗ Lst rt1 (v2.map (BitVec.ofNat 32)))
        { w with f88 := d88 }).Satisfies := by
  conv in List.drop 20 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1 => dsimp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1, List.drop]
  generalize hw' : { w with f88 := d88 } = w'
  obtain ⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩ := hc
  have hv12 : v1 ≠ v2 := fun h => hne (by rw [h])
  have hz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = true := by rw [hrax]; decide
  xrun hk
  have hrlx := x.rl.isLt
  have hfit := hok.hfit
  have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * la.length)
  have htM : (nx tA la.length).toNat = tA.toNat + round8 (4 * la.length) := nx_toNat (by lia)
  have htp0 : (nx (nx tA la.length) la.length).toNat = tA.toNat + 2 * round8 (4 * la.length) := by
    rw [nx_toNat (by lia), htM]; lia
  rw [← hlen1] at hrt1
  rw [← hlen2] at hrt2
  have hrt2l := rt2.isLt
  have hrtA := hok.hrtA
  have hlaL : (G0.cells32 la).length = la.length := by simp only [G0.cells32, List.length_map]
  have hmaL : (G0.cells32 ma).length = la.length := by simp only [G0.cells32, List.length_map, hok.hlen]
  xcut (.fls σ4 x4 φ4 rt2 w')
  · refine ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix, ⟨?_, himg4, ⟨hroom2, by lia⟩⟩, henv⟩
    rw [hok.hmodel, kD_ne T h3 h4 hv12]
  · have hb : nx (nx tA la.length) la.length = nx (nx tA la.length) (G0.cells32 ma).length := by rw [hmaL]
    have hc' : rt1 = nx (nx (nx tA la.length) la.length) (List.map (BitVec.ofNat 32) v1).length := by
      apply BitVec.eq_of_toNat_eq
      rw [List.length_map, nx_toNat (by rw [← hrt1]; exact rt1.isLt)]; exact hrt1
    have he : rt2 = nx rt1 (List.map (BitVec.ofNat 32) v2).length := by
      apply BitVec.eq_of_toNat_eq
      rw [List.length_map, nx_toNat (by rw [← hrt2]; exact rt2.isLt)]; exact hrt2
    have h3l := dq_three (nx tA la.length) (nx (nx tA la.length) la.length) rt1 rt2 (G0.cells32 ma)
      (List.map (BitVec.ofNat 32) v1) (List.map (BitVec.ofNat 32) v2) hb hc' he
      (by rw [hmaL, List.length_map, List.length_map, htM]; lia)
    have h2l := lst_join x.rt tA (G0.cells32 la) hrtA (by rw [hlaL]; lia)
    rw [hlaL] at h2l
    have hrj := region_join x.rt (nx tA la.length) rt2 (by lia) (by lia)
    refine SepProp.Satisfies.mono ?_ hm
    simp only [EMem, MemC]
    refine sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left ?_))))
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right h3l)) ?_
    rw [← sepConj_assoc]
    exact SepProp.entails_trans (sepConj_mono_left h2l) hrj
  all_goals first | lia | decide

set_option maxHeartbeats 8000000 in
theorem reg_dE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd nde ndc : Nat} (hne : 160 + nde ≤ nd)
    (hnc : 160 + ndc ≤ nd)
    (her : (ConLecheX86.F2.Prove.F11.G4T.K53Erase.eraseEC T nde).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase"))
    (hle : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hmc : (mkConstK T ndc).Meets 0 (Kraken.Labels.label! "st_mk_const")) :
    RegDE T nd := by
  intro x R ra t σ2 x2 φ2 lh I' us' la ma tA w
  have hleq := ConLecheX86.Prove.F9.LpsEqRW.lpsEqRW_meets hle
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix, hok, hrax, henv⟩ := hpre
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have hneed := hfix.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hal16 := hfix.al
  have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 152) (by lia)
  have ht : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [ht] at hsr hsw
  have hwf2 : σ2.store.WF2 := hok.himg.rep.1.wf2
  have hdl : min x.a.Mc.nPc la.length ≤ la.length := Nat.min_le_right _ _
  have hdl' : min x.a.Mc.nPc la.length ≤ ma.length := by rw [← hok.hlen]; exact hdl
  have hn32 := hok.hc32
  have hfit := hok.hfit
  have hrlx := x.rl.isLt
  have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * la.length)
  have htM : (nx tA la.length).toNat = tA.toNat + round8 (4 * la.length) := nx_toNat (by lia)
  have htp0 : (nx (nx tA la.length) la.length).toNat = tA.toNat + 2 * round8 (4 * la.length) := by
    rw [nx_toNat (by lia), htM]; lia
  simp only [DMem, MemC, Fr]
  rw [d_lst_split tA la hdl, d_lst_split (nx tA la.length) ma hdl']
  xrun hk
  have hcl := hok.hc
  have hta := hok.htA
  have hd32 : min x.a.Mc.nPc la.length < 2 ^ 32 := by lia
  have hrdi1 : w.f80 + s.regs.rax.toBitVec * 4#64 = tA + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length) := by
    rw [hta]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hrax, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have hrsi1 : (w.f64 - s.regs.rax.toBitVec).toNat = la.length - min x.a.Mc.nPc la.length := by
    rw [BitVec.toNat_sub, hcl, hrax]; lia
  have hrtA := hok.hrtA
  have hrtl := hfix.room.le2
  have hlA : ∀ a ∈ la.drop (min x.a.Mc.nPc la.length), a < 2 ^ 32 :=
    d_allLive_lt hwf2 (d_allLive_drop hok.hliveA _)
  have hrdA : RdOK (tA + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length))
      (4 * (G0.cells32 (la.drop (min x.a.Mc.nPc la.length))).length) := by
    have e0 : (tA + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length)).toNat =
        tA.toNat + 4 * min x.a.Mc.nPc la.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have e1 : (tA + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length) - x.rt).toNat =
        tA.toNat + 4 * min x.a.Mc.nPc la.length - x.rt.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e0]; lia), e0]
    refine RdOK.within_wr hfix.racc.2.2.2 ?_
    rw [e1, d_cells32_length, List.length_drop]
    lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 160) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  k53ed_lend (d_out_noRO nde) her with
    (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.lo, x.lim, x.rb, nx (nx tA la.length) la.length, x.rl,
      ⟨tA + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length), la.drop (min x.a.Mc.nPc la.length)⟩⟩ :
        IArgs T K53Erase.Args)
    (IbList (tA + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length)) (G0.cells32 (la.drop (min x.a.Mc.nPc la.length))))
    (pointsToWords32RO (tA + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length))
      (G0.cells32 (la.drop (min x.a.Mc.nPc la.length)))) SepProp.emp (frame := F1)
  case htgt => xtgt
  case hxargs => trivial
  case hl => exact lends_words32 _ _
  case hx =>
    rw [sepConj_emp]
    show _ ⊢ HsRO _ _
    unfold HsRO
    exact Entails.sepExists_right _ (Entails.pure_right ⟨d_toNat_cells32 hlA, hrdA⟩ (Entails.refl _))
  case hdup => rw [sepConj_emp]; exact Entails.refl _
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨?_, ?_, ?_, d_allLive_drop hok.hliveA _⟩
    · show w.f80 + s.regs.rax.toBitVec * 4#64 = _
      exact hrdi1
    · show (w.f64 - s.regs.rax.toBitVec).toNat = _
      rw [hrsi1, List.length_drop]
    · rw [List.length_drop]; lia
  case hrep => exact hok.himg.rep
  case htop => exact Nat.le_trans hok.himg.φle hfix.top
  case hlo => exact hfix.slack
  case hneed => show x.lo.toNat + nde + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hok.htop.1
  case hacc => exact hok.himg.acc
  case hracc => exact hfix.racc.mono hok.htop.2 hok.htop.1.le2
  case hxacc => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact d_end_any hm' (by xent)
  case hret =>
    intro s1 v1 σ3 x3 φ3 rt1 hM1 hres1 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt1 hroom1 hx3
    have henv3 : x3.env = x.x.env := (show x3.env = x2.env from hx3).trans henv
    simp only [IAt, K53Erase.sig, K53Erase.out]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_pureL fun ⟨hrax1, hlen1, hrt1'⟩ => ?_
    have hr1 : s1.regs.rax.toBitVec = nx (nx tA la.length) la.length := hrax1
    have hlen1' : v1.length = la.length - min x.a.Mc.nPc la.length := by rw [hlen1, List.length_drop]
    have hrt1n : rt1.toNat = tA.toNat + 2 * round8 (4 * la.length) +
        round8 (4 * (la.length - min x.a.Mc.nPc la.length)) := by
      rw [hrt1', htp0, List.length_drop]
    xrun hk
    have htMw := hok.htM
    have hmlen := hok.hlen
    have hrdi2 : w.f112 + s.regs.rax.toBitVec * 4#64 =
        nx tA la.length + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length) := by
      rw [htMw]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hrax, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia
    have hwf3 : σ3.store.WF2 := hrep3.1.wf2
    have hlM : ∀ a ∈ ma.drop (min x.a.Mc.nPc la.length), a < 2 ^ 32 :=
      d_allLive_lt hwf3 (d_allLive_drop (d_allLive_ext hok.hliveM hext3) _)
    have hrdM : RdOK (nx tA la.length + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length))
        (4 * (G0.cells32 (ma.drop (min x.a.Mc.nPc la.length))).length) := by
      have e0 : (nx tA la.length + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length)).toNat =
          tA.toNat + round8 (4 * la.length) + 4 * min x.a.Mc.nPc la.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, htM]; lia
      have e1 : (nx tA la.length + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length) - x.rt).toNat =
          tA.toNat + round8 (4 * la.length) + 4 * min x.a.Mc.nPc la.length - x.rt.toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e0]; lia), e0]
      refine RdOK.within_wr hfix.racc.2.2.2 ?_
      rw [e1, d_cells32_length, List.length_drop, ← hmlen]
      lia
    have hrtp0 : x.rt.toNat ≤ (nx (nx tA la.length) la.length).toNat := by rw [htp0]; lia
    k53ed_lend (d_out_noRO nde) her with
      (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.lo, x.lim, x.rb, rt1, x.rl,
        ⟨nx tA la.length + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length), ma.drop (min x.a.Mc.nPc la.length)⟩⟩ :
          IArgs T K53Erase.Args)
      (IbList (nx tA la.length + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length))
        (G0.cells32 (ma.drop (min x.a.Mc.nPc la.length))))
      (pointsToWords32RO (nx tA la.length + BitVec.ofNat 64 (4 * min x.a.Mc.nPc la.length))
        (G0.cells32 (ma.drop (min x.a.Mc.nPc la.length)))) SepProp.emp (frame := F2)
    case htgt => xtgt
    case hxargs => trivial
    case hl => exact lends_words32 _ _
    case hx =>
      rw [sepConj_emp]
      show _ ⊢ HsRO _ _
      unfold HsRO
      exact Entails.sepExists_right _ (Entails.pure_right ⟨d_toNat_cells32 hlM, hrdM⟩ (Entails.refl _))
    case hdup => rw [sepConj_emp]; exact Entails.refl _
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨?_, ?_, ?_, d_allLive_drop (d_allLive_ext hok.hliveM hext3) _⟩
      · show w.f112 + s.regs.rax.toBitVec * 4#64 = _
        exact hrdi2
      · show (w.f64 - s.regs.rax.toBitVec).toNat = _
        rw [hrsi1, List.length_drop, ← hmlen]
      · rw [List.length_drop]; lia
    case hrep => exact hrep3
    case htop => exact Nat.le_trans hφ3 (Nat.le_trans hok.himg.φle hfix.top)
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + nde + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom1
    case hacc => exact hka3
    case hracc => exact hfix.racc.mono (Nat.le_trans hrtp0 hrt1) hroom1.le2
    case hxacc => trivial
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact d_end_any hm' (by xent)
    case hret =>
      intro s2 v2 σ4 x4 φ4 rt2 hM2 hres2 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt2 hroom2 hx4
      have henv4 : x4.env = x.x.env := (show x4.env = x3.env from hx4).trans henv3
      simp only [IAt, K53Erase.sig, K53Erase.out]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_pureL fun ⟨hrax2, hlen2, hrt2'⟩ => ?_
      have hr2 : s2.regs.rax.toBitVec = rt1 := hrax2
      have hlen2' : v2.length = la.length - min x.a.Mc.nPc la.length := by rw [hlen2, List.length_drop, ← hmlen]
      have hrt2n : rt2.toNat = rt1.toNat + round8 (4 * (la.length - min x.a.Mc.nPc la.length)) := by
        rw [hrt2', List.length_drop, ← hmlen]
      xrun hk
      have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
      obtain ⟨hsr2, hsw2⟩ := hfix.area.guard (slack := 160) (by lia)
      rw [memRegion_split_below h8]
      xcallHe hleq with (⟨nx (nx tA la.length) la.length, v1.map (BitVec.ofNat 32), 0,
        la.length - min x.a.Mc.nPc la.length, rt1, v2.map (BitVec.ofNat 32), 0,
        la.length - min x.a.Mc.nPc la.length⟩ : ConLecheX86.Prove.F9.LpsEqRW.Args) (frame := F3)
      case hd => decide
      case hmem =>
        simp only [ConLecheX86.Prove.F9.LpsEqRW.lpsEqRWC, memRegion_zero, emp_sepConj]
        xnormt
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hargs =>
        simp only [ConLecheX86.Prove.F9.LpsEqRW.lpsEqRWC]
        xnormt
        have hnd : la.length - min x.a.Mc.nPc la.length < 1152921504606846976 :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hn32 (by decide))
        have hsub : w.f64 - s.regs.rax.toBitVec = BitVec.ofNat 64 (la.length - min x.a.Mc.nPc la.length) := by
          apply BitVec.eq_of_toNat_eq
          rw [hrsi1, BitVec.toNat_ofNat]
          exact (Nat.mod_eq_of_lt (Nat.lt_trans hnd (by decide))).symm
        refine ⟨hr1, hsub, hr2, hsub, ?_, ?_, hnd, hnd⟩
        · rw [List.length_map, hlen1', Nat.zero_add]; exact Nat.le_refl _
        · rw [List.length_map, hlen2', Nat.zero_add]; exact Nat.le_refl _
      case hacc =>
        have hq8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * (la.length - min x.a.Mc.nPc la.length))
        have hrl1 : rt1.toNat ≤ x.rl.toNat := hroom1.le2
        have hrl2 : rt2.toNat ≤ x.rl.toNat := hroom2.le2
        have hpr1 : (nx (nx tA la.length) la.length).toNat + round8 (4 * (la.length - min x.a.Mc.nPc la.length)) =
            rt1.toNat := by rw [hrt1n, htp0]
        have hpr2 : rt1.toNat + round8 (4 * (la.length - min x.a.Mc.nPc la.length)) = rt2.toNat := hrt2n.symm
        have hq1 : (nx (nx tA la.length) la.length).toNat + 4 * (la.length - min x.a.Mc.nPc la.length) ≤
            x.rl.toNat :=
          Nat.le_trans (Nat.add_le_add_left hq8 _) (hpr1 ▸ hrl1)
        have hq2 : x.rt.toNat ≤ rt1.toNat := Nat.le_trans hrtp0 (by rw [← hpr1]; exact Nat.le_add_right _ _)
        have hq3 : rt1.toNat + 4 * (la.length - min x.a.Mc.nPc la.length) ≤ x.rl.toNat :=
          Nat.le_trans (Nat.add_le_add_left hq8 _) (hpr2 ▸ hrl2)
        have hq4 : x.rt.toNat ≤ rt2.toNat := Nat.le_trans hq2 (by rw [← hpr2]; exact Nat.le_add_right _ _)
        simp only [ConLecheX86.Prove.F9.LpsEqRW.lpsEqRWC, List.length_map, hlen1', hlen2', Nat.mul_zero,
          BitVec.add_zero]
        constructor
        · refine RdOK.within_wr hfix.racc.2.2.2 ?_
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hrtp0)]
          first | exact d_le_sub hrtp0 hq1 | lia
        · refine RdOK.within_wr hfix.racc.2.2.2 ?_
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hq2)]
          first | exact d_le_sub hq2 hq3 | lia
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        have e0 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 160) =
            0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        exact ⟨hsr2.within (by rw [e0]; simp), hsw2.within (by rw [e0]; simp)⟩
      case hend =>
        intro ra' a' s' hends _
        exact hends.elim
      case hret =>
        intro s3 hres3
        have hpr1 : (nx (nx tA la.length) la.length).toNat + round8 (4 * (la.length - min x.a.Mc.nPc la.length)) =
            rt1.toNat := by rw [hrt1n, htp0]
        have hpr2 : rt1.toNat + round8 (4 * (la.length - min x.a.Mc.nPc la.length)) = rt2.toNat := hrt2n.symm
        have hq2 : x.rt.toNat ≤ rt1.toNat := Nat.le_trans hrtp0 (by rw [← hpr1]; exact Nat.le_add_right _ _)
        have hq4 : x.rt.toNat ≤ rt2.toNat := Nat.le_trans hq2 (by rw [← hpr2]; exact Nat.le_add_right _ _)
        obtain ⟨hr3, -⟩ := hres3
        have hs1 : ConLecheX86.Prove.F9.LpsEqRW.sl (v1.map (BitVec.ofNat 32)) 0
            (la.length - min x.a.Mc.nPc la.length) = v1.map (BitVec.ofNat 32) :=
          d_sl_full (by rw [List.length_map, hlen1'])
        have hs2 : ConLecheX86.Prove.F9.LpsEqRW.sl (v2.map (BitVec.ofNat 32)) 0
            (la.length - min x.a.Mc.nPc la.length) = v2.map (BitVec.ofNat 32) :=
          d_sl_full (by rw [List.length_map, hlen2'])
        have hr3' : s3.regs.rax.toBitVec =
            if v1.map (BitVec.ofNat 32) = v2.map (BitVec.ofNat 32) then 1#64 else 0#64 := by
          rw [← hs1, ← hs2]; exact hr3
        simp only [ConLecheX86.Prove.F9.LpsEqRW.lpsEqRWC]
        have hwf4 : σ4.store.WF2 := hrep4.1.wf2
        have h3 : (la.drop x.a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ2 = .ok (v1, σ3) := by
          rw [← d_drop_min la x.a.Mc.nPc]; exact hM1
        have h4 : (ma.drop x.a.Mc.nPc).mapM (fun b => @eraseFVarTysF2 RState T.I b) σ3 = .ok (v2, σ4) := by
          rw [← d_drop_min ma x.a.Mc.nPc, ← hmlen]; exact hM2
        have himg4 : ImgOK T x σ4 x4 φ4 :=
          ⟨hrep4, ConLecheX86.F2.Prove.F11.IGeom.trans T hok.himg.geo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo3 hgeo4), hka4, hok.himg.ext.trans (hext3.trans hext4),
            Nat.le_trans hφ4 (Nat.le_trans hφ3 hok.himg.φle), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.himg.ext) (hext3.trans hext4) hok.himg.ext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk))⟩
        have hrt2t : x.rt.toNat ≤ rt2.toNat := hq4
        by_cases heq : v1.map (BitVec.ofNat 32) = v2.map (BitVec.ofNat 32)
        ·
          rw [if_pos heq] at hr3'
          refine d_wpS_ent ?_ (reg_d_eqE T hk hnc hmc x R ra t σ2 x2 φ2 lh I' us' la ma tA w s.regs.rax.toBitVec σ3 σ4 x4 φ4 v1 v2
              rt1 rt2 _ ⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩ hfix hok hrax h3 h4 hres1 hres2 hlen1 hlen2 himg4
              (hext3.trans hext4) hext4 hrt1' hrt2' hroom2 heq hr3' henv4)
          simp only [ConLecheX86.Prove.F9.LpsEqRW.lpsEqRWC, MemC, Fr, memRegion_zero, emp_sepConj, sepConj_emp]
          xnormt
          refine entails_trans (d_ent_conv (by xent) (d_stack_join h8)) ?_
          refine entails_trans (d_ent_conv (by xent) (d_lst_join tA la hdl)) ?_
          refine entails_trans (d_ent_conv (by xent) (d_lst_join (nx tA la.length) ma hdl')) ?_
          refine entails_trans (d_ent_conv (by xent) (d_out_lst (nx (nx tA la.length) la.length) hlen1)) ?_
          refine entails_trans (d_ent_conv (by xent) (d_out_lst rt1 hlen2)) ?_
          xent
        ·
          rw [if_neg heq] at hr3'
          refine d_wpS_ent ?_ (reg_d_neE T hk x R ra t σ2 x2 φ2 lh I' us' la ma tA w s.regs.rax.toBitVec σ3 σ4 x4 φ4 v1 v2
              rt1 rt2 _ ⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩ hfix hok h3 h4 hlen1 hlen2 himg4
              hrt1' hrt2' hroom2 heq hr3' henv4)
          simp only [ConLecheX86.Prove.F9.LpsEqRW.lpsEqRWC, MemC, Fr, memRegion_zero, emp_sepConj, sepConj_emp]
          xnormt
          refine entails_trans (d_ent_conv (by xent) (d_stack_join h8)) ?_
          refine entails_trans (d_ent_conv (by xent) (d_lst_join tA la hdl)) ?_
          refine entails_trans (d_ent_conv (by xent) (d_lst_join (nx tA la.length) ma hdl')) ?_
          refine entails_trans (d_ent_conv (by xent) (d_out_lst (nx (nx tA la.length) la.length) hlen1)) ?_
          refine entails_trans (d_ent_conv (by xent) (d_out_lst rt1 hlen2)) ?_
          xent

end DE

end ConLecheX86.F2.Prove.F11.G4T.K53
