import ConLecheX86.F2.Prove.F11.G4T.K53App
import ConLecheX86.F2.Prove.F11.G4T.K53ECuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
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
import ConLecheX86.F2.Prove.F11.TierLendE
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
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
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

section AppE

variable [XHost] (T : TierI)

set_option maxHeartbeats 8000000 in
theorem r_appE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd ndp : Nat} (hnp : 160 + ndp ≤ nd)
    (hma : (mkAppK T.V ndp).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (lh us' : Handle) (la : List Handle)
    (tA tj : BitVec 64) (i : Nat) (hc : Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (w : FrW) :
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) (.app lh us' la tA tj i hc σi xi φi w) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix, hok, h12, hrax, henv⟩ := hpre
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
  have hwf : σi.store.WF2 := hok.himg.rep.1.wf2
  have hc32 : hc < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hok.hlive
  have hd := hok.hd
  have hle := hok.hle
  have hlen32 := hok.hc32
  have htj := hok.htop.1.le2
  have hmj := hok.htMj
  have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * la.length)
  have hrlx := x.rl.isLt
  simp only [MemC, Fr, JApp, Lst, IbRoom]
  xrun hk
  case h.hf.h.h =>
    rename_i hne
    have hlt : i < (la.take x.a.Mc.nPc).length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have : s.regs.r12.toBitVec.toNat ≠ w.f88.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      lia
    have hlt' : i < la.length := by rw [List.length_take] at hlt; lia
    have hb : s.regs.r12.toBitVec.toNat < (G0.cells32 la).length := by
      simp only [G0.cells32, List.length_map]; lia
    have hea : (w.f80 + s.regs.r12.toBitVec * 4#64).toNat = tA.toNat + 4 * i := by
      rw [ap_ix4 _ _ (by rw [hok.htA, h12]; lia), hok.htA, h12]
    have hrd : RdOK (w.f80 + s.regs.r12.toBitVec * 4#64) 4 := by
      refine RdOK.within_wr hfix.racc.2.2.2 ?_
      have := hok.hrtA
      rw [BitVec.toNat_sub, hea]; have := x.rt.isLt; lia
    rw [show IbList tA (G0.cells32 la) = IbList w.f80 (G0.cells32 la) by rw [hok.htA]]
    xrun hk
    have hli : LiveE σi.store la[i] := (hok.hliveA _ (List.getElem_mem hlt'))
    have hli32 : la[i] < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hli
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hfix.area.below (n := 160) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    xcallK hma with (⟨x.S, x.B, x.fe, xi, σi, φi, false, x.lo, x.lim, ⟨hc, la[i]⟩⟩ : KArgs T.V HH)
      (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨?_, ?_, hok.hlive, hli⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = hc
        have hc32' : hc < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.himg.rep.1.wf2 hok.hlive
        simp only [BitVec.toNat_setWidth]; rw [hrax, Nat.mod_eq_of_lt hc32', Nat.mod_eq_of_lt (by lia)]
      · show (BitVec.setWidth 64 ((G0.cells32 la).getD s.regs.r12.toBitVec.toNat 0#32)).toNat = la[i]
        have hli32' : la[i] < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.himg.rep.1.wf2 (hok.hliveA _ (List.getElem_mem hlt'))
        rw [BitVec.toNat_setWidth, h12]
        simp only [G0.cells32, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt',
          Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hli32']; exact Nat.mod_eq_of_lt (Nat.lt_trans hli32' (by decide))
    case hrep => exact hok.himg.rep
    case hn => exact Nat.le_trans hok.himg.φle hfix.top
    case htop => exact Nat.le_trans hok.himg.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + ndp + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hok.himg.acc
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact any_absorb hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax1, hlv1⟩ := hres1
      have hgeo1' : KGeom T.V xi x1 := hgeo1
      have hext1' : σi.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ φi := hφ1
      have hm1' : ConLecheX86.Model.M3c.mkAppHF2 hc la[i] σi = .ok (v1, σ1) := hm1
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      rw [← h14']
      xrun hk
      xcut (.app lh us' la tA tj (i + 1) v1 σ1 x1 φ1 w)
      · refine ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix, ⟨?_, ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hok.himg.geo
          (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1'), hok.himg.acc.of_geom hgeo1', hok.himg.ext.trans hext1',
          Nat.le_trans hφ1' hok.himg.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.himg.ext) hext1' hok.himg.ext_pk hext1'_pk)⟩, ?_, hok.hlh, hok.hc32, fun h hh => (hok.hliveA h hh).ext hext1',
          hlv1, by lia, hok.hd, hok.htA, hok.htop, hok.htMj, hok.hrtA, hok.htAal⟩, ?_, hrax1, hgeo1'.2.2.1.trans henv⟩
        · rw [hok.hmodel, ap_drop_cons _ _ hlt, List.getElem_take]
          exact kApp_cons T hm1'
        · obtain ⟨I', hv⟩ := hok.hhead
          exact ⟨I', hext1'.viewE? hv⟩
        · show (s.regs.r12.toBitVec + 1#64).toNat = i + 1
          rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; lia
      · rw [← show IbList tA (G0.cells32 la) = IbList w.f80 (G0.cells32 la) by rw [hok.htA], h14'] at hm
        simp only [MemC, Fr, JApp, Lst, IbRoom]
        xsep hm
      · lia
  case ht.h =>
    rename_i heq
    have hi : i = (la.take x.a.Mc.nPc).length := by
      have := congrArg BitVec.toNat heq; rw [h12, hd] at this; exact this
    obtain ⟨-, -, -, -, -, -, -, -, ⟨hhl, hshk, -, -⟩, -⟩ := hfix.regs
    have hrbA : RdOK s.regs.rbx.toBitVec (8 * x.a.hdr.length) := hbx ▸ hfix.cok.1.1
    have hrb0 : RdOK s.regs.rbx.toBitVec 4 :=
      hrbA.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hhl]; decide)
    have hrb48 : RdOK (s.regs.rbx.toBitVec + 48#64) 8 :=
      hrbA.within (by rw [show s.regs.rbx.toBitVec + 48#64 - s.regs.rbx.toBitVec = 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hhl]; decide)
    clear hrbA
    have hhl0 : 0 < x.a.hdr.length := by rw [hhl]; decide
    have hhl6 : 6 < x.a.hdr.length := by rw [hhl]; decide
    simp only [CellsU]
    rw [← hbx]
    xrun hk
    have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    obtain ⟨hsr2, hsw2⟩ := hfix.area.guard (slack := 160) (by lia)
    rw [memRegion_split_below h8, ← h14']
    xcallHe hal with (⟨x.rb, tj, x.rl⟩ : AllocArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ibAllocC, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_r14, memRegion_zero, emp_sepConj, IbRoom]
      xnormt
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hargs => exact hok.htop.1
    case hacc =>
      show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec tj x.rl
      rw [F7.callEntry_r14, h14']; exact hfix.racc.mono hok.htop.2 hok.htop.1.le2
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      have e0 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 160) =
          0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      exact ⟨hsr2.within (by rw [e0]; simp), hsw2.within (by rw [e0]; simp)⟩
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'
        exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
    case hret =>
      intro s1 hres1
      have hrax1 : s1.regs.rax.toBitVec = tj := hres1.1
      simp only [ibAllocC, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_r14, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_rdi, memRegion_zero, emp_sepConj]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_pureL fun ⟨hle4, _⟩ => ?_
      have hk32 : (BitVec.setWidth 32 (x.a.hdr.getD 0 0#64 >>> 0)).toNat = x.a.p.k := by
        rw [BitVec.ushiftRight_zero]; exact hshk
      have hkl : x.a.p.k < 2 ^ 32 := by rw [← hk32]; exact BitVec.isLt _
      have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.hdr.getD 0 0#64 >>> 0)) <<< 2).toNat =
          4 * x.a.p.k := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hk32, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by lia)]; lia
      rw [hrdi] at hle4 ⊢
      have htal := hok.htop.1.al_top
      have hral := hok.htop.1.al_lim
      have hal8 : (x.rl.toNat - tj.toNat) % 8 = 0 := by lia
      have hfit : tj.toNat + round8 (4 * x.a.p.k) ≤ x.rl.toNat := by
        have := ConLecheX86.F2.Prove.F11.G4T.K53Erase.round8_le hle4 hal8; lia
      have hr8k := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * x.a.p.k)
      have hsplit : memRegion tj (round8 (4 * x.a.p.k)) = memRegion tj (4 * x.a.p.k) ∗
          memRegion (tj + BitVec.ofNat 64 (4 * x.a.p.k)) (round8 (4 * x.a.p.k) - 4 * x.a.p.k) := by
        rw [← memRegion_split _ _ _ (by lia)]; congr 1; lia
      rw [hsplit, ap_region_eq tj x.a.p.k (by lia)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun nsF2 => ?_
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_pureL fun hns => ?_
      xrun hk
      have hnx : (nx tj x.a.p.k).toNat = tj.toNat + round8 (4 * x.a.p.k) := nx_toNat (by lia)
      have htopN : TopOK T x (nx tj x.a.p.k) := by
        have := hok.htop.1.le1; have := hok.htop.2
        have := ConLecheX86.F2.Prove.F11.G4T.K53Erase.round8_mod (4 * x.a.p.k)
        refine ⟨⟨?_, ?_, ?_, hral⟩, ?_⟩ <;> rw [hnx] <;> lia
      xcut (.names lh us' la tA tj hc σi xi φi 0 nsF2 { w with f96 := s.regs.rax.toBitVec, f104 := tj })
      · refine ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix, ⟨?_, hok.himg, hok.hhead, hok.hlh, hok.hc32,
          hok.hliveA, hok.hlive, hrax, hok.hd, hok.htA, rfl, hns, Nat.zero_le _, fun j hj => absurd hj (by lia),
          htopN, hfit, hok.htMj, hok.hrtA, hok.htAal, htal⟩, ?_, ?_, hrax1, ?_, henv⟩
        · rw [hok.hmodel, hi, List.drop_length]; exact kApp_nil T
        · simp
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.hdr.getD 0 0#64 >>> 0))).toNat = x.a.p.k
          rw [BitVec.toNat_setWidth, hk32, Nat.mod_eq_of_lt (by lia)]
        · simp
      · rw [hrax1, h14', hbx] at hm
        simp only [MemC, Fr, JApp, Lst, IbRoom, IbList, CellsU, nx] at hm ⊢
        rw [hns, memRegion_split_below h8]
        xsep hm
      · lia

/-- **`RegAppE`** from `st_mk_app`'s and `ib_alloc`'s contracts: `r_appE` at every frame. -/
theorem regApp_ofE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd ndp : Nat} (hnp : 160 + ndp ≤ nd)
    (hma : (mkAppK T.V ndp).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) : RegAppE T nd :=
  fun x R ra t lh us' la tA tj i hc σi xi φi w => r_appE T hk hnp hma hal x R ra t lh us' la tA tj i hc σi xi φi w

end AppE

end ConLecheX86.F2.Prove.F11.G4T.K53
