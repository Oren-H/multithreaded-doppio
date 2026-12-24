import ConLecheX86.F2.Prove.F11.NestState.CtorNfKC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc)
open ConLecheX86.Prove.F11.NestState.Code
open ConLecheX86.F2.Prove.F11.G4T.K53Erase (mapM_take_succ mapM_take_zero ibList_snoc round8_le le_round8 round8_mod
  words64_region hsRO_intro wpS_sepExists wpS_pureL region40)

variable (T : TierI) [XHost]

theorem r_loopK {k : Nat} (hk : XInfixAt nfCode k) {nd ndr : Nat} (hnd : 96 + ndr ≤ nd)
    (hr : (rfvK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (x : IArgs T NfA) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List Handle) (σi : RState)
    (xi : KImg T.V) (φi : Nat) (fw : List (BitVec 64)) (dsw : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((ctorNfKC T nd).Outcome 0 x R ra t) (.loop vs σi xi φi fw dsw) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hok, hfix⟩ := hpre
  have hfr := hfix.frame
  have hvle := hok.le
  have hneed := hfix.need
  simp only [LoopMem, FrameOpen, CellMem]
  have hrdF : RdOK s.regs.rbx.toBitVec 128 := hbx ▸ hfr.rd
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, hfw⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64,
      fw = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10] := by
    match fw, hfr.len with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  subst hfw
  simp only [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, sepConj_emp, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [← hbx]
  xnormt
  have hn5 : w5.toNat = x.a.fr.ds.length := hfr.w5
  have hdsl : dsw.length = x.a.fr.ds.length := by rw [← hfr.dsEq, List.length_map]
  xrunH hk
  case ht =>
    rename_i hge
    have hn : vs.length = x.a.fr.ds.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; lia
    xcut (.ty vs σi xi φi [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10] dsw)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hok, hfix, hn⟩
    · simp only [LoopMem, FrameOpen, CellMem, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil,
        sepConj_emp, List.getD_cons_succ, List.getD_cons_zero]
      rw [← hbx]
      xnormt
      xsep hm
    · lia
  case h.hf.h =>
    rename_i hlt0
    have hlt : vs.length < x.a.fr.ds.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt0; lia
    have hlt' : s.regs.r12.toBitVec.toNat < dsw.length := by lia
    have hrd4 : RdOK w4 (4 * dsw.length) := hfr.dsRd
    rw [words32RO_splitB w4 s.regs.r12.toBitVec dsw hlt']
    xrunH hk
    have hsrci : (dsw.getD s.regs.r12.toBitVec.toNat 0#32).toNat = x.a.fr.ds[vs.length] := by
      have e1 : x.a.fr.ds[vs.length] = (dsw.map BitVec.toNat)[vs.length]'(by rw [List.length_map]; lia) := by
        simp only [hfr.dsEq]
      rw [e1, List.getElem_map, h12, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia),
        Option.getD_some]
    obtain ⟨_, hregs0⟩ := hfix.regs
    have hlive : LiveE σi.store x.a.fr.ds[vs.length] :=
      (hregs0.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hlt)).ext hok.ext
    have hfvok : FvMapOK σi.store (fmap x.a) := fvMapOK_ext hok.ext hregs0.2.2.2.2.2.2.2.2.2
    have h88 : (t.regs.rsp.toBitVec - 88#64).toNat = t.regs.rsp.toBitVec.toNat - 88 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hfix.area.below (n := 96) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hr8 := le_round8 (40 + 4 * x.a.fr.ds.length)
    have hroom' := hfix.room'
    have e4 : s.regs.r12.toBitVec * 4#64 = BitVec.ofNat 64 (4 * s.regs.r12.toBitVec.toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have ha : x.rt + 40#64 + BitVec.ofNat 64 (4 * vs.length) = x.rt + 40#64 + s.regs.r12.toBitVec * 4#64 := by
      rw [e4, h12]
    have hwr : WrOK (x.rt + 40#64 + s.regs.r12.toBitVec * 4#64) 4 := by
      rw [← ha]
      have := hfix.racc.2.2.2.sub (40 + 4 * vs.length) 4 (by lia)
      rwa [show x.rt + BitVec.ofNat 64 (40 + 4 * vs.length) = x.rt + 40#64 + BitVec.ofNat 64 (4 * vs.length) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at this
    have hrd16 : RdOK (s.regs.rbp.toBitVec + 16#64) 8 := by
      rw [hbp]; exact RdOK.of_wr (hfix.racc.2.2.2.sub 16 8 (by lia))
    xcallK hr with (⟨x.S, x.B, x.fe, xi, σi, φi, false, x.lo, x.lim,
        ⟨t.regs.rsp.toBitVec - 88#64, fmap x.a, x.a.fr.ds[vs.length]⟩⟩ : KArgs T.V RFA) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      rw [hsp]
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
    case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
    case hregs =>
      refine ⟨hsp, ?_, hlive, hfvok⟩
      show (BitVec.setWidth 64 (dsw.getD s.regs.r12.toBitVec.toNat 0#32)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hsrci
    case hrep => exact hok.rep
    case hn => exact Nat.le_trans hok.φle hfix.top
    case htop => exact Nat.le_trans hok.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + ndr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp, h88]; lia
    case hacc => exact hfix.acc.of_geom hok.geo
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp, h88]; have := hfix.al; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ((out_eqK T nd x R ra t _).mpr (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_)))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact any_absorb (any_absorb hm')
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax, hlv1⟩ := hres1
      have hrax' : s1.regs.rax.toBitVec.toNat = v1 := hrax
      have hv : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v1 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax']
      have hsplit : memRegion (x.rt + 40#64 + BitVec.ofNat 64 (4 * vs.length))
            (4 * x.a.fr.ds.length - 4 * vs.length) =
          memRegion (x.rt + 40#64 + BitVec.ofNat 64 (4 * vs.length)) 4 ∗
            memRegion (x.rt + 40#64 + BitVec.ofNat 64 (4 * vs.length) + BitVec.ofNat 64 4)
              (4 * x.a.fr.ds.length - 4 * vs.length - 4) := by
        rw [← memRegion_split _ 4 _ (by lia)]; congr 1; lia
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      rw [hsplit, ha, show x.rt + 16#64 = s.regs.rbp.toBitVec + 16#64 by rw [hbp]]
      xrunH hk
      have hgeo1' : KGeom T.V xi x1 := hgeo1
      have hext1' : σi.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ φi := hφ1
      have hm1' : @replaceFVarsF2 RState T.I (fmap x.a) x.a.fr.ds[vs.length] σi = .ok (v1, σ1) := hm1
      xcut (.loop (vs ++ [v1]) σ1 x1 φ1 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10] dsw)
      · refine ⟨⟨hsp, hbx, hbp, ?_, h13, h14, h15, by first | rfl | exact hdf, hkept⟩,
          ⟨?_, ?_, hrep1, hok.geo.trans hgeo1', hok.ext.trans hext1', Nat.le_trans hφ1' hok.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) hext1' hok.ext_pk hext1'_pk), ?_⟩, hfix⟩
        · show (s.regs.r12.toBitVec + 1#64).toNat = _
          rw [BitVec.toNat_add, h12, List.length_append, List.length_singleton]
          simp only [BitVec.toNat_ofNat]; lia
        · rw [List.length_append, List.length_singleton]
          exact mapM_take_succ _ _ _ hlt hok.run hm1'
        · rw [List.length_append, List.length_singleton]; lia
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact (hok.live h hh).ext hext1'
          · rw [List.mem_singleton.1 hh]; exact hlv1
      · rw [hv, ← ha, ← words32RO_splitB w4 s.regs.r12.toBitVec dsw hlt', hbp, hsp] at hm
        xnorm_at hm
        have hA : x.rt + 40#64 + BitVec.ofNat 64 (4 * (vs.length + 1)) =
            x.rt + 40#64 + BitVec.ofNat 64 (4 * vs.length) + 4#64 := by
          rw [BitVec.add_assoc (x.rt + 40#64)]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have hN : 4 * x.a.fr.ds.length - 4 * (vs.length + 1) = 4 * x.a.fr.ds.length - 4 * vs.length - 4 := by
          lia
        simp only [LoopMem, FrameOpen, CellMem, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil,
          sepConj_emp, List.getD_cons_succ, List.getD_cons_zero, List.map_append, List.map_cons, List.map_nil,
          List.length_append, List.length_singleton]
        rw [ibList_snoc, List.length_map, hA, hN, ← hbx]
        xnormt
        xsep hm
      · simp only [List.length_append, List.length_singleton]; lia
end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
