import ConLecheX86.F2.Prove.F11.G4T.FormerTy
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FormerTyOut
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.FSpec
open ConLecheX86.Prove.F11.G4T.FSpec (FyA fySig)
open_if_ns ConLecheX86.Prove.F11.G4T.CtorAt
open ConLecheX86.Prove.F11.Leaf (ILA KsLoc ftSig FTA IbFrom IbFromAcc EnvListAt)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig famTeleXK)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecAt CRecOK)
open ConLecheX86.F2.Prove.Env (envFindC FindArgs)

namespace ConLecheX86.F2.Prove.F11.G4T.FormerTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T
open ConLecheX86.Prove.F11.G4T.FormerTy

open ConLecheX86.F2.Prove.F11.G4T.Code

variable [XHost] (T : TierI)

/-! ## The IND CREC `env_find` hands back, its word list in front -/

section Crec

open ConLecheX86.Prove.Env (EnvAcc ListAt KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

/-- **The CREC at `(rax, rdx)` of the image**: word `o` of one word list `ws` at `rdx` (ENV's or the
record area's), the facts the stepper's reads ask, `EnvCells` as that list and the rest, and every counted list of
`ws` below `lim` a list of the image (`Leaf.EnvListAt`). -/
theorem crec_list {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hrep : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat) (G : SepProp),
      rax.toNat = rdx.toNat + 8 * o ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧ 0 < rdx.toNat ∧
      rdx.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK rdx (8 * ws.length) ∧ EnvCells S e = (rdx ↦₆₄* ws) ∗ G ∧
      (∀ q ks, ListAt ws lim q ks → EnvListAt e (rdx + BitVec.ofNat 64 (8 * q)) ks) := by
  obtain ⟨o, ⟨hA, hD, hC⟩ | ⟨hA, hD, hC⟩⟩ := h
  · subst hA hD
    have h1 := hC.1
    have h2 := hrep.et_le
    have h3 := hrep.eb_geom
    refine ⟨e.ews, e.et, o, _, ?_, hC, h2, h3.1, h3.2, RdOK.of_wr hacc.1, envCells_eb S e,
      fun q ks hL => ⟨q, Or.inl ⟨rfl, hL⟩⟩⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · subst hA hD
    have h1 := hC.1
    have h2 := hrep.rt_le
    have h3 := hrep.rb_geom
    refine ⟨e.rws, e.rt, o, _, ?_, hC, h2, h3.1, Nat.le_of_lt h3.2, RdOK.of_wr hacc.2.2.2, envCells_rb S e,
      fun q ks hL => ⟨q, Or.inr ⟨rfl, hL⟩⟩⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end Crec

set_option maxHeartbeats 4000000 in
theorem r_out {k : Nat} (hk : XInfixAt IbClassFormerTy.code k) (mode : ConLeche.CheckMode) (nB nF nI : Nat)
    (L : EnvLink T.V) (hfl : FoundLive T.V)
    (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (a : IArgs T FyA) (R : SepProp) (ra : Int64) (t : MachineData) (tm : List (BitVec 64)) :
    (cuts T mode nB nF nI a R ra t).Region ((formerTyC T mode nB nF nI).Outcome 0 a R ra t) (.out tm) := by
  xenter hk
  obtain ⟨htsp, hsi, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hnone, hX, htm, haM,
    ⟨s0, hs0, hargs, hacc⟩, hal⟩ := hpre
  obtain ⟨-, -, ⟨-, -, hlive, hout⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  obtain ⟨hnn, hls⟩ := hout hnone
  have hneed' : a.lo.toNat + (32 + max nB (max nF nI)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 24) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hst0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := harea8.guard (slack := 0) (by have := harea8.1; omega)
  have hfuel : a.φ < 2 ^ 64 := by have : fuelTop = 4611686018427387904 := rfl; omega
  have htl : tm.length = 8 := htm.len
  have hind : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 0))).toNat = a.a.M.ind := by
    rw [zx32_toNat]; have h := htm.ind; simp only [TmInd, lo32] at h; simpa using h
  simp only [XO]
  have haM' := haM
  rw [← hsi] at haM'
  rw [← hsi]
  xrun hk
  refine wpS_callR' (x := (⟨a.σ.store, a.fe, a.x.img, L.img a.x.env, a.a.M.ind, 0, a.φ⟩ : FindArgs))
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
      T.V.T.cells a.S a.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.x.hs ∗
      T.V.keptCells a.S a.B a.x.kept ∗ LimitCell a.S a.lim ∗ TowerCell a.S false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      XO a.a tm ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat) ∗ R)
    (D := 8) ?htgt hef (by omega) (by decide) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case htgt => xtgt
  case hmem =>
    simp only [envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
      ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, XO]
    rw [hS', hB', L.cells, memRegion_split_below (n := 8) (lo := a.lo) (r := s.regs.rsp.toBitVec) (by omega), hsi]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hrep.1, L.ok _ _ _ _ hrep.2.2.1, hnn, ?_⟩, hfuel⟩
    exact hind
  case hacc =>
    show ConLecheX86.Prove.Store.StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec a.x.img ∧ _
    rw [hS', hB']; exact ⟨hka.1, L.acc _ _ _ hka.2.2.1⟩
  case hstk => exact hst0
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 12 apply any_absorb
      exact hm'
  case hret =>
    intro s2 hres
    obtain ⟨hfind, hdi2, -, -, -⟩ := hres
    simp only [envFindC]
    refine wpS_exF (fun f' hf' => ?_)
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hfind
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hS', hB']
    rcases hc : EnvV.findV a.σ.store a.fe a.a.M.ind with _ | c
    · rw [hc] at hfind
      obtain ⟨hax, hdx⟩ := hfind
      xrun hk
      xend
      have hm' := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
      refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept ?_
      iterate 13 apply any_absorb
      exact hm'
    · rw [hc] at hfind
      have hER := L.ok _ _ _ _ hrep.2.2.1
      have hEA := L.acc _ _ _ hka.2.2.1
      obtain ⟨ws, lim, o, G, hro, hcr, hlimw, hdx0, hgeo, hrd, hG, hlist⟩ :=
        crec_list (S := a.S) hER hEA hfind
      have hol : o + 6 ≤ ws.length := by have := hcr.1; omega
      rw [hG]
      xrun hk
      · rename_i h0
        exfalso
        have : s2.regs.rax.toBitVec.toNat = 0 := by rw [h0]; rfl
        omega
      · xend
        have hm' := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
        refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept ?_
        iterate 13 apply any_absorb
        exact hm'
      have h4 : BitVec.setWidth 8 (ws.getD ((s2.regs.rax.toBitVec - s2.regs.rdx.toBitVec).toNat / 8) 0#64) =
          4#8 := by assumption
      rw [sub_div8 hro, Nat.mul_div_cancel_left _ (by decide)] at h4
      obtain ⟨cvF2, capsF2, rfl⟩ := kind4 hcr.2.2.2.2 (by rw [fld0_8]; exact congrArg BitVec.toNat h4)
      have hlv : LiveE a.σ.store cvF2.type := hfl _ _ _ _ hrep.2.2.1 _ _ hc
      refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          XO a.a tm ∗ R)
        ?htgt hft (⟨a.S, a.B, a.fe, a.x, a.σ, f', false, a.lo, a.lim, ⟨cvF2, capsF2, a.S, a.rb, a.rl, a.rt⟩⟩ :
          KArgs T.V FTA)
        ?hmem ?h14 ?h15 ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case htgt => xtgt
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt ftSig
        dsimp only
        simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell]
        rw [L.cells, hG]
        refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (ibFrom_of_room hroom))))))))))))) ?_
        rw [memRegion_split_below (n := 8) (lo := a.lo) (r := s.regs.rsp.toBitVec) (by omega)]
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact hlv
      case hxa => exact ⟨rfl, rfl, hfind⟩
      case hrep => exact hrep
      case hn => show f' ≤ fuelTop; omega
      case htop => show f' ≤ fuelTop; omega
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nF + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hka
      case hxacc => exact hra
      case harea => exact harea8
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · iterate 5 apply any_absorb
          exact hm'
      case hret =>
        intro s3 ty σ1 x1 φ1 hM hres1 hrep1 hg1 hext1 hφ1 hext1_pk
        dsimp only at hM hrep1 hg1 hext1 hφ1 hext1_pk
        have hty : s3.regs.rax.toBitVec.toNat = ty ∧ LiveE σ1.store ty := hres1
        have hgenv : x1.env = a.x.env := hg1.2.2.1
        delta ConLecheX86.F2.Prove.F7.KAt ftSig
        dsimp only
        refine wpS_openIb (fun top ⟨hroom1, hrt1⟩ => ?_)
        rw [ConLecheX86.F2.Prove.F11.G4T.CtorAt.kcells_eq]
        simp only [ConLecheX86.F2.Prove.F11.G4T.CtorAt.KRest]
        rw [hgenv, L.cells, hG]
        have hro12 : (s2.regs.rax.toBitVec + 12#64).toNat = s2.regs.rdx.toBitVec.toNat + (8 * (o + 1) + 4) := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        xstep 1
        xstep 1
        have hoff12 : (s2.regs.rax.toBitVec + 12#64 - s2.regs.rdx.toBitVec).toNat = 8 * (o + 1) + 4 := by
          rw [BitVec.toNat_sub]; have := s2.regs.rdx.toBitVec.isLt; omega
        rw [hoff12, show (8 * (o + 1) + 4) / 8 = o + 1 by omega, show (8 * (o + 1) + 4) % 8 = 4 by omega]
        have hL := hcr.2.2.1
        have hLq := hL.1
        simp only [ConLecheX86.Prove.Env.listWords] at hLq
        have hXq : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32))).toNat =
            ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32 := by
          rw [zx32_toNat]
          simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
            Nat.shiftRight_eq_div_pow]
          rfl
        have hXw : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32))).toNat <
            ws.length := by rw [hXq]; omega
        xstep 2
        rw [hXq]
        obtain ⟨vs, hvs⟩ := hls
        have hvs1 := ConLecheX86.Model.Store.Ext.viewLs? hext1 hvs
        have ⟨hlv2, hw1, hvl⟩ := ConLecheX86.F2.Prove.F11.G4T.CtorAt.ls_facts hrep1.1.wf2 hrep1.1.arena hvs1
        have hlvl : (hi32 tm 0).toNat = a.a.M.lvls := htm.lvls
        have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat = a.a.M.lvls := by
          rw [zx32_toNat]; exact hlvl
        have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat + 4 ≤
            x1.img.us.length := by
          rw [hidx]; exact hlv2
        have hka1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg1
        have hB4 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := RdOK.of_wr (hB' ▸ hka1.1.2.1)
        have hcnt : (BitVec.setWidth 64 (BitVec.setWidth 32
            (ws.getD (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64))).toNat = cvF2.lps.length := by
          rw [zx32_toNat]; exact list_count hL
        have hrax : (BitVec.setWidth 64 (x1.img.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat + 2) 0#32)).toNat =
              vs.length := by
          rw [hidx]; exact unit_val hw1 hvl
        have hEL : EnvListAt (L.img x1.env) (s2.regs.rdx.toBitVec +
            BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32)) cvF2.lps := by
          rw [hgenv]; exact hlist _ _ hL
        have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := by rw [htsp]; bv_omega
        rw [← hB']
        xrun hk
        all_goals
          refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := IbRoom a.S a.rb top a.rl ∗ memRegion a.rt (top.toNat - a.rt.toNat) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
              XO a.a tm ∗ R)
            ?htgt hil (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨cvF2.lps, a.a.M.lvls, vs, ty,
              .env (s2.regs.rdx.toBitVec +
                BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32))⟩⟩ : KArgs T.V ILA)
            ?hmem ?h14 ?h15 ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
          case htgt => xtgt
          case hmem =>
            delta ConLecheX86.F2.Prove.F7.KAt ilpSig
            dsimp only
            rw [ConLecheX86.F2.Prove.F11.G4T.CtorAt.kcells_eq]
            simp only [ConLecheX86.F2.Prove.F11.G4T.CtorAt.KRest]
            rw [hgenv, L.cells, hG, ← hB']
            xent
          case h14 => exact hS'
          case h15 => exact hB'
          case hregs =>
            refine ⟨addr_A _ _ _ hXq, ConLecheX86.F2.Prove.F11.G4T.CtorAt.addr_ls4 _ _ _ hidx, hvs1, ?_, hty.1, hty.2⟩
            first
              | exact min_ult_false hrax hcnt (by assumption)
              | exact min_ult_true hrax hcnt (by assumption)
          case hxa => exact hEL
          case hrep => exact hrep1
          case hn => show φ1 ≤ fuelTop; omega
          case htop => show φ1 ≤ fuelTop; omega
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nI + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hacc => exact hka1
          case hxacc => trivial
          case harea => exact harea8
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
          case hdf => rfl
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · iterate 7 apply any_absorb
              exact hm'
          case hret =>
            intro s5 v σ2 x2 φ2 hM2 hres2 hrep2 hg2 hext2 hφ2 hext2_pk
            dsimp only at hM2 hrep2 hg2 hext2 hφ2 hext2_pk
            have hv2 : s5.regs.rax.toBitVec.toNat = v ∧ LiveE σ2.store v := hres2
            delta ConLecheX86.F2.Prove.F7.KAt ilpSig
            dsimp only
            obtain ⟨hsr, -⟩ := harea.guard (slack := 24) (by omega)
            have hsr' : RdOK s.regs.rsp.toBitVec 32 := by rw [hsp']; simpa using hsr
            have r0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr'.sub 0 8 (by omega)
            have r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hsr'.sub 8 8 (by omega)
            have r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hsr'.sub 16 8 (by omega)
            have r24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr'.sub 24 8 (by omega)
            clear hsr hsr' hrd hB4 haM'
            xrun hk
            xend
            have hg12 := ConLecheX86.F2.Prove.F7.KGeom.trans hg1 hg2
            refine ConLecheX86.F2.Prove.F11.ibC.out_ret T v σ2 x2 φ2 top ?_ (by first | rfl | exact hdf) ?_ hkept
              ⟨?_, hv2, hrep2, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hg12, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg12, hext1.trans hext2, by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hrt1,
                hroom1⟩ ?_
            · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
              rw [htsp]; bv_omega
            · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
            · rw [fy_outside T hnone hc hM hvs1]; exact hM2
            · have e24 : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec := htsp.symm
              have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [htsp]; bv_omega
              have e8 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [htsp]; bv_omega
              rw [e24, e16, e8, hsp'] at hm
              dsimp only [fySig]
              have h24 : a.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
              refine Satisfies.mono ?_ hm
              refine Entails.trans ?_ (Entails.trans
                (fin_entF (v0 := t.regs.r12.toBitVec) (v1 := t.regs.rbp.toBitVec) (v2 := t.regs.rbx.toBitVec)
                  (v3 := ra.toBitVec) (K := KCells T.V a.S a.B x2) (W := KnotWords a.S a.lim φ2 false)
                  (I := IbRoom a.S a.rb top a.rl ∗ memRegion a.rt (top.toNat - a.rt.toNat)) (R := R)
                  hX htm haM h24) ?_)
              · xent
              · simp only [XF]
                xent

/-- **The outside arm**: `r_out`. -/
theorem outArm : OutArm T := fun hk mode nB nF nI L hfl hef hft hil a R ra t tm =>
  r_out T hk mode nB nF nI L hfl hef hft hil a R ra t tm

theorem ib_class_former_ty_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_former_ty k)
    (mode : ConLeche.CheckMode) (nB nF nI : Nat) (L : EnvLink T.V) (hfl : FoundLive T.V)
    (hmb : (mkBVarK T nB).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty") :=
  ib_class_former_ty_meets_of_out T (outArm T) hk mode nB nF nI L hfl hmb hef hft hil

end ConLecheX86.F2.Prove.F11.G4T.FormerTy
