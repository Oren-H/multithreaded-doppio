import ConLecheX86.F2.Prove.F7.FnzRet
import ConLecheX86.F2.Prove.F7.FamilyNeverZero
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F7.FnzWalk
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FnzWalk
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any)
open_if_ns ConLecheX86.Prove.F7.FnzWalk
open ConLecheX86.Prove.F7.FnzBase (CRest crec_cells)
open ConLecheX86.F2.Prove.F7.FnzBase (crec_where)
open ConLecheX86.Prove.F7.FnzFrame (sub40_toNat t_of_s40)
open ConLecheX86.F2.Prove.F7.FnzFrame (frame_rel40D FrameSD)
open ConLecheX86.F2.Prove.F7.FamilyNeverZero (outX_end_of)
open ConLecheX86.F2.Prove.F7.FormerNeverZero (cuts outcomeCL modelFNZ ret_out40)

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **The WALK arm** of `former_never_zero`: `inst_lparams`, `former_sort_loop`, `lvl_zeroness`, the answer and
the return. -/
theorem r_walk {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerNeverZero.code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (_hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hfsl : (formerSortLoopC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (hilp : (instLPK W nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (R : SepProp) (ra : Int64) (t : MachineData)
    (r : Handle) (v : NodeE) :
    (cuts W K n x R ra t).Region ((formerNeverZeroC W K n).Outcome 0 x R ra t) (.walk r v) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, hcx,
    ⟨q0, hdi, hr8, hks⟩, hsi, hdx, hvsh, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt,
    hpi, hvw, hnfa, hnso, hrep, hacc, hxi, hxacc, hvacc, hdecs⟩ := hpre
  have hb := t_of_s40 hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40_toNat ht40
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have h15' : s.regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [h15]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 48) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlo1; lia
  have hneedM : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlo1; lia
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec :=
    harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  obtain ⟨base, ws, lim, o, Rest, hC, hbase, hcrec, hlimw, hEC, hwrB, hgeoB⟩ :=
    crec_where hrep.2.2.1.1 hacc.2.2.1 hxi.1 x.S
  have ho6 := hcrec.1
  have hrC : RdOK s.regs.rbx.toBitVec 32 := by
    rw [hbx, hC]; exact (RdOK.of_wr hwrB).sub (8 * o) 32 (by lia)
  have hCe : base + BitVec.ofNat 64 (8 * o) = s.regs.rbx.toBitVec := by rw [← hC, ← hbx]
  have hEnv : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env =
      (((s.regs.rbx.toBitVec ↦₆₄ ws.getD o 0#64) ∗
        ((s.regs.rbx.toBitVec + 8#64) ↦₆₄ ws.getD (o + 1) 0#64) ∗
        ((s.regs.rbx.toBitVec + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗
        ((s.regs.rbx.toBitVec + 24#64) ↦₆₄ ws.getD (o + 3) 0#64) ∗ CRest base ws o) ∗ Rest) := by
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hEC,
      crec_cells base ws o (by lia), hCe]
  have hty : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64))).toNat = x.a.cvT.type :=
    FnzFrame.crec_type hcrec rfl
  have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64))).toNat = x.a.caps.nparams :=
    FnzFrame.crec_nparams hcrec rfl
  have hni : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> 32))).toNat =
      x.a.caps.nIdx := FnzFrame.crec_nidx hcrec rfl
  have hnp32 : x.a.caps.nparams < 2 ^ 32 := by
    rw [← hnp, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
  have hni32 : x.a.caps.nIdx < 2 ^ 32 := by
    rw [← hni, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
  have hsum : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64 >>> 32)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 3) 0#64))).toNat
      = x.a.caps.nparams + x.a.caps.nIdx := by
    rw [BitVec.toNat_add, hnp, hni]; lia
  obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hvacc
  have hdecT : (x.σ.store.decodeE x.a.cvT.type).isSome :=
    ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hvt
  have hm0 : formerResSortH x.a.cvT.type x.σ = .ok (none, x.σ) := formerResSort_other hpi hvw hnso
  refine wpS_ent (P' := FrameSD ra t x.a.D s.regs.rsp.toBitVec ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel40D hb, ← hsp]
    exact fun _ h => h
  simp only [FrameSD, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [hEnv]
  simp only [hS, hB]
  xrun hk
  xcallKX hilp with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ x.φ
    (⟨KLoc.env x.a.base (2 * q0 + 1), x.a.vs, x.a.cvT.lps, x.a.usL, x.a.cvT.type⟩ : ILA))
    (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
      KLoc.cells]
    rw [hEnv]
    simp only [hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨⟨?_, ?_, hdx, hty, ?_⟩, hdecT⟩
    · exact hdi
    · show s.regs.rsi.toBitVec = KLoc.addr s.regs.r15.toBitVec x.a.vs
      rw [h15']; exact hsi
    · exact fun w hw => hdecs w (List.mem_of_mem_take hw)
  case hxi => exact ⟨hks, hvsh⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => exact hneedM
  case hacc => exact hacc
  case hxacc => exact ⟨trivial, hxacc⟩
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (outX_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 ty σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hax1 : s1.regs.rax.toBitVec.toNat = ty := hres1.1
    have hlty1 : LiveE σ1.store ty := hres1.2
    have hty32 : ty < 2 ^ 32 := hlty1.lt32 hrep1.1.wf
    have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := hacc.of_geom hgeo1
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, ILA.xcells,
      KLoc.cells]
    rw [hgeo1.2.2.1, hEnv]
    simp only [hS, hB]
    xrun hk
    xcallK hfsl with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1
      (⟨ty, x.a.caps.nparams + x.a.caps.nIdx, x.a.D.toNat⟩ : HND)) (frame := F2)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [hgeo1.2.2.1, hEnv]
      simp only [hS, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨zext32 hax1 hty32, hsum, rfl, hlty1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 hφn
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hlo
    case hneed => exact hneed0
    case hacc => exact hacc1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (outX_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 ov σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hacc2 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x2 := hacc1.of_geom hgeo2
      have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hgeo1.trans hgeo2
      have hX2 : x.σ.store.Ext σ2.store := hext1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
      have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ1
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [hG2.2.2.1, hEnv]
      simp only [hS, hB]
      xrun hk
      ·
        have hz0 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
        obtain ⟨sh, rfl⟩ : ∃ sh, ov = some sh := by
          cases ov with
          | none =>
            exfalso
            have hax0 : s2.regs.rax.toBitVec.toNat = 0 := hres2
            have e : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_setWidth, hax0]
              rfl
            rw [e] at hz0
            exact absurd hz0 (by decide)
          | some sh => exact ⟨sh, rfl⟩
        have hax2 : s2.regs.rax.toBitVec.toNat = sh := hres2.1
        have hdl : (σ2.store.decodeL sh).isSome := hres2.2
        obtain ⟨l, hdecl⟩ := Option.isSome_iff_exists.mp hdl
        obtain ⟨hsh1, hsh32⟩ := decL_bounds hrep2.1.wf hdl
        refine F2.Prove.F7.wpS_callZeroness (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F3) (by xtgt) hz
          x x2 σ2 φ2 x.a.vs.cells sh l ?zmem ?z14 ?z15 ?zrdi hdecl hrep2.1 hlo hacc2 harea8 hlo8
          hal0 rfl ?zret ?zend
        case zmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
            KLoc.cells]
          rw [hG2.2.2.1, hEnv]
          simp only [hS, hB]
          xent
        case z14 => exact hS.symm
        case z15 => exact hB.symm
        case zrdi =>
          have e : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = sh :=
            zext32 hax2 hsh32
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat % 2 ^ 32 = sh
          rw [e, Nat.mod_eq_of_lt hsh32]
        case zend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (outX_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept
            (end_any hm' (by xent))))
        case zret =>
          intro s3 hres3
          have hr3 : s3.regs.rax.toBitVec =
              BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass l) := hres3
          simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [hG2.2.2.1, hEnv]
          simp only [hS, hB]
          xrun hk
          ·
            have hnz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
            have hnev : (ConLeche.Level.zeronessOf l).isNever = false := by
              cases hbb : (ConLeche.Level.zeronessOf l).isNever with
              | false => rfl
              | true =>
                exfalso
                have e : BitVec.setWidth 32 (BitVec.ofNat 64
                    (ConLecheX86.Prove.Lvl.Zeroness.zclass l)) = 0#32 :=
                  (low32_zclass_eq_zero_iff l).mpr hbb
                rw [hr3, e] at hnz
                exact absurd hnz (by decide)
            have hmod3 : modelFNZ K n x.a x.fe x.e x.σ = Except.ok (false, σ2) := by
              have h : modelFNZ K n x.a x.fe x.e x.σ
                  = Except.ok ((ConLeche.Level.zeronessOf l).isNever, σ2) :=
                m_walk_arm_some hm0 hm1 hm2 hdecl
              rw [hnev] at h
              exact h
            xend
            refine ret_out40 W K false σ2 x2 φ2 hb hlo1 rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
              ⟨hmod3, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm ?_
            simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KLoc.cells]
            rw [hG2.2.2.1, hEnv]
            simp only [hS, hB]
            xent
          ·
            have hnz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
            have hnev : (ConLeche.Level.zeronessOf l).isNever = true := by
              refine (low32_zclass_eq_zero_iff l).mp ?_
              rw [← hr3]
              exact hnz
            have hmod3 : modelFNZ K n x.a x.fe x.e x.σ = Except.ok (true, σ2) := by
              have h : modelFNZ K n x.a x.fe x.e x.σ
                  = Except.ok ((ConLeche.Level.zeronessOf l).isNever, σ2) :=
                m_walk_arm_some hm0 hm1 hm2 hdecl
              rw [hnev] at h
              exact h
            xend
            refine ret_out40 W K true σ2 x2 φ2 hb hlo1 rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
              ⟨hmod3, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm ?_
            simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KLoc.cells]
            rw [hG2.2.2.1, hEnv]
            simp only [hS, hB]
            xent
      ·
        have hz0 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
        have hnone : ov = none := by
          cases ov with
          | none => rfl
          | some hh =>
            exfalso
            have hax2 : s2.regs.rax.toBitVec.toNat = hh := hres2.1
            obtain ⟨hp1, hp2⟩ := decL_bounds hrep2.1.wf hres2.2
            have hh0 : hh % 2 ^ 32 = 0 := by
              have hc := congrArg BitVec.toNat hz0
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hax2, Nat.zero_mod] at hc
              exact hc
            rw [Nat.mod_eq_of_lt hp2] at hh0
            rw [hh0] at hp1
            exact Nat.not_succ_le_zero 0 hp1
        subst hnone
        xend
        refine ret_out40 W K false σ2 x2 φ2 hb hlo1 rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨m_walk_arm_none hm0 hm1 hm2, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm ?_
        simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KLoc.cells]
        rw [hG2.2.2.1, hEnv]
        simp only [hS, hB]
        xent

end Proof

end ConLecheX86.F2.Prove.F7.FnzWalk
