import ConLecheX86.F2.Prove.F11.G4.P7RuleCheck
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code)

namespace ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

/-- A pure fact in front of the memory goes to the context. -/
theorem wpS_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := hm
  exact h hφ m ⟨hh, hp, hk⟩

omit [XHost] in
/-- A pure fact of a callee's out, in front of the call's memory. -/
theorem iat_pull {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (xc P : SepProp)
    (r : BitVec 64) (F : SepProp) (ψ : Prop) :
    IAt T y x φ rt (xc ∗ (⌜ψ⌝ ∗ P)) r F = ⌜ψ⌝ ∗ IAt T y x φ rt (xc ∗ P) r F := by
  simp only [IAt, sepConj_assoc, sepConj_pure_left_comm]

omit [XHost] in
/-- `testq %rax, %rax` not zero against an answer `0`. -/
theorem rax0_absurd {r : BitVec 64} (h : r.toNat = 0) (hb : (r == 0#64) = false) : False := by
  have e : r = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  simp [e] at hb

omit [XHost] in
/-- The model's free-variable test at a node whose `F_FVAR` bit is clear. -/
theorem hff_false {σ : RState} {img : StoreImg2} (hok : StoreImgOK2 σ.store img) {e : Handle} {v : NodeE}
    (hv : σ.store.viewE? e = some v) (hb : img.us.getD e 0#32 &&& 256#32 = 0#32) :
    @hasFvarFast RState T.I coreWalkFuel e σ = .ok (false, σ) := by
  letI := T.I
  have := ConLecheX86.F2.Prove.F11.StreamClosed.hasFvarFast_run (σ := RState) (s := σ) (e := e) (by rw [T.store_eq, hv]; rfl) coreWalkFuel
  rw [T.store_eq, ConLecheX86.F2.Prove.F11.StreamClosed.nofv_of_bit hok hv hb] at this
  exact this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_fv {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hA : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hI : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hS : (ConLecheX86.F2.Prove.F11.G4.stripLamsIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_lams"))
    (a : IArgs T RcA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T mode nd a R ra t).Region ((rcC T mode nd).Outcome 0 a R ra t) (.fv g) := by
  obtain ⟨σg, xg, φg, rtg, cg, Og⟩ := g
  xenter hk
  obtain ⟨⟨htsp, hbx, h12, h13, h14, h15, hdf, hkept, hS', hB', ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbp, hc, hax, hσ,
    hrt0, hO, hlbf, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hpre
  subst hσ hrt0 hO
  obtain ⟨-, -, ⟨-, -, -, -, -, hcl, hlps, hlive, hp32, hdec⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hcr, hRa⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 64) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hS1 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS'
  have hB1 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB'
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlive
  have hok := hrep.1
  obtain ⟨-, -, hg32⟩ := ConLecheX86.F2.Prove.F11.StreamClosed.live_bounds hok hw
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  obtain ⟨hsr, -⟩ := harea.guard (slack := 56) (by lia)
  have hsr' : RdOK s.regs.rsp.toBitVec 64 := by
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr
  obtain ⟨c0, c1, hcv⟩ : ∃ c0 c1, a.a.cvw = [c0, c1] := by
    match a.a.cvw, hcl with
    | [c0, c1], _ => exact ⟨c0, c1, rfl⟩
  have hlps' : LpsIn a.a.R c1 a.a.cvR.lps := by rw [hcv] at hlps; exact hlps
  have hcr2 : RdOK s.regs.rbp.toBitVec 16 := by rw [hbp]; have h := hcr; rw [hcv] at h; exact h
  unfold CM at hmem ⊢
  rw [show (a.a.cvA ↦₆₄ᵣ* a.a.cvw) = ((s.regs.rbp.toBitVec ↦₆₄ᵣ c0) ∗
      ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ᵣ c1) ∗ emp) by rw [hbp, hcv]; rfl] at hmem ⊢
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))
  rename_i hb0
  rw [hax] at hb0
  try rw [sw32_64] at hb0
  have hB := hff_false T hok hw hb0
  xcallK hA with (⟨a.S, a.B, a.fe, xg, a.σ, φg, false, a.lo, a.lim,
      ⟨a.a.R, c1, a.a.cvR.lps, a.a.gen⟩⟩ : KArgs T.V LpsE) (frame := F1)
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => exact hS1
  case h15 => exact hB1
  case hregs =>
    refine ⟨?_, ?_, hlive, hlps', hdec⟩
    · simp [callEntry, Reg64s.get64, Reg64s.set64]
    · simp [callEntry, Reg64s.get64, Reg64s.set64]
      show s.regs.rbx.toBitVec.toNat % 4294967296 % 18446744073709551616 = a.a.gen
      rw [hbx, Nat.mod_eq_of_lt hg32, Nat.mod_eq_of_lt (by lia)]
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => exact hRa
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact pend_any hm' (by xent)
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    · xend
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))
    rename_i hb1
    have hv1 := resB_true hres1 hb1
    subst hv1
    have hC1 : @allLevelParamsDefined RState T.I a.a.cvR.levelParams a.a.gen a.σ = .ok (true, σ1) := hm1
    have hlive1 : LiveE σ1.store a.a.gen := hlive.ext hext1
    xcallK hC with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, (⟨a.a.gen⟩ : E1)⟩ : KArgs T.V E1) (frame := F2)
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => exact hS1
    case h15 => exact hB1
    case hregs =>
      refine ⟨?_, hlive1⟩
      simp [callEntry, Reg64s.get64, Reg64s.set64]
      show s.regs.rbx.toBitVec.toNat % 4294967296 % 18446744073709551616 = a.a.gen
      rw [hbx, Nat.mod_eq_of_lt hg32, Nat.mod_eq_of_lt (by lia)]
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact pend_any hm' (by xent)
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      ·
        xcut (.unres ⟨σ2, x2, φ2, a.rt, cg, emp⟩)
        · refine ⟨⟨?_, hbx, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS', hB', ⟨s0, hs0, hargs, hacc⟩,
            hal⟩, hlive1.ext hext2, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (hgeo1.trans hgeo2)),
            hka.of_geom (hgeo1.trans hgeo2), hext.trans (hext1.trans hext2),
            Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)), Nat.le_refl _, hroom⟩
          exact htsp
        · show m ⊨ CM T a R ra t _ cg x2 φ2 a.rt emp
          unfold CM
          rw [hcv, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, ← hbp]
          xsep hm
      have hv2 := resB_true hres2 (by assumption)
      subst hv2
      have hD1 : @constsResolveFFastF2 RState T.I a.fe a.a.gen σ1 = .ok (true, σ2) := hm2
      have hlive2 : LiveE σ2.store a.a.gen := hlive1.ext hext2
      have hrbx : s.regs.rbx.toBitVec.toNat % 4294967296 % 18446744073709551616 = a.a.gen := by
        rw [hbx, Nat.mod_eq_of_lt hg32, Nat.mod_eq_of_lt (by lia)]
      xcallK hI with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, (⟨a.a.gen, false, 0⟩ : HFD)⟩ :
          KArgs T.V HFD) (frame := F3)
      case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
      case h14 => exact hS1
      case h15 => exact hB1
      case hregs =>
        refine ⟨?_, ?_, ?_, hlive2⟩
        · simp [callEntry, Reg64s.get64, Reg64s.set64]; exact hrbx
        · simp [callEntry, Reg64s.get64, Reg64s.set64]
        · simp [callEntry, Reg64s.get64, Reg64s.set64]
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
      case hlo => exact hlim
      case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka.of_geom (hgeo1.trans hgeo2)
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact pend_any hm' (by xent)
      case hret =>
        intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hI1 : @inferTypeCore RState T.I mode a.fe checkFuel 0 a.a.gen σ2 = .ok (v3, σ3) := by
          show T.I.infer a.fe 0 a.a.gen σ2 = _
          rw [T.infer_eq]; exact hm3
        have hlive3 : LiveE σ3.store a.a.gen := hlive2.ext hext3
        have hka3 := hka.of_geom ((hgeo1.trans hgeo2).trans hgeo3)
        xrun hk
        xcallI hS with (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, a.rt, a.rl, (⟨a.a.n, a.a.gen⟩ : SlA)⟩ :
            IArgs T SlA) (frame := F4)
        case hmem => simp only [IAt]; xent
        case h14 => exact hS1
        case h15 => exact hB1
        case hregs =>
          refine ⟨?_, ?_, hlive3⟩
          · simp [callEntry, Reg64s.get64, Reg64s.set64]; exact hc
          · simp [callEntry, Reg64s.get64, Reg64s.set64]; exact hrbx
        case hrep => exact hrep3
        case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt)))
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hroom => exact hroom
        case hacc => exact hka3
        case hracc => exact hra
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact pend_any hm' (by xent)
        case hret =>
          intro s4 v4 σ4 x4 φ4 rt4 hm4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
          rcases v4 with _ | ⟨rbs, body⟩
          · simp only [IAt]
            xrun hk
            · xend
              exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))
            exact (rax0_absurd hres4 (by assumption)).elim
          · have hS4 : @stripLams RState T.I a.a.n a.a.gen σ3 = .ok (some (rbs, body), σ4) := hm4
            obtain ⟨-, -, hdl⟩ := hres4
            dsimp only
            rw [iat_pull]
            apply wpS_front; intro hlen
            rw [RoomWith, iat_pull]
            apply wpS_front; intro hLL
            try simp only [show ∀ S, (afterCall S s4).noMem.regs.rdx = s4.regs.rdx from fun _ => rfl] at hLL ⊢
            simp only [IAt]
            xrun hk
            · xend
              exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))
            have hcg : BitVec.ofNat 64 (a.a.n - 0) = cg := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat, Nat.sub_zero, ← hc]; exact Nat.mod_eq_of_lt cg.isLt
            have hL2 : s4.regs.rdx.toBitVec.toNat + 4 * a.a.n ≤ rt4.toNat := by
              have := hLL.2; rw [hlen] at this; exact this
            xcut (.dloop ⟨0, σ4, x4, φ4, rt4, σ4, rbs, s4.regs.rdx.toBitVec⟩)
            · refine ⟨⟨?_, hbx, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS', hB',
                ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, Nat.zero_le _, hlen, hLL.1, hL2,
                fun s5 h => rc_run hlbf hB hC1 hD1 hI1 hS4 h, ConLecheX86.F2.Prove.F11.G4.P7.AllDone.zero T.I a.fe a.a.pushed rbs σ4, hdl,
                hrep4, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T ((hgeo1.trans hgeo2).trans hgeo3))) hgeo4,
                hka4, hext.trans (hext1.trans (hext2.trans (hext3.trans hext4))),
                Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans (hext2.trans (hext3.trans hext4))) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans (hext3.trans hext4)) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans hext4) hext2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk)))), hrt4, hroom4⟩
              · exact htsp
              · simp
            · show m ⊨ CM T a R ra t _ _ x4 φ4 rt4 _
              unfold CM
              rw [hcg, hcv, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, ← hbp]
              rw [hlen] at hm
              xsep hm
            case meas => have := cg.isLt; lia

/-- A pure precondition weakened before stepping. -/
theorem wpS_weaken {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => h m (Satisfies.mono he hm)

omit [XHost] in
/-- The room below the domains, the domains and the room above them are the room again. -/
theorem room_back [XHost] {A L r : BitVec 64} {vs : List (BitVec 32)} {n : Nat} (hn : vs.length = n)
    (h1 : A.toNat ≤ L.toNat) (h2 : L.toNat + 4 * n ≤ r.toNat) :
    memRegion A (L.toNat - A.toNat) ∗ IbList L vs ∗
      memRegion (L + BitVec.ofNat 64 (4 * n)) (r.toNat - (L.toNat + 4 * n)) ⊢ memRegion A (r.toNat - A.toNat) := by
  subst hn
  have hr := r.isLt
  refine entails_trans (sepConj_mono_right (sepConj_mono_left
    (ConLecheX86.F2.Prove.F11.G2.IdxSorts.ibList_memRegion L vs (by lia)))) ?_
  rw [ConLecheX86.F2.Prove.F11.G2.IdxSorts.memRegion_join L (4 * vs.length) _ (L + BitVec.ofNat 64 (4 * vs.length)) rfl (by lia)]
  rw [ConLecheX86.F2.Prove.F11.G2.IdxSorts.memRegion_join A (L.toNat - A.toNat) _ L ?_ (by lia)]
  · rw [show L.toNat - A.toNat + (4 * vs.length + (r.toNat - (L.toNat + 4 * vs.length))) = r.toNat - A.toNat by
      lia]
    exact fun _ h => h
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := A.isLt
    lia

omit [XHost] in
/-- The `i`-th domain's cell of the W_IB list at `L`, between the ones before and after it. -/
theorem ibList_at [XHost] (L : BitVec 64) (rbs : List Handle) (i : Nat) (hi : i < rbs.length) :
    IbList L (rbs.map (BitVec.ofNat 32)) =
      IbList L ((rbs.map (BitVec.ofNat 32)).take i) ∗
        (((L + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 rbs[i]) ∗
          IbList (L + BitVec.ofNat 64 (4 * i) + 4#64) ((rbs.drop (i + 1)).map (BitVec.ofNat 32))) := by
  rw [ConLecheX86.F2.Prove.F11.G2.IdxSorts.ibList_split L rbs i (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi, List.map_cons]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_dloop {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hC : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hM : (ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (a : IArgs T RcA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T) :
    (cuts T mode nd a R ra t).Region ((rcC T mode nd).Outcome 0 a R ra t) (.dloop g) := by
  obtain ⟨i, σi, xi, φi, rti, σ4, rbs, L⟩ := g
  xenter hk
  obtain ⟨⟨htsp, hbx, h12, h13, h14, h15, hdf, hkept, hS', hB', ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbp, hin, hlen, hL1,
    hL2, hall, hdone, hlv, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hpre
  obtain ⟨-, -, ⟨-, hsi, -, -, -, -, -, hlive, hp32, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 64) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  have hsr' : RdOK s.regs.rsp.toBitVec 64 := by
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr
  have hsw' : WrOK s.regs.rsp.toBitVec 64 := by
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsw
  have hn64 : a.a.n < 2 ^ 64 := by rw [← hsi]; exact BitVec.isLt _
  have hvl : (rbs.map (BitVec.ofNat 32)).length = a.a.n := by rw [List.length_map, hlen]
  dsimp only at hbp hin hlen hL1 hL2 hall hdone hlv hrep hgeo hka hext hφ hext_pk hrt hroom hmem ⊢
  unfold CM at hmem ⊢
  rcases Nat.lt_or_ge i a.a.n with hlt | hge
  · have hi : i < rbs.length := by lia
    have hlvi : LiveE σi.store rbs[i] := hlv _ (List.getElem_mem hi)
    obtain ⟨wi, hwi⟩ := Option.isSome_iff_exists.mp hlvi
    obtain ⟨-, -, hb32i⟩ := ConLecheX86.F2.Prove.F11.StreamClosed.live_bounds hrep.1 hwi
    have hrd : RdOK s.regs.rbp.toBitVec 4 := by
      rw [hbp]
      refine RdOK.within (RdOK.of_wr hra.2.2.2) ?_
      have := hroom.le2; have := a.rt.isLt; have := L.isLt; have := rti.isLt; have := a.rl.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hS1 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS'
    have hB1 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB'
    rw [ibList_at L rbs i hi, ← hbp] at hmem ⊢
    xrun hk
    rotate_left
    · exfalso
      have hz : BitVec.ofNat 64 (a.a.n - i) = 0#64 := by assumption
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      lia
    xcallK hC with (⟨a.S, a.B, a.fe, xi, σi, φi, false, a.lo, a.lim, (⟨rbs[i]⟩ : E1)⟩ : KArgs T.V E1) (frame := F1)
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => exact hS1
    case h15 => exact hB1
    case hregs =>
      refine ⟨?_, hlvi⟩
      simp [callEntry, Reg64s.get64, Reg64s.set64]
      rw [Nat.mod_eq_of_lt hb32i, Nat.mod_eq_of_lt (Nat.lt_trans hb32i (by decide))]
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact pend_any hm' (by xent)
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hlvi1 : LiveE σ1.store rbs[i] := hlvi.ext hext1
      xrun hk
      · xcut (.unres ⟨σ1, x1, φ1, rti, BitVec.ofNat 64 (a.a.n - i),
          memRegion a.rt (L.toNat - a.rt.toNat) ∗ (IbList L ((rbs.map (BitVec.ofNat 32)).take i) ∗
            ((s.regs.rbp.toBitVec ↦₃₂ BitVec.ofNat 32 rbs[i]) ∗
              IbList (s.regs.rbp.toBitVec + 4#64) ((rbs.drop (i + 1)).map (BitVec.ofNat 32)))) ∗
            memRegion (L + BitVec.ofNat 64 (4 * a.a.n)) (rti.toNat - (L.toNat + 4 * a.a.n))⟩)
        · refine ⟨⟨?_, hbx, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS', hB', ⟨s0, hs0, hargs, hacc⟩,
            hal⟩, hlive.ext (hext.trans hext1), hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1),
            hka.of_geom hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom⟩
          exact htsp
        · show m ⊨ CM T a R ra t _ _ x1 φ1 rti _
          unfold CM
          xsep hm
        case meas => lia
      have hv1 := resB_true hres1 (by assumption)
      subst hv1
      have hD : @constsResolveFFastF2 RState T.I a.fe rbs[i] σi = .ok (true, σ1) := hm1
      xcallI hM with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rti, a.rl,
          (⟨a.a.pL, a.a.pushed, rbs[i]⟩ : MaA)⟩ : IArgs T MaA) (frame := F2)
      case hmem => simp only [IAt]; xent
      case h14 => exact hS1
      case h15 => exact hB1
      case hregs =>
        refine ⟨?_, ?_, ?_, hlvi1, hp32⟩
        · simp [callEntry, Reg64s.get64, Reg64s.set64]; exact h12
        · simp [callEntry, Reg64s.get64, Reg64s.set64]; exact h13
        · simp [callEntry, Reg64s.get64, Reg64s.set64]
          rw [Nat.mod_eq_of_lt hb32i, Nat.mod_eq_of_lt (Nat.lt_trans hb32i (by decide))]
      case hrep => exact hrep1
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom
      case hacc => exact hka.of_geom hgeo1
      case hracc => exact hra.mono hrt hroom.le2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact pend_any hm' (by xent)
      case hret =>
        intro s2 v2 σ2 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        simp only [IAt]
        xrun hk
        · xcut (.unres ⟨σ2, x2, φ2, rt2, BitVec.ofNat 64 (a.a.n - i),
            (memRegion a.rt (L.toNat - a.rt.toNat) ∗ (IbList L ((rbs.map (BitVec.ofNat 32)).take i) ∗
              ((s.regs.rbp.toBitVec ↦₃₂ BitVec.ofNat 32 rbs[i]) ∗
                IbList (s.regs.rbp.toBitVec + 4#64) ((rbs.drop (i + 1)).map (BitVec.ofNat 32)))) ∗
              memRegion (L + BitVec.ofNat 64 (4 * a.a.n)) (rti.toNat - (L.toNat + 4 * a.a.n))) ∗
            memRegion rti (rt2.toNat - rti.toNat)⟩)
          · refine ⟨⟨?_, hbx, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS', hB',
              ⟨s0, hs0, hargs, hacc⟩, hal⟩, hlive.ext (hext.trans (hext1.trans hext2)), hrep2,
              ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)) hgeo2, hka2,
              hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)), Nat.le_trans hrt hrt2, hroom2⟩
            exact htsp
          · show m ⊨ CM T a R ra t _ _ x2 φ2 rt2 _
            unfold CM
            xsep hm
          case meas => lia
        have hv2 := resB_false hres2 (by assumption)
        subst hv2
        have hMn : @mentionsAnyConst RState T.I a.a.pushed rbs[i] σ1 = .ok (false, σ2) := hm2
        have hc1 : BitVec.ofNat 64 (a.a.n - (i + 1)) = BitVec.ofNat 64 (a.a.n - i) - 1#64 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          lia
        have hrt2' : rti.toNat ≤ rt2.toNat := hrt2
        have hsplit : rt2.toNat - (L.toNat + 4 * a.a.n) =
            (rti.toNat - (L.toNat + 4 * a.a.n)) + (rt2.toNat - rti.toNat) := by lia
        have hjb : rti = L + BitVec.ofNat 64 (4 * a.a.n) + BitVec.ofNat 64 (rti.toNat - (L.toNat + 4 * a.a.n)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have := rti.isLt; have := L.isLt
          lia
        xcut (.dloop ⟨i + 1, σ2, x2, φ2, rt2, σ4, rbs, L⟩)
        · refine ⟨⟨?_, hbx, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS', hB',
            ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, hlt, hlen, hL1, ?_, hall,
            ConLecheX86.F2.Prove.F11.G4.P7.AllDone.step hi hdone (domOk_true hD hMn), fun d hd => (hlv d hd).ext (hext1.trans hext2), hrep2,
            ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)) hgeo2, hka2,
            hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)), Nat.le_trans hrt hrt2, hroom2⟩
          · exact htsp
          · first
              | (rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
              | (show s.regs.rbp.toBitVec + 4#64 = _; rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          · lia
        · show m ⊨ CM T a R ra t _ _ x2 φ2 rt2 _
          unfold CM
          rw [hc1, ibList_at L rbs i hi, ← hbp, hsplit,
            ← ConLecheX86.F2.Prove.F11.G2.IdxSorts.memRegion_join (L + BitVec.ofNat 64 (4 * a.a.n)) _ _ rti hjb (by have := rt2.isLt; lia)]
          xsep hm
        case meas => lia
  · have hi : i = a.a.n := by lia
    subst hi
    refine wpS_weaken (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (room_back hvl hL1 hL2)))))))))))))) ?_
    xrun hk
    rotate_left
    · xend
      have hdl : AllDone T.I a.fe a.a.pushed rbs σ4 rbs.length σi := by rw [hlen]; exact hdone
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () σi xi φi rti ?_ (by first | rfl | exact hdf | assumption)
        ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨hall σi (ConLecheX86.F2.Prove.F11.G4.P7.AllDone.last hdl), trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
      · first
          | (show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64; rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          | (rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      · rw [frame7 (lo := a.lo) (r := t.regs.rsp.toBitVec) (by lia), htsp]
        have f56 : s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have f48 : s.regs.rsp.toBitVec + 56#64 - 48#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have f40 : s.regs.rsp.toBitVec + 56#64 - 40#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have f32 : s.regs.rsp.toBitVec + 56#64 - 32#64 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have f24 : s.regs.rsp.toBitVec + 56#64 - 24#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have f16 : s.regs.rsp.toBitVec + 56#64 - 16#64 = s.regs.rsp.toBitVec + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have f8 : s.regs.rsp.toBitVec + 56#64 - 8#64 = s.regs.rsp.toBitVec + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [f56, f48, f40, f32, f24, f16, f8]
        simp only [rcSig]
        have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
        xsep hm'
    exfalso
    have hnz : (BitVec.ofNat 64 (a.a.n - a.a.n) == 0#64) = false := by assumption
    simp at hnz

end ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck
