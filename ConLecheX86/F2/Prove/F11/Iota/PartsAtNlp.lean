import ConLecheX86.F2.Prove.F11.Iota.PartsAtNlpLemmas
import ConLecheX86.F2.Prove.F11.Iota.PartsAtSpineLen
import ConLecheX86.Prove.F7.ReduceProj
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveLs u32s ILA KsLoc)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

variable [XHost] (T : TierI) (L : EnvLink T.V)

theorem crec_cells2 [XHost] {st : Store} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (S : BitVec 64) (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (w0 w2 : BitVec 64) (Rest : SepProp),
      EnvCells S e = (rax ↦₆₄ w0) ∗ ((rax + 16#64) ↦₆₄ w2) ∗ Rest ∧
      w0.toNat % 256 = ConLecheX86.Prove.Env.ckOf c ∧ ConLecheX86.Prove.Store.fld w2 0 32 = c.cv.type ∧ RdOK rax 8 ∧ RdOK (rax + 16#64) 8 := by
  obtain ⟨o, ⟨h1, -, hc⟩ | ⟨h1, -, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have hg := hr.eb_geom
    obtain ⟨Rest, hR⟩ := ConLecheX86.Prove.F7.ReduceProj.crec_words e.eb rax e.ews o (by lia) h1
    have hk := hc.kind
    unfold ConLecheX86.Prove.Env.kindOf ConLecheX86.Prove.Store.fld at hk
    have hsub : (rax - e.eb).toNat = 8 * o := by
      rw [show rax - e.eb = BitVec.ofNat 64 (8 * o) by rw [h1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
    have hsub2 : (rax + 16#64 - e.eb).toNat = 8 * o + 16 := by
      rw [h1, show e.eb + BitVec.ofNat 64 (8 * o) + 16#64 - e.eb = BitVec.ofNat 64 (8 * o + 16) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        BitVec.toNat_ofNat]; lia
    refine ⟨_, _, (((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)) ∗ Rest ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_,
      by simpa using hk, hc.2.2.2.1, RdOK.within_wr ha.1 (by lia), RdOK.within_wr ha.1 (by lia)⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, hR, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have hg := hr.rb_geom
    obtain ⟨Rest, hR⟩ := ConLecheX86.Prove.F7.ReduceProj.crec_words e.rb rax e.rws o (by lia) h1
    have hk := hc.kind
    unfold ConLecheX86.Prove.Env.kindOf ConLecheX86.Prove.Store.fld at hk
    have hsub : (rax - e.rb).toNat = 8 * o := by
      rw [show rax - e.rb = BitVec.ofNat 64 (8 * o) by rw [h1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
    have hsub2 : (rax + 16#64 - e.rb).toNat = 8 * o + 16 := by
      rw [h1, show e.rb + BitVec.ofNat 64 (8 * o) + 16#64 - e.rb = BitVec.ofNat 64 (8 * o + 16) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        BitVec.toNat_ofNat]; lia
    refine ⟨_, _, (((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)) ∗ Rest ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_,
      by simpa using hk, hc.2.2.2.1, RdOK.within_wr ha.2.2.2 (by lia), RdOK.within_wr ha.2.2.2 (by lia)⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, hR, sepConj_assoc]
    ac_rfl

theorem kcells_crec16 (S B : BitVec 64) (x : KImg T.V) {fe : EnvV} {st : Store} {c : CInfoH} {rax rdx : BitVec 64}
    (hok : T.V.envOK fe st x.img x.env) (hacc : T.V.envAcc S B x.env) (h : CRecAt (L.img x.env) c rax rdx) :
    ∃ (w2 : BitVec 64) (Q : SepProp), KCells T.V S B x = ((rax + 16#64) ↦₆₄ w2) ∗ Q ∧
      ConLecheX86.Prove.Store.fld w2 0 32 = c.cv.type ∧ RdOK (rax + 16#64) 8 := by
  obtain ⟨w0, w2, Rest, hE, -, hty, -, hrd⟩ :=
    crec_cells2 S (L.ok _ _ _ _ hok) (L.acc _ _ _ hacc) h
  obtain ⟨HK, hHK⟩ : ∃ HK : SepProp, KCells T.V S B x = StoreCells2 B S x.img ∗ T.V.T.cells S x.tv ∗
      T.V.envCells S B x.env ∗ HK ∗ T.V.keptCells S B x.kept := ⟨_, rfl⟩
  refine ⟨w2, StoreCells2 B S x.img ∗ T.V.T.cells S x.tv ∗ ((rax ↦₆₄ w0) ∗ Rest) ∗ HK ∗ T.V.keptCells S B x.kept,
    ?_, hty, hrd⟩
  rw [hHK, L.cells S B x.env, hE]
  simp only [sepConj_assoc]
  ac_rfl

/-- `xcallKXa hc with y (frame := f)`: a call to a callee in the form `Leaf.xa (rmC ..) p`; the extra goal `?hxa` is the entry condition. -/
local syntax "xcallKXa " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXa $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_nlp {k : Nat} (hk : XInfixAt code k) (nd n0 n4 n5 n6 n7 n8 : Nat) (h0 : 112 + n0 ≤ nd)
    (h4 : 112 + n4 ≤ nd) (h5 : 112 + n5 ≤ nd) (h6 : 112 + n6 ≤ nd) (h7 : 112 + n7 ≤ nd) (h8 : 112 + n8 ≤ nd)
    (hal0 : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hil : (instLPXK T L n4).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hsp5 : (stripPisKW T n5).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hlf : (instLiftXK T L n6).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hsl : (spineLenK T n7).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T n8).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (lvls : Handle)
    (params vs : List Handle) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.nlp g lvls params vs) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hw4, hw6, hw5, hrun, hvs, hlive, hrax, hrdx,
    ⟨A, hA, hrdi⟩⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, ⟨⟨hcrec, -, -⟩, hpal⟩⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; lia
  have hw56 := rec_wr hra hrbx hrl 56 (by lia)
  have hw64 := rec_wr hra hrbx hrl 64 (by lia)
  have hw8 := rec_wr hra hrbx hrl 8 (by lia)
  have hw0' := rec_wr hra hrbx hrl 0 (by lia)
  have hw0 : WrOK s.regs.rbx.toBitVec 8 := by simpa using hw0'
  have hr48 := rec_rd hra hrbx hrl 48 (by lia)
  have hr40 := rec_rd hra hrbx hrl 40 (by lia)
  have hcrec' : CRecAt (L.img g.x.env) a.a.cij a.a.cj a.a.cb := by rw [henv]; exact hcrec
  obtain ⟨w2, Q, hKC, hty, hr16⟩ := kcells_crec16 T L a.S a.B g.x hrep.2.2.1 hka.2.2.1 hcrec'
  rw [← hr12] at hKC hr16
  have hlt : LiveE g.σ.store a.a.cij.cv.type := LiveE.ext hext hpal.1.1
  have hlv32 : lvls < 2 ^ 32 := by
    rcases hn : g.σ.store.node? lvls with _ | v
    · simp [ConLecheX86.Model.Store.viewLs?, hn] at hvs
    · exact (handle_bounds hrep.1.wf hn).2
  have hA' : Leaf.EnvListAt (L.img g.x.env) A (aLps T a) := by rw [henv]; exact hA
  delta FrameA FrameB RoomU
  rw [words9 hrbx.symm hwl, RecC, hKC]
  xrun hk
  xcallKXa hil with
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨aLps T a, lvls, vs, a.a.cij.cv.type, .env A⟩⟩ : KArgs T.V ILA)
    (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, ilpSig, hKC]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, hvs, hrdx, ?_, hlt⟩
    · exact hrdi
    · show s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 16#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * lvls + 16)
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrax]
      lia
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 w2)).toNat = a.a.cij.cv.type
      rw [← hty]
      simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld]
      lia
  case hxa => exact hA'
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + n4 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hgeo1' : KGeom T.V g.x x1 := hgeo1
    have hext1' : g.σ.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have hφ1' : φ1 ≤ g.φ := hφ1
    have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
    obtain ⟨hrax1, hlv1⟩ := hres1
    have hM1 : @instLPFastF2 RState T.I coreWalkFuel (aLps T a) lvls a.a.cij.cv.type g.σ = .ok (v1, σ1) :=
      instLPFast_ok T hvs hm1
    have hv32 : (v1 : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1'.1.wf2 hlv1
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    xcallKWa hsp5 with
      (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨aCnP T a, v1⟩⟩ : IArgs T SpA)
      (frame := F2)
    case hmem =>
      simp only [IAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hrax1
      refine ⟨?_, ?_, hlv1⟩
      · show (BitVec.ofNat 64 (aCnP T a)).toNat = aCnP T a
        simp only [BitVec.toNat_ofNat]
        lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
        simp only [BitVec.toNat_setWidth]
        rw [hr1, Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt (by lia)]
    case hrep => exact hrep1'
    case htop => exact Nat.le_trans (Nat.le_trans hφ1' hφ) hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + n5 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hw => trivial
    case hacc => exact hka.of_geom hgeo1'
    case hracc => exact roomAcc_mono hra (show a.rt.toNat ≤ g.rt.toNat by lia) hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      have hM2 : @stripPis RState T.I (aCnP T a) v1 σ1 = .ok (v2, σ2) := hm2
      have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
      have hgeo2' : IGeom T x1 x2 := hgeo2
      have hka2' : KAcc T.V a.S a.B x2 := hka2
      have hext2' : σ1.store.Ext σ2.store := hext2
      have hext2'_pk := hext2_pk
      have hφ2' : φ2 ≤ φ1 := hφ2
      have hrt2' : g.rt.toNat ≤ rt2.toNat := hrt2
      have hroom2' : IbRoomOK a.rb rt2 a.rl := hroom2
      have henv2' : x2.env = x1.env := henv2
      have hgeoA : IGeom T a.x x2 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1') hgeo2')
      have henvA : x2.env = a.x.env := henv2'.trans (hgeo1'.2.2.1.trans henv)
      have hextA : a.σ.store.Ext σ2.store := hext.trans (hext1'.trans hext2')
      have hextA_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1'.trans hext2') hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2' hext1'_pk hext2'_pk))
      have hφA : φ2 ≤ a.φ := Nat.le_trans hφ2' (Nat.le_trans hφ1' hφ)
      obtain ⟨s1', hc1, hc2⟩ := headRun_inv T hrun
      cases v2 with
      | none =>
        obtain ⟨hrax2, -⟩ := hres2
        have hM : @iotaPartsAtF2 RState T.I a.a.cij.cv (aCnP T a) (aMI T a) (aRP T a) a.a.rl a.σ = .ok (none, σ2) :=
          ipa_none0 T hc1 hc2 hM1 hM2
        simp only [IAt]
        simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
        refine wpS_pure_front' ?_
        intro hrte
        subst hrte
        xrun hk
        · xcut (.none ⟨σ2, x2, φ2, g.rt, g.w, g.q⟩)
          · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
              hal, hrep2', hgeoA, henvA, hka2', hextA, hφA, hextA_pk, hq1, hq2, hroom2', hwl, hcnP, hmI, hrP, hnF⟩, hM⟩
          · rw [hrbx] at hm
            simp only [ilpSig, emp_sepConj] at hm
            refine Satisfies.mono (SepProp.entails_trans ?_ (sepConj_mono (cells_parl_region T a.rt (g.w.getD 0 0#64)
              (g.w.getD 1 0#64) (g.w.getD 2 0#64) (g.w.getD 3 0#64) (g.w.getD 4 0#64) (g.w.getD 5 0#64)
              (g.w.getD 6 0#64) (g.w.getD 7 0#64) (g.w.getD 8 0#64) g params hq1) (SepProp.entails_refl _))) hm
            delta FrameA FrameB
            dsimp only
            xent
        · have hc : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
          exfalso
          have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hrax2
          rw [h0] at hc
          exact absurd hc (by decide)
      | some p =>
        obtain ⟨pd, b⟩ := p
        obtain ⟨hrax2, hlb, hlpd⟩ := hres2
        have hrax2' : s2.regs.rax.toBitVec.toNat = b := hrax2
        have hb1 : 1 ≤ b := (handle_bounds hrep2'.1.wf (LiveE.node hlb).choose_spec).1
        have hb32 : (b : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2'.1.wf2 hlb
        simp only [IAt]
        simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
        refine wpS_pure_front' ?_
        rintro ⟨hpdl, hrdx2, hrt2e⟩
        have hrdx2' : s2.regs.rdx.toBitVec = g.rt := hrdx2
        have hrt2e' : rt2.toNat = g.rt.toNat + round8 (4 * pd.length) := hrt2e
        simp only [ParL, LChunk]
        simp only [sepConj_assoc, sepConj_pure_left_comm]
        refine wpS_pure_front' ?_
        intro hrtq
        have hgrt := g.rt.isLt
        have hrt2l := rt2.isLt
        have hr8p := round8_ge (4 * params.length)
        have hr8d := round8_ge (4 * pd.length)
        xrun hk
        · have h0 : s2.regs.rax.toBitVec = 0#64 := by assumption
          exfalso
          have h1 : b = 0 := by rw [← hrax2', h0]; rfl
          rw [h1] at hb1
          exact absurd hb1 (by decide)
        · xcallKXa hlf with
            (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
              ⟨b, g.q + BitVec.ofNat 64 (4 * params.length), params, 0, .own⟩⟩ : KArgs T.V IlfA)
            (frame := F3)
          case hmem =>
            simp only [ConLecheX86.F2.Prove.F7.KAt, BitVec.add_sub_cancel]
            xent
          case h14 => rw [h14]; exact hS
          case h15 => rw [h15]; exact hB
          case hregs =>
            refine ⟨?_, ?_, ?_, ?_, hlb, fun h hh => LiveE.ext (hext1'.trans hext2') (hlive h hh), ?_, by show (0 : Nat) < 2 ^ 32; decide⟩
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = b
              simp only [BitVec.toNat_setWidth]
              rw [hrax2', Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt (Nat.lt_trans hb32 (by decide))]
            · show g.w.getD 5 0#64 + g.w.getD 6 0#64 * 4#64 = g.q + BitVec.ofNat 64 (4 * params.length)
              rw [hw5, hw6]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
              lia
            · show (g.w.getD 6 0#64).toNat = params.length
              rw [hw6, BitVec.toNat_ofNat]
              lia
            · first
              | rfl
              | (simp; done)
            · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          case hxa => first | trivial | (simp; done)
          case hrep => exact hrep2'
          case hn => exact Nat.le_trans hφA hφt
          case htop => exact Nat.le_trans hφA hφt
          case hlo => exact hlim
          case hneed => show a.lo.toNat + n6 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hka2'
          case hxacc =>
            first
            | (simp only [BitVec.add_sub_cancel]
               exact RdOK.of_wr (room_wr hra (by lia) (by have := hroom.le2; lia)))
          case harea => exact harea'
          case hal => exact hal'
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
          case hret =>
            intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            have hM3 : @instantiateLiftFastF2 RState T.I coreWalkFuel b params.toArray 0 σ2 = .ok (v3, σ3) := hm3
            have hrep3' : KRep T.V a.fe x3 σ3 := hrep3
            have hgeo3' : KGeom T.V x2 x3 := hgeo3
            have hext3' : σ2.store.Ext σ3.store := hext3
            have hext3'_pk := hext3_pk
            have hφ3' : φ3 ≤ φ2 := hφ3
            obtain ⟨hrax3, hlv3⟩ := hres3
            have hv3 : (v3 : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3'.1.wf2 hlv3
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            xrun hk
            xcallKWa hsp5 with
              (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, rt2, a.rl, ⟨aNF T a, v3⟩⟩ : IArgs T SpA)
              (frame := F4)
            case hmem =>
              simp only [IAt]
              xent
            case h14 => rw [h14]; exact hS
            case h15 => rw [h15]; exact hB
            case hregs =>
              have hr3 : s3.regs.rax.toBitVec.toNat = v3 := hrax3
              refine ⟨?_, ?_, hlv3⟩
              · show (BitVec.ofNat 64 (aNF T a)).toNat = aNF T a
                simp only [BitVec.toNat_ofNat]
                lia
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v3
                simp only [BitVec.toNat_setWidth]
                rw [hr3, Nat.mod_eq_of_lt hv3, Nat.mod_eq_of_lt (by lia)]
            case hrep => exact hrep3'
            case htop => exact Nat.le_trans (Nat.le_trans hφ3' hφA) hφt
            case hlo => exact hlim
            case hneed => show a.lo.toNat + n5 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
            case hroom => exact hroom2'
            case hw => trivial
            case hacc => exact hka2'.of_geom hgeo3'
            case hracc => exact roomAcc_mono hra (show a.rt.toNat ≤ rt2.toNat by lia) hroom2'.le2
            case hxacc => trivial
            case harea => exact harea'
            case hal => exact hal'
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
              · rw [F7.callEntry_r14]; exact h14
              · rw [F7.callEntry_r15]; exact h15
              · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
            case hret =>
              intro s4 v4 σ4 x4 φ4 rt3 hm4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4 henv4
              have hM4 : @stripPis RState T.I (aNF T a) v3 σ3 = .ok (v4, σ4) := hm4
              have hrep4' : KRep T.V a.fe x4 σ4 := hrep4
              have hgeo4' : IGeom T x3 x4 := hgeo4
              have hka4' : KAcc T.V a.S a.B x4 := hka4
              have hext4' : σ3.store.Ext σ4.store := hext4
              have hext4'_pk := hext4_pk
              have hφ4' : φ4 ≤ φ3 := hφ4
              have hrt4' : rt2.toNat ≤ rt3.toNat := hrt4
              have hroom4' : IbRoomOK a.rb rt3 a.rl := hroom4
              have henv4' : x4.env = x3.env := henv4
              have hgeoB : IGeom T a.x x4 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeoA (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3') hgeo4')
              have henvB : x4.env = a.x.env := henv4'.trans (hgeo3'.2.2.1.trans henvA)
              have hextB : a.σ.store.Ext σ4.store := hextA.trans (hext3'.trans hext4')
              have hextB_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hextA (hext3'.trans hext4') hextA_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3' hext4' hext3'_pk hext4'_pk))
              have hφB : φ4 ≤ a.φ := Nat.le_trans hφ4' (Nat.le_trans hφ3' hφA)
              have hPB := ipa_some0 T (mI := aMI T a) hc1 hc2 hM1 hM2
              cases v4 with
              | none =>
                obtain ⟨hrax4, -⟩ := hres4
                have hM : @iotaPartsAtF2 RState T.I a.a.cij.cv (aCnP T a) (aMI T a) (aRP T a) a.a.rl a.σ =
                    .ok (none, σ4) := hPB.trans (ipb_none T hM3 hM4)
                simp only [IAt]
                simp only [emp_sepConj, sepConj_pure_left_comm]
                refine wpS_pure_front' ?_
                intro hrte
                subst rt3
                xrun hk
                · xcut (.none ⟨σ4, x4, φ4, rt2, g.w, g.q⟩)
                  · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                      ⟨s0, hs0, hargs, hacc⟩, hal, hrep4', hgeoB, henvB, hka4', hextB, hφB, hextB_pk, hq1,
                      (show g.q.toNat ≤ rt2.toNat by lia), hroom4', hwl, hcnP, hmI, hrP, hnF⟩, hM⟩
                  · rw [hrbx] at hm
                    simp only [ilpSig, emp_sepConj] at hm
                    refine Satisfies.mono (SepProp.entails_trans ?_ (sepConj_mono (cells_chunk2_region a.rt
                      (g.w.getD 0 0#64) (g.w.getD 1 0#64) (g.w.getD 2 0#64) (g.w.getD 3 0#64) (g.w.getD 4 0#64)
                      (g.w.getD 5 0#64) (g.w.getD 6 0#64) s2.regs.rdx.toBitVec (BitVec.ofNat 64 (aCnP T a))
                      g.q g.rt rt2 params pd hq1 hrtq hrt2e') (SepProp.entails_refl _))) hm
                    delta FrameA FrameB
                    dsimp only
                    xent
                · have hc : (s4.regs.rax.toBitVec == 0#64) = false := by assumption
                  exfalso
                  have h0 : s4.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hrax4
                  rw [h0] at hc
                  exact absurd hc (by decide)
              | some p =>
                obtain ⟨fd, concl⟩ := p
                obtain ⟨hrax4, hlc, hlfd⟩ := hres4
                have hrax4' : s4.regs.rax.toBitVec.toNat = concl := hrax4
                have hcn1 : 1 ≤ concl := (handle_bounds hrep4'.1.wf (LiveE.node hlc).choose_spec).1
                have hc32 : (concl : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4'.1.wf2 hlc
                simp only [IAt]
                simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
                refine wpS_pure_front' ?_
                rintro ⟨hfdl, hrdx4, hrt3e⟩
                have hrdx4' : s4.regs.rdx.toBitVec = rt2 := hrdx4
                have hrt3e' : rt3.toNat = rt2.toNat + round8 (4 * fd.length) := hrt3e
                have hrt3l := rt3.isLt
                have hr8f := round8_ge (4 * fd.length)
                xrun hk
                · have h0 : s4.regs.rax.toBitVec = 0#64 := by assumption
                  exfalso
                  have h1 : concl = 0 := by rw [← hrax4', h0]; rfl
                  rw [h1] at hcn1
                  exact absurd hcn1 (by decide)
                · xcallK hsl with (⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim, ⟨concl⟩⟩ : KArgs T.V E1)
                    (frame := F5)
                  case hmem =>
                    simp only [ConLecheX86.F2.Prove.F7.KAt]
                    xent
                  case h14 => rw [h14]; exact hS
                  case h15 => rw [h15]; exact hB
                  case hregs =>
                    refine ⟨?_, hlc⟩
                    first
                    | (show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = concl
                       simp only [BitVec.toNat_setWidth]
                       rw [hrax4', Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt (Nat.lt_trans hc32 (by decide))])
                  case hrep => exact hrep4'
                  case hn => exact Nat.le_trans hφB hφt
                  case htop => exact Nat.le_trans hφB hφt
                  case hlo => exact hlim
                  case hneed => show a.lo.toNat + n7 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                  case hacc => exact hka4'
                  case hxacc => trivial
                  case harea => exact harea'
                  case hal => exact hal'
                  case hdf => first | rfl | exact hdf
                  case hend =>
                    intro ra' a' s' hg' hm'
                    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
                    · rw [F7.callEntry_r14]; exact h14
                    · rw [F7.callEntry_r15]; exact h15
                    · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
                  case hret =>
                    intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
                    obtain ⟨n5, hd5⟩ := v5
                    obtain ⟨hσ5, args, hgA, hlen, hlA⟩ := spineLen_ok T hrep4'.1.wf hm5
                    subst σ5
                    obtain ⟨hrax5, -, -⟩ := hres5
                    have hrax5' : s5.regs.rax.toBitVec.toNat = n5 := hrax5
                    have hrep5' : KRep T.V a.fe x5 σ4 := hrep5
                    have hgeo5' : KGeom T.V x4 x5 := hgeo5
                    have hφ5' : φ5 ≤ φ4 := hφ5
                    have hlenF : args.length ≤ coreWalkFuel := getAppArgs_len T _ hgA
                    have hcwf : coreWalkFuel = 4000000000 := rfl
                    simp only [ConLecheX86.F2.Prove.F7.KAt]
                    xrun hk
                    xcallKWa hal0 with
                      (⟨a.S, a.B, a.fe, x5, σ4, φ5, a.lo, a.lim, a.rb, rt3, a.rl, ⟨4 * args.length⟩⟩ : IArgs T AlA)
                      (frame := F6)
                    case hmem =>
                      simp only [IAt]
                      xent
                    case h14 => rw [h14]; exact hS
                    case h15 => rw [h15]; exact hB
                    case hregs =>
                      first
                      | (show (s5.regs.rax.toBitVec * 4#64).toNat = 4 * args.length
                         rw [BitVec.toNat_mul, hrax5', show (4#64 : BitVec 64).toNat = 4 from rfl]
                         lia)
                    case hrep => exact hrep5'
                    case htop => exact Nat.le_trans (Nat.le_trans hφ5' hφB) hφt
                    case hlo => exact hlim
                    case hneed => show a.lo.toNat + n0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                    case hroom => exact hroom4'
                    case hw => trivial
                    case hacc => exact hka4'.of_geom hgeo5'
                    case hracc => exact roomAcc_mono hra (show a.rt.toNat ≤ rt3.toNat by lia) hroom4'.le2
                    case hxacc => trivial
                    case harea => exact harea'
                    case hal => exact hal'
                    case hdf => first | rfl | exact hdf
                    case hend =>
                      intro ra' a' s' hg' hm'
                      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
                      · rw [F7.callEntry_r14]; exact h14
                      · rw [F7.callEntry_r15]; exact h15
                      · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
                    case hret =>
                      intro s6 v6 σ6 x6 φ6 rt4 hm6 hres6 hrep6 hgeo6 hka6 hext6 hφ6 hext6_pk hrt6 hroom6 henv6
                      have hσ6 : σ6 = σ4 := by
                        have h : (pure () : RM Unit) σ4 = .ok (v6, σ6) := hm6
                        cases h; rfl
                      subst σ6
                      have hrep6' : KRep T.V a.fe x6 σ4 := hrep6
                      have hgeo6' : IGeom T x5 x6 := hgeo6
                      have hka6' : KAcc T.V a.S a.B x6 := hka6
                      have hφ6' : φ6 ≤ φ5 := hφ6
                      have hrt6' : rt3.toNat ≤ rt4.toNat := hrt6
                      have hroom6' : IbRoomOK a.rb rt4 a.rl := hroom6
                      have henv6' : x6.env = x5.env := henv6
                      simp only [IAt]
                      simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
                      refine wpS_pure_front' ?_
                      rintro ⟨hrax6, hrt5e⟩
                      have hrax6' : s6.regs.rax.toBitVec = rt3 := hrax6
                      have hrt5e' : rt4.toNat = rt3.toNat + round8 (4 * args.length) := hrt5e
                      have hrt4l := rt4.isLt
                      have hr8a := round8_ge (4 * args.length)
                      have hwr3 : WrOK rt3 (4 * args.length) :=
                        room_wr hra (by lia) (by have := hroom6'.le2; lia)
                      rw [show memRegion rt3 (round8 (4 * args.length)) = memRegion rt3 (4 * args.length) ∗
                          memRegion (rt3 + BitVec.ofNat 64 (4 * args.length))
                            (round8 (4 * args.length) - 4 * args.length) by
                        rw [← memRegion_split rt3 (4 * args.length) _ (by lia)]; congr 1; lia]
                      xrun hk
                      refine F2.Prove.F11.wpS_callKO _ (F := ?F7) (by xtgt) hsf
                        (⟨a.S, a.B, a.fe, x6, σ4, φ6, false, a.lo, a.lim, ⟨concl, rt3, args⟩⟩ : KArgs T.V G2.SfA)
                        ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?hiacc ?harea ?hal ?hdf
                        ?hret ?hend
                      case hmem =>
                        simp only [ConLecheX86.F2.Prove.F7.KAt]
                        first
                        | xent
                      case h14 => rw [h14]; exact hS
                      case h15 => rw [h15]; exact hB
                      case hregs =>
                        refine ⟨?_, ?_, ?_, hlc, hgA, by show rt3.toNat + 4 * args.length ≤ 2 ^ 64; lia⟩
                        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = concl
                          simp only [BitVec.toNat_setWidth]
                          rw [hrax4', Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt (Nat.lt_trans hc32 (by decide))]
                        · first
                          | (show s6.regs.rax.toBitVec = rt3; exact hrax6')
                        · first
                          | (show s5.regs.rax.toBitVec.toNat = args.length; rw [hrax5', hlen])
                      case hrep => exact hrep6'
                      case hn => exact Nat.le_trans (Nat.le_trans hφ6' (Nat.le_trans hφ5' hφB)) hφt
                      case htop => exact Nat.le_trans (Nat.le_trans hφ6' (Nat.le_trans hφ5' hφB)) hφt
                      case hlo => exact hlim
                      case hneed => show a.lo.toNat + n8 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
                      case hacc => exact hka6'
                      case hxacc => trivial
                      case hiacc => exact hwr3
                      case harea => exact harea'
                      case hal => exact hal'
                      case hdf => first | rfl | exact hdf
                      case hend =>
                        intro ra' a' s' hg' hm'
                        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
                        · rw [F7.callEntry_r14]; exact h14
                        · rw [F7.callEntry_r15]; exact h15
                        · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
                      case hret =>
                        intro s7 v7 σ7 x7 φ7 hm7 hres7 hrep7 hgeo7 hext7 hφ7 hext7_pk
                        have hσ7 : σ7 = σ4 := by
                          have h : (pure () : RM Unit) σ4 = .ok (v7, σ7) := hm7
                          cases h; rfl
                        subst σ7
                        have hrep7' : KRep T.V a.fe x7 σ4 := hrep7
                        have hgeo7' : KGeom T.V x6 x7 := hgeo7
                        have hφ7' : φ7 ≤ φ6 := hφ7
                        simp only [ConLecheX86.F2.Prove.F7.KAt]
                        have hgeoC : IGeom T a.x x7 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeoB (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo5')
                          (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo6' (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo7')))
                        have henvC : x7.env = a.x.env :=
                          hgeo7'.2.2.1.trans (henv6'.trans (hgeo5'.2.2.1.trans henvB))
                        have hφC : φ7 ≤ a.φ := Nat.le_trans hφ7' (Nat.le_trans hφ6' (Nat.le_trans hφ5' hφB))
                        have hextC_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ4.store a.x.img x7.img :=
                          ConLecheX86.F2.Prove.F7.KPadsKept.trans hextB (hext5.trans (hext6.trans hext7)) hextB_pk
                            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5 (hext6.trans hext7) hext5_pk
                              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext6 hext7 hext6_pk hext7_pk))
                        have hMD := hPB.trans (ipb_some T hM3 hM4 hgA)
                        have h4a : 4 * args.length < 2 ^ 64 := by lia
                        have hgq := g.q.isLt
                        have hqPD : g.q + BitVec.ofNat 64 (round8 (4 * params.length)) = g.rt := by
                          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
                        have hqFD : g.rt + BitVec.ofNat 64 (round8 (4 * pd.length)) = rt2 := by
                          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
                        have hqA : rt2 + BitVec.ofNat 64 (round8 (4 * fd.length)) = rt3 := by
                          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
                        xrun hk
                        ·
                          have hc : s5.regs.rax.toBitVec.ult (BitVec.ofNat 64 (aCnP T a)) = true := by assumption
                          have hlt : s5.regs.rax.toBitVec.toNat < aCnP T a := by
                            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hc; lia
                          xcut (.dd ⟨σ4, x7, φ7, rt4, [rt2, BitVec.ofNat 64 (aNF T a), g.w.getD 2 0#64, g.w.getD 3 0#64,
                            g.w.getD 4 0#64, g.w.getD 5 0#64, g.w.getD 6 0#64, g.rt, BitVec.ofNat 64 (aCnP T a)], g.q⟩
                            lvls params pd fd args)
                          · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                              ⟨s0, hs0, hargs, hacc⟩, hal, hrep7', hgeoC, henvC, hka6'.of_geom hgeo7', hextB, hφC, hextC_pk, hq1,
                              (show g.q.toNat ≤ rt4.toNat by lia), hroom6', rfl, hcnP, hmI, hrP, hnF⟩,
                              ?_, rfl, ?_, ?_, ?_, ?_, rfl, hpdl, hfdl, h4a, ?_, ?_, hMD, hlv32,
                              fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hlive h hh),
                              fun h hh => LiveE.ext (hext3'.trans hext4') (hlpd h hh),
                              hlfd, fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4'.1.wf2 (hlA h hh)⟩
                            · simp only [qFD, qPD, List.getD_cons_zero]; rw [hqPD, hqFD]
                            · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact hw4
                            · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact hw5
                            · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact hw6
                            · simp only [qPD, List.getD_cons_succ, List.getD_cons_zero]; rw [hqPD]
                            · show (0 : Nat) = args.length - aCnP T a
                              lia
                            · intro hle
                              exfalso
                              lia
                          · simp only [ilpSig, emp_sepConj] at hm
                            rw [hrdx4', hrdx2', hrax6'] at hm
                            delta FrameA FrameB RoomU DdL LChunk qA qFD qPD
                            dsimp only
                            rw [words9 hrbx.symm rfl, RecC]
                            simp only [List.getD_cons_zero, List.getD_cons_succ]
                            rw [hqPD, hqFD, hqA]
                            simp only [sepConj_assoc, sepConj_pure_left_comm]
                            refine sat_pure_intro (by lia) ?_
                            refine Satisfies.mono ?_ hm
                            refine SepProp.entails_trans (Q := ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ rt3) ∗
                              ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ s5.regs.rax.toBitVec) ∗ ?FR) ?hA ?hB
                            case hA =>
                              xent
                            case hB =>
                              refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _)
                                (sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _))) ?_
                              xent
                        ·
                          have hc : s5.regs.rax.toBitVec.ult (BitVec.ofNat 64 (aCnP T a)) = false := by assumption
                          have hge : aCnP T a ≤ s5.regs.rax.toBitVec.toNat := by
                            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc; lia
                          xcut (.dd ⟨σ4, x7, φ7, rt4, [rt2, BitVec.ofNat 64 (aNF T a), g.w.getD 2 0#64, g.w.getD 3 0#64,
                            g.w.getD 4 0#64, g.w.getD 5 0#64, g.w.getD 6 0#64, g.rt, BitVec.ofNat 64 (aCnP T a)], g.q⟩
                            lvls params pd fd args)
                          · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                              ⟨s0, hs0, hargs, hacc⟩, hal, hrep7', hgeoC, henvC, hka6'.of_geom hgeo7', hextB, hφC, hextC_pk, hq1,
                              (show g.q.toNat ≤ rt4.toNat by lia), hroom6', rfl, hcnP, hmI, hrP, hnF⟩,
                              ?_, rfl, ?_, ?_, ?_, ?_, rfl, hpdl, hfdl, h4a, ?_, ?_, hMD, hlv32,
                              fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hlive h hh),
                              fun h hh => LiveE.ext (hext3'.trans hext4') (hlpd h hh),
                              hlfd, fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4'.1.wf2 (hlA h hh)⟩
                            · simp only [qFD, qPD, List.getD_cons_zero]; rw [hqPD, hqFD]
                            · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact hw4
                            · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact hw5
                            · simp only [List.getD_cons_succ, List.getD_cons_zero]; exact hw6
                            · simp only [qPD, List.getD_cons_succ, List.getD_cons_zero]; rw [hqPD]
                            · show (s5.regs.rax.toBitVec - BitVec.ofNat 64 (aCnP T a)).toNat = args.length - aCnP T a
                              rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
                              lia
                            · intro _
                              simp only [qA, qFD, qPD]
                              rw [hqPD, hqFD, hqA, hrax6']
                              apply BitVec.eq_of_toNat_eq
                              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                              simp only [show Width.W64.bits = 64 from rfl]
                              lia
                          · simp only [ilpSig, emp_sepConj] at hm
                            rw [hrdx4', hrdx2', hrax6'] at hm
                            delta FrameA FrameB RoomU DdL LChunk qA qFD qPD
                            dsimp only
                            rw [words9 hrbx.symm rfl, RecC]
                            simp only [List.getD_cons_zero, List.getD_cons_succ]
                            rw [hqPD, hqFD, hqA]
                            simp only [sepConj_assoc, sepConj_pure_left_comm]
                            refine sat_pure_intro (by lia) ?_
                            refine Satisfies.mono ?_ hm
                            refine SepProp.entails_trans (Q := ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ rt3) ∗
                              ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ s5.regs.rax.toBitVec) ∗ ?FR) ?hA ?hB
                            case hA =>
                              xent
                            case hB =>
                              refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _)
                                (sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _))) ?_
                              xent

end ConLecheX86.F2.Prove.F11.Iota.PA
