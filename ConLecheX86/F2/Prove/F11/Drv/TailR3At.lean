import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR3
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.Prove.F11.Drv.PassFreeze
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode (code code_eq_text)
open ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare (frame5s pure_ok')

/-! ## Small facts on the chunks -/

private theorem roPlain_roCells : ∀ R : RO, ROPlain (ROCells R)
  | [] => by
    show ROPlain (emp : SepProp)
    exact ROPlain.emp
  | c :: R => by
    show ROPlain ((c.1 ↦₆₄ᵣ* c.2) ∗ ROCells R)
    exact (ROPlain.pointsToWords64RO _ _).sepConj (roPlain_roCells R)

variable [XHost]

variable (T : TierI)

private theorem bumpN_ok' {n : Nat} {v : Unit} {σ σ' : RState}
    (h : (@bumpLGenN RState T.I n : RM Unit) σ = .ok (v, σ')) :
    σ' = Nat.repeat (@IndCtx.bumpGen RState T.I) n σ :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- **The region `r_recs`**: from `ib_check_block_tail__recs` the function returns with `tailXC`'s answer, or a
callee gives up. -/
theorem r_recs_at {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB)
    (PL : PassLive)
    (BK : BlockRel)
    (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop) (nd nS nO nT : Nat)
    (hBK : ∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p)
    (hnS : nS ≤ nd) (hnO : nO ≤ nd) (hnT : 64 + nT ≤ nd)
    (h_recs : (recsCheckIC32 T FR32 nS).Meets 0 (Kraken.Labels.label! "ib_stream_recs_check"))
    (h_pop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN T nO).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (h_tab : (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC T nT).Meets 0 (Kraken.Labels.label! "ib_check_tables"))
    (hLK : ∀ fe x σ, KRep T.V fe x σ →
      G2.LookupOK σ.store fe ∧ ∃ img e, F2.Prove.Env.EnvRep σ.store fe img e)
    (w : PW) (a : IArgs T TailA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GR T)
    (hpk : (ROCells w.Rn ∗ ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PW.rest a.a.pp a.a.q w) ⊢ PR a.a.Ex a.a.St a.a.R a.a.b a.a.block a.a.pp a.a.q a.a.r1 a.a.r2) :
    (cuts T L PR PL TabsQV BK nd (fun s R m M rP => FR32 s R w.Rn32 m M rP) w a R ra t).Region
      ((tailXC T L PR PL TabsQV BK nd).Outcome 0 a R ra t) (.recs g) := by
  xenter hk
  obtain ⟨hregs, hr13, hdone, hrecs⟩ := hpre
  obtain ⟨htsp, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hpw, hgen,
    hrep, hgeo, hka, hext0, hφ, hext0_pk, hrt, hroom⟩ := id hregs
  obtain ⟨⟨-, -, ⟨-, -, ⟨R1, hR1⟩, hbk, -, -, hsl0, hQb, -, -⟩, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  obtain ⟨hgs', hrxacc, hroomJ, hovl, hrin, hrclive, hglive, hdecns, hlk0, hfr⟩ := id hrecs
  obtain ⟨-, -, hRnacc, hRn32acc, -, -, -⟩ := id hpw
  obtain ⟨hshIn, hnames⟩ := hBK _ _ _ _ _ hbk
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [htsp]; bv_omega] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hRall : ROAcc (g.Rx ++ w.Rn ++ a.a.R) :=
    tail_roAcc_append (tail_roAcc_append hrxacc hRnacc) hxa.1
  have hR0acc : ROAcc a.a.R0 := roAcc_suffix R1 a.a.R0 (hR1 ▸ hxa.1)
  delta FrameM
  refine wpS_tabs (fun ws htqat hwslen hq1 hrdq => ?_)
  xrun hk
  xcallIL (fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) h_recs with
    (⟨a.S, a.B, feB T g a.a.q.p, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      { toRecsArgs := ⟨g.Rx ++ w.Rn ++ a.a.R, a.a.mode, w.p1, g.o, a.a.q.p.recs, g.gs'⟩, R32 := w.Rn32 }⟩ :
      IArgs T RecsArgs32)
    (Dgen.ownCells g.Rx) (ROCells g.Rx) (ROCells (w.Rn ++ a.a.R) ∗ Dgen.ROCells32 w.Rn32) (frame := F1)
  case hl => exact lends_own g.Rx
  case hx =>
    show ROCells g.Rx ∗ (ROCells (w.Rn ++ a.a.R) ∗ Dgen.ROCells32 w.Rn32) ⊢
      ROCells (g.Rx ++ w.Rn ++ a.a.R) ∗ Dgen.ROCells32 w.Rn32
    rw [roCells_append (g.Rx ++ w.Rn) a.a.R, roCells_append g.Rx w.Rn, roCells_append w.Rn a.a.R]
    all_goals xent
  case hdup => exact Lend.dup ((roPlain_roCells _).sepConj (PassFreeze.roPlain_ROCells32 _))
  case hmem =>
    delta IAt ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PW.rest
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hrbp, hr13, hrin, hrclive, hglive, hdecns, hfr⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nS + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact ⟨hRall, hRn32acc⟩
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt
    dsimp only
    xrun hk
    refine F2.Prove.F11.wpS_callIW _ (F := ?F2) (by xtgt) h_pop
      (⟨a.S, a.B, feB T g a.a.q.p, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl, ⟨g.fe2b.ovl.length⟩⟩ : IArgs T N1)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hwarg ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hwarg =>
      show G2.LookupOK σ1.store ((feB T g a.a.q.p).popOvlTo g.fe2b.ovl.length)
      rw [TailModel.tail_pop a.a.q.p g.gs g.fe2b]
      obtain ⟨st0, h0, hx0⟩ := hlk0
      obtain ⟨h1, img1, e1, hr1⟩ := hLK _ _ _ hrep1
      obtain ⟨ys, -, hys, -⟩ := TailModel.crbt_shape a.a.q.p 0 g.gs g.fe2b []
      have hb : (consBlockRecsBareTemp a.a.q.p 0 g.gs g.fe2b []).1.base = g.fe2b.base := by rw [hys]
      have hov : (consBlockRecsBareTemp a.a.q.p 0 g.gs g.fe2b []).1.ovl = ys ++ g.fe2b.ovl := by rw [hys]
      exact F2.Compose.Bridge.ovl_lookupOK_popped h0 (hx0.trans hext1) h1 hr1 hb ys hov
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      show (BitVec.ofNat 64 g.fe2b.ovl.length).toNat = g.fe2b.ovl.length
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hovl]
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nO + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono (Nat.le_trans hrt hrt1) hroom1.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      rw [@G2.ite_bumpLGen_eq_bumpLGenN RState T.I _ _] at hM2
      have hσ2 : σ2 = Nat.repeat (@IndCtx.bumpGen RState T.I)
          (if g.fe2b.ovl.length < (feB T g a.a.q.p).ovl.length then 1 else 0) σ1 := bumpN_ok' T hM2
      have hst2 : σ2.store = σ1.store := by
        rw [hσ2]; exact ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.bumpN_store T _ σ1
      delta IAt
      dsimp only
      refine wpS_pure_xc (fun hrt2e => ?_)
      subst hrt2e
      dsimp only at hrep2
      rw [TailModel.tail_pop a.a.q.p g.gs g.fe2b] at hrep2
      xrun hk
      xcallI h_tab with (⟨a.S, a.B, g.fe2b, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
        ⟨⟨a.a.mode, a.a.R0, a.a.b, a.a.pa0, a.a.p0⟩, a.a.qa, ws, a.a.Q⟩⟩ : IArgs T Tbl.CtA) (frame := F3)
      case hmem =>
        delta IAt Tbl.ctSig
        dsimp only
        rw [hR1, roCells_append w.Rn (R1 ++ a.a.R0), roCells_append R1 a.a.R0]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨hr12, hshIn, ?_, hnames, htqat, fun tb htb h hh => ?_⟩
        · dsimp only
          rw [hst2]
          exact shapeLive_ext hext1 (shapeLive_ext hext0 hsl0)
        · dsimp only
          rw [hst2]
          exact LiveE.ext hext1 (LiveE.ext hext0 (hQb tb htb h hh))
      case hrep => exact hrep2
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (64 + nT) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hroom => exact hroom2
      case hacc => exact hka2
      case hracc => exact hra.mono (Nat.le_trans hrt (Nat.le_trans hrt1 hrt2)) hroom2.le2
      case hxacc => exact ⟨hR0acc, hrdq⟩
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · first
            | exact any_frame hm'
            | (simp only [← sepConj_assoc] at hm'; exact any_frame hm')
      case hret =>
        intro s3 v3 σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
        delta IAt Tbl.ctSig
        dsimp only
        dsimp only at hM1 hM3
        have hmodel : (@checkBlockTailF2 RState T.I a.a.mode a.a.block (qv T a) a.a.Q : RM EnvV) a.σ
            = .ok (g.fe2b, σ3) := by
          obtain ⟨σa, σb, σc, σd, σe, h1, h2, h3, h4, h5, hg⟩ := hdone
          rw [hg] at hM1
          have hcnt : (if g.fe2b.ovl.length < (feB T g a.a.q.p).ovl.length then 1 else 0)
              = (if (consBlockRecsBareTemp (qv T a).p 0 g.gs g.fe2b []).2.isEmpty = true then 0 else 1) := by
            have hp : (qv T a).p = a.a.q.p := rfl
            rw [hp]
            obtain ⟨ys, hl, h1', h2'⟩ := TailModel.crbt_shape a.a.q.p 0 g.gs g.fe2b []
            have hov : (feB T g a.a.q.p).ovl = ys ++ g.fe2b.ovl := by
              show (consBlockRecsBareTemp a.a.q.p 0 g.gs g.fe2b []).1.ovl = _
              rw [h1']
            have hlen2 : (consBlockRecsBareTemp a.a.q.p 0 g.gs g.fe2b []).2.length = ys.length := by
              rw [h2', hl]; simp
            rw [hov, List.length_append]
            simp only [List.isEmpty_iff_length_eq_zero, hlen2]
            by_cases hy : ys.length = 0
            · rw [hy]; simp
            · rw [if_pos (by omega), if_neg hy]
          have h7 : (@checkBlockTablesF2 RState T.I g.fe2b a.a.Q : RM Unit)
              (Nat.repeat (@IndCtx.bumpGen RState T.I)
                (if (consBlockRecsBareTemp (qv T a).p 0 g.gs g.fe2b []).2.isEmpty = true then 0 else 1) σ1)
              = .ok ((), σ3) := by
            rw [← hcnt, ← hσ2]; exact hM3
          refine ConLecheX86.F2.Prove.F11.Drv.TailModel.tail_ok (u := v1) T.I a.a.mode a.a.block (qv T a) a.a.Q h1 h2 h3 h4 h5 ?_ h7
          by_cases hnr : a.a.q.p.noRules
          · rw [if_pos hnr]
            rw [hgs', if_pos hnr] at hM1
            exact hM1
          · rw [if_neg hnr]
            rw [hgs', if_neg hnr] at hM1
            exact hM1
        xrun hk
        xend
        refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.fe2b σ3 x3 φ3 rt3 ?_ (by first | rfl | exact hdf)
          ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨hmodel, trivial, hrep3, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 hgeo3)),
            hka3, hext0.trans (hext1.trans (by rw [← hst2]; exact hext3)),
            Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)),
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 (hext1.trans (hext2.trans hext3)) hext0_pk
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk
                (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)),
            Nat.le_trans hrt (Nat.le_trans hrt1 (Nat.le_trans hrt2 hrt3)), hroom3⟩ trivial ?_
        · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
          rw [htsp]; bv_omega
        ·
          have hRoom : ((Dgen.ownCells g.Rx ∗ g.J) ∗ (memRegion g.rt (rt2.toNat - g.rt.toNat) ∗
              memRegion rt2 (rt3.toNat - rt2.toNat))) ⊢ memRegion a.rt (rt3.toNat - a.rt.toNat) := by
            refine SepProp.entails_trans (sepConj_mono_left hroomJ) ?_
            rw [← sepConj_assoc, junk_join hrt hrt1, junk_join (Nat.le_trans hrt hrt1) hrt3]
            all_goals exact SepProp.entails_refl _
          have hPass := hpk
          have hTabs : Tbl.TQCells a.a.qa ws ⊢ TabsQV a.a.pa0 a.a.p0 a.a.qa a.a.Q a.a.q1 a.a.q2 := by
            unfold TabsQV
            exact Entails.sepExists_right ws (SepProp.pure_intro ⟨htqat, hwslen, hq1, hrdq⟩)
          have hRO : (ROCells R1 ∗ ROCells a.a.R0) ⊢ ROCells a.a.R := by
            rw [hR1, roCells_append]
            all_goals exact SepProp.entails_refl _
          have h40' : (s.regs.rsp.toBitVec + 40#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
          have hm1 : m ⊨ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((KCells T.V a.S a.B x3 ∗ (KnotWords a.S a.lim φ3 false ∗ (IbRoom a.S a.rb rt3 a.rl ∗
                (((ROCells R1 ∗ ROCells a.a.R0) ∗ (a.a.b.cells ∗
                    ((ROCells w.Rn ∗ ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PW.rest a.a.pp a.a.q w) ∗ Tbl.TQCells a.a.qa ws))) ∗
                  (((Dgen.ownCells g.Rx ∗ g.J) ∗ (memRegion g.rt (rt2.toNat - g.rt.toNat) ∗
                      memRegion rt2 (rt3.toNat - rt2.toNat))) ∗
                    (((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
                      (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
                        (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
                          (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
                            ((s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.fe2b.ovl.length) ∗
                              memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat))))))))))) ∗ R) := by
            delta ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.PW.rest
            xsep hm
          rw [htsp, frame5s (lo := a.lo) (p := s.regs.rsp.toBitVec) (by rw [h40']; omega)]
          refine Satisfies.mono ?_ hm1
          exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono
              (sepConj_mono hRO (sepConj_mono_right (sepConj_mono hPass hTabs)))
              (sepConj_mono hRoom (sepConj_mono (pointsTo64_memRegion _ _)
                (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
                  (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
                    (SepProp.entails_refl _))))))))))))

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
