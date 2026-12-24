import ConLecheX86.F2.Prove.F11.NestN.Pos
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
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
import ConLecheX86.F2.Prove.F11.G2.AbsSortsK
import ConLecheX86.F2.Prove.F11.NestN.PosAbsSides
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestN.PosEntry
import ConLecheX86.F2.Prove.F11.NestN.UniformK
import ConLecheX86.F2.Prove.F11.NestN.NctxJoin
import ConLecheX86.F2.Prove.F11.Leaf.FieldSortsModel
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.F11.NestN.PosExt
import ConLecheX86.Prove.F11.NestN.PosAbsSides
import ConLecheX86.Prove.F11.NestN.PosRoom
import ConLecheX86.Prove.F11.Leaf.FieldSortsModel
import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN
open_if_ns ConLecheX86.Prove.F11.NestN
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Ctors ConLecheX86.Prove.F11.NestN

theorem psA_regs_ext {σ σ' : RState} (hx : σ.store.Ext σ'.store) {x : ConLecheX86.F2.Prove.F11.NestN.Nctx.PsA}
    {t : MachineData} (h : ConLecheX86.F2.Prove.F11.NestN.Nctx.PsA.regs σ x t) :
    ConLecheX86.F2.Prove.F11.NestN.Nctx.PsA.regs σ' x t := by
  obtain ⟨h1, h2, h3, hsl, hcl, hsort, hlps, hpar, hfv, hhl⟩ := h
  refine ⟨h1, h2, h3, Ctors.ShapeLive.ext hx hsl, ctorsLive_ext hx hcl, Ctors.LiveL.ext hx hsort,
    fun n hn => Ctors.LiveNm.ext hx (hlps n hn), fun d hd => (hpar d hd).ext hx,
    ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hfv, fun e he => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hhl e he)
  rw [ConLecheX86.Link.decodeE_ext hx hv]; rfl

end ConLecheX86.F2.Prove.F11.NestN

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells nkCode)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA shCtors ShapeHdr AbsA)
open ConLecheX86.F2.Prove.F11.G2 (allocIC absC)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.NestN.PosCode (code)

/-! ## The call rule of `ibWC` as a tactic, and two small heap facts -/

syntax "xcallIWp " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIWp $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The model's run from its five store steps -/

section Model

variable {σ : Type} [IndCtx σ]

/-- **The run of `posTail`** from the runs of the five model steps the text's calls make, in the text's order.
`ib_alloc` (the second call) makes no model step: the OUTS array's room is machine state only. -/
theorem posTail_ok {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {holes : List Handle}
    {p : BlockShape} {s0 s1 s2 s3 s4 s5 : σ}
    {outs : List (List (List NestFieldKind × Handle))} {ns : NestState} {z : Handle} {r : Option Bool}
    (h1 : (nestUniformF2 ctx p.memberCtors : AM σ Unit) s0 = .ok ((), s1))
    (h2 : (nestRootF2 mode fe ctx holes p.memberCtors {} [] : AM σ _) s1 = .ok ((outs, ns), s2))
    (h3 : (zeroLevelF2 : AM σ Handle) s2 = .ok (z, s3))
    (h4 : (lvlEq? ctx.sort z : AM σ (Option Bool)) s3 = .ok (r, s4))
    (h5 : (checkAbsCtorSortsAllF2 mode fe ctx (r == some true) p.memberCtors outs : AM σ Unit) s4 =
      .ok ((), s5)) :
    (posTail mode fe ctx holes p : AM σ _) s0 = .ok ((outs, ns), s5) := by
  unfold posTail
  simp only [bind, StateT.bind, h1, StateT.pure, Except.bind, h2, h3, h4, h5]
  rfl

end Model

/-! ## The entry region -/

section Region

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The entry: the 40-byte frame and the six calls, one straight region. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n0 n1 n2 n3 : Nat)
    (hn1 : n1 + 64 ≤ cStackSlack) (hn2 : n2 + 64 ≤ cStackSlack)
    (huni : (uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (hal : (allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hroot : (rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root"))
    (hz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T n1).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hle : (lvlEquivK T n2).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC T n3).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts"))
    (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.cuts T (max n0 (max n1 (max n2 (64 + n3)))) a R ra t).Region
      ((posC T (max n0 (max n1 (max n2 (64 + n3))))).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hdi, hsi, hargs, hacc, hret8⟩ := hpre
  obtain ⟨⟨h14, h15, hregs0, hrep, hφt, hlim, hneed, hroom⟩, hrbpos, -⟩ := id hargs
  obtain ⟨hka, hracc, hxacc, harea⟩ := id hacc
  obtain ⟨hrdi, hrsi, ⟨hdr, hhdr, hshdr, hsc, hn⟩, hshl, hcl, hsortl, hlpsl, hpar, hfv⟩ := id hregs0
  obtain ⟨hroacc, hbacc, htopb, hbw, hnsacc, hwkf⟩ := id hxacc
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hwstk : WrOK a.lo (s.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) := harea.2.2
  have hhdrl : hdr.length = 9 := hshdr.1
  have hlt : a.a.p.memberCtors.flatten.length < 2 ^ 32 := by rw [← hn]; exact (hi32 hdr 0).isLt
  have hpa : s.regs.rsi.toBitVec = a.a.pa := hrsi
  have hrdhdr : RdOK s.regs.rsi.toBitVec 72 := by
    rw [hpa]; have h := ConLecheX86.F2.Prove.F11.NestN.Nctx.InRO.rd hroacc hhdr; rw [hhdrl] at h; exact h
  have hneed' : a.lo.toNat + (48 + max n0 (max n1 (max n2 (64 + n3)))) ≤
      s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hrsp40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal16' : s.regs.rsp.toBitVec.toNat % 16 = 8 := hal16
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have h := harea.below (n := 48) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  simp only [posC, ibKWC, ibWC, ibC, posSig, BitVec.sub_zero, memRegion_zero,
    SepProp.emp_sepConj] at hmem ⊢
  rw [← hspb, frame5 h40, ro_eq1 hhdr, ← hpa]
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) huni
      (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
        ⟨a.a.b, a.a.X, a.a.ctx, a.a.holes, a.a.C, a.a.p.memberCtors⟩⟩ : IArgs T UA)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
      ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => delta IAt; dsimp only [uniKC, uniSig]; xent
  case hxargs => trivial
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨hrdi, ?_, ?_, hcl⟩
    · show hdr.getD 7 0#64 = a.a.C
      exact hsc
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32))).toNat =
        a.a.p.memberCtors.flatten.length
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hn
  case hrep => exact hrep
  case htop => exact hφt
  case hlo => exact hlim
  case hneed =>
    show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
    lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hracc
  case hxacc => exact ⟨hbacc, htopb, hbw⟩
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
    · first | exact hsaved.2.2.2.2.1 | (rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1)
    · first | exact hsaved.2.2.2.2.2 | (rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2)
    · have hA := any_frame hm'
      repeat (first | with_reducible exact hA | replace hA := any_absorb hA)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hmod1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    dsimp only at hmod1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt
    dsimp only
    xrun hk
    refine F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) hal (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨16 * a.a.p.memberCtors.flatten.length⟩⟩ : IArgs T AlA)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
      ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => delta IAt; dsimp only [allocIC]; xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32)) * 16#64).toNat
          = 16 * a.a.p.memberCtors.flatten.length
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hn]
      lia
    case hxargs => trivial
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hlim
    case hneed =>
      show a.lo.toNat + n0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
      lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hracc.mono hrt1 hroom1.le2
    case hxacc => exact trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
      · first | exact hsaved.2.2.2.2.1 | (rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1)
      · first | exact hsaved.2.2.2.2.2 | (rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2)
      · have hA := any_frame hm'
        repeat (first | with_reducible exact hA | replace hA := any_absorb hA)
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hmod2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hkeep
      obtain rfl := ConLecheX86.Prove.F11.NestN.Nctx.pure_ok158 hmod2
      dsimp only at hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      delta IAt
      dsimp only
      refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_pure_in4' (fun ⟨hax, hrt2'⟩ => ?_)
      rw [ConLecheX86.Prove.F11.NestN.Nctx.round8_16] at hrt2' ⊢
      dsimp only [uniSig]
      xrun hk
      refine F2.Prove.F11.wpS_callKWC _ (F := ?F3) (by xtgt) hroot
          (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
            ⟨a.a.mode, a.a.X, a.a.ctx, a.a.holes, a.a.C, a.a.p.memberCtors, rt1,
              ({} : NestState), a.a.b⟩⟩ : IArgs T RtA)
          ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal
          ?hdf ?hret ?hend
      case hmem => delta IAt; dsimp only [rootSig]; xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        have hr2 := NestN.psA_regs_ext hext1 hregs0
        refine ⟨hrdi, ?_, ?_, hax, hlt, hr2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.1,
          hr2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2,
          hr2.2.2.2.2.2.1⟩
        · show hdr.getD 7 0#64 = a.a.C
          exact hsc
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32))).toNat
              = a.a.p.memberCtors.flatten.length
          rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          exact hn
      case hrep => exact hrep2
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)
      case hlo => exact hlim
      case hneed =>
        show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
        lia
      case hroom => exact hroom2
      case hw =>
        exact ⟨hrbpos, Nest.NsRoomOK.of_empty rfl _⟩
      case hacc => exact hka2
      case hracc => exact hracc.mono (Nat.le_trans hrt1 hrt2) hroom2.le2
      case hxacc =>
        refine ⟨hnsacc, ?_, hbacc, htopb, hbw⟩
        have hrl : rt1.toNat ≤ a.rl.toNat := Nat.le_trans hrt2 hroom2.le2
        have hle2 : rt2.toNat ≤ a.rl.toNat := hroom2.le2
        have h1 : WrOK rt1 (a.rl.toNat - rt1.toNat) := (hracc.mono hrt1 hrl).2.2.2
        show WrOK rt1 (16 * a.a.p.memberCtors.flatten.length)
        have h0 : (rt1 - rt1).toNat = 0 := by simp
        exact h1.within (by lia)
      case harea => exact harea'
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
        · first | exact hsaved.2.2.2.2.1 | (rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1)
        · first | exact hsaved.2.2.2.2.2 | (rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2)
        · have hA := any_frame hm'
          repeat (first | with_reducible exact hA | replace hA := any_absorb hA)
      case hret =>
        intro s3 v3 σ3 x3 φ3 rt3 hmod3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
        dsimp only at hmod3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
        delta IAt
        dsimp only [rootSig]
        trace_state
        rw [show (NsCells a.a.X v3.2 ∗ OutsCells rt1 v3.1.flatten ∗
              RoomBytes rt2 (rt3.toNat - rt2.toNat) ∗ ⌜Nest.NsRoomOK v3.2 rt3⌝)
            = (⌜Nest.NsRoomOK v3.2 rt3⌝ ∗ NsCells a.a.X v3.2 ∗ OutsCells rt1 v3.1.flatten ∗
              RoomBytes rt2 (rt3.toNat - rt2.toNat)) from by ac_rfl]
        refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_pure_in4' (fun hns3 => ?_)
        xcallK hz with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, (⟨⟩ : Leaf.U0)⟩ :
          KArgs T.V Leaf.U0) (frame := F4)
        case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt, afterCall]; xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs => trivial
        case hrep => exact hrep3
        case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
        case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
        case hlo => exact hlim
        case hneed =>
          show a.lo.toNat + n1 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
          lia
        case hacc => exact hka3
        case hxacc => trivial
        case harea => exact harea'
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
          · first | exact hsaved.2.2.2.2.1 | (rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1)
          · first | exact hsaved.2.2.2.2.2 | (rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2)
          · have hA := any_frame hm'
            repeat (first | with_reducible exact hA | replace hA := any_absorb hA)
        case hret =>
          intro s4 z σ4 x4 φ4 hmod4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          dsimp only at hmod4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          have hzr : s4.regs.rax.toBitVec.toNat = z := hres4.1
          have hzl : Leaf.LiveL σ4.store z := hres4.2
          have hz32 : z < 2 ^ 32 := Leaf.FieldSorts.LiveL.lt32 hrep4.1.wf hzl
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_nctx (X := a.a.X) (ctx := a.a.ctx) (holes := a.a.holes) (by xent)
            (fun cw hok => ?_)
          have hrdX : RdOK a.a.X 88 := hok.2.2.2.2.2.2.2.2.2.2.2.2
          have hsort7 : (lo32 cw 7).toNat = a.a.ctx.sort := hok.2.2.2.2.2.2.2.2.1
          have hcwl : cw.length = 11 := hok.1
          simp only [ConLecheX86.Prove.F11.NestN.Nctx.NcCells]
          have hrdX' : RdOK s.regs.rdi.toBitVec 88 := by rw [hrdi]; exact hrdX
          rw [← hrdi]
          dsimp only [afterCall]
          xrun hk
          trace_state
          rw [hrdi]
          refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_rw' (by first | (simp only [← NcCells.eq_def]; xent) | xent)
            (ConLecheX86.Prove.F11.NestN.Nctx.nctx_close a.a.X a.a.ctx a.a.holes cw hok) ?_
          xcallK hle with (⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim,
            (⟨a.a.ctx.sort, z⟩ : LuArgs)⟩ : KArgs T.V LuArgs) (frame := F5)
          case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt, afterCall]; xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs =>
            refine ⟨?_, ?_, ?_, Leaf.FieldSorts.LiveL.decodes hrep4.1.wf hzl⟩
            · show (BitVec.setWidth 64 (lo32 cw 7)).toNat = a.a.ctx.sort
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
              exact hsort7
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = z
              rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hzr,
                Nat.mod_eq_of_lt hz32, Nat.mod_eq_of_lt (Nat.lt_trans hz32 (by lia))]
            · exact Leaf.FieldSorts.LiveL.decodes hrep4.1.wf
                ((NestN.psA_regs_ext (hext1.trans (hext3.trans hext4)) hregs0).2.2.2.2.2.1)
          case hrep => exact hrep4
          case hn => exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)))
          case htop => exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)))
          case hlo => exact hlim
          case hneed =>
            show a.lo.toNat + n2 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
            lia
          case hacc => exact hka3.of_geom hgeo4
          case hxacc => trivial
          case harea => exact harea'
          case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
            · first | exact hsaved.2.2.2.2.1 | (rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1)
            · first | exact hsaved.2.2.2.2.2 | (rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2)
            · have hA := any_frame hm'
              repeat (first | with_reducible exact hA | replace hA := any_absorb hA)
          case hret =>
            intro s5 r σ5 x5 φ5 hmod5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
            dsimp only at hmod5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            dsimp only [afterCall]
            refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_outs_words (O := rt1) (L := v3.1.flatten) (by xent) (fun ow how => ?_)
            refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_csRO (C := a.a.C) (cs := a.a.p.memberCtors.flatten) (Loc := a.a.b.LpsL)
              (by xent) (fun cw2 hcs => ?_)
            refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_exists (A := fun w => (a.a.X + 120#64) ↦₆₄ w) (by xent) (fun kfw => ?_)
            letI : IndCtx RState := T.I
            have hflat : v3.1.flatten.length = a.a.p.memberCtors.flatten.length :=
              (ConLecheX86.F2.Prove.F11.NestN.PosAbs.flatten_len_of_root hmod3).symm
            have hsides := ConLecheX86.F2.Prove.F11.NestN.PosAbs.abs_sides (σ := RState)
              (⟨a.a.mode, [(a.a.C, cw2)], a.a.X, a.a.ctx, (r == some true), a.a.C, rt1,
                a.a.p.memberCtors, v3.1, a.a.holes, ow⟩ : G2.AbsA)
              (List.mem_cons_self ..) hcs.1 hmod3
            xrun hk
            have hr5 := NestN.psA_regs_ext (hext1.trans (hext3.trans (hext4.trans hext5))) hregs0
            have hr : ((0#64).replaceLow
                (BitVec.ofNat 8 (BitVec.setWidth 32 s5.regs.rax.toBitVec == 1#32).toNat)).toNat
                = if (BitVec.setWidth 32 s5.regs.rax.toBitVec).toNat = 1 then 1 else 0 := by
              rw [ConLecheX86.Prove.F11.NestN.Nctx.setz_toNat158]
              by_cases hb : (BitVec.setWidth 32 s5.regs.rax.toBitVec == 1#32) = true
              · rw [if_pos hb, if_pos (beq_one158.mp hb)]
              · rw [if_neg hb, if_neg (fun h => hb (beq_one158.mpr h))]
            refine F2.Prove.F11.wpS_callIE _ (F := ?F6) (by xtgt) hab
                (⟨a.S, a.B, a.fe, x5, σ5, φ5, a.lo, a.lim, a.rb, rt3, a.rl,
                  (⟨a.a.mode, [(a.a.C, cw2)], a.a.X, a.a.ctx, (r == some true), a.a.C, rt1,
                    a.a.p.memberCtors, v3.1, a.a.holes, ow⟩ : AbsA)⟩ : IArgs T AbsA)
                ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
                ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
            case hmem => simp only [IAt, G2.absSig]; xent
            case hxargs => trivial
            case h14 => exact h14
            case h15 => exact h15
            case hregs =>
              refine ⟨hrdi, ?_, hsc, ?_, hax, ?_, ?_, ?_, how.1, ?_, ?_, ?_, ?_⟩
              · show (BitVec.setWidth 32 ((0#64).replaceLow
                    (BitVec.ofNat 8 (BitVec.setWidth 32 s5.regs.rax.toBitVec == 1#32).toNat))).toNat
                    = (r == some true).toNat
                exact isProp_of_resOB3K hres5 hr
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32))).toNat
                    = a.a.p.memberCtors.flatten.length
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                exact hn
              · exact hsides.1.1
              · exact hsides.1.2
              · exact hsides.2
              · exact fun j hj => (how.2 j hj).1
              · exact fun o ho => (hres3 o ho).ext (hext4.trans hext5)
              · exact hr5.2.2.2.2.2.1
              · exact fun n hn' => hr5.2.2.2.2.2.2.1 n hn'
            case hrep => exact hrep5
            case htop =>
              exact Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3
                (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))))
            case hlo => exact hlim
            case hneed =>
              show a.lo.toNat + (64 + n3) + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
              lia
            case hroom => exact hroom3
            case hacc => exact hka3.of_geom (hgeo4.trans hgeo5)
            case hracc =>
              exact hracc.mono (show a.rt.toNat ≤ rt3.toNat by lia) hroom3.le2
            case hxacc =>
              exact ⟨hcs.2.2, PosRoom.outs_rdOK_room hracc hrt1 hrt2' hrt3 hroom3
                (by rw [how.1, hflat])⟩
            case harea => exact harea'
            case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
              · first | exact hsaved.2.2.2.2.1 | (rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1)
              · first | exact hsaved.2.2.2.2.2 | (rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2)
              · have hA := any_frame hm'
                repeat (first | with_reducible exact hA | replace hA := any_absorb hA)
            case hret =>
              intro s6 _u σ6 x6 φ6 rt6 hmod6 hres6 hrep6 hgeo6 hka6 hext6 hφ6 hext6_pk hrt6 hroom6 henv6
              dsimp only at hmod6 hrep6 hgeo6 hext6 hφ6 hext6_pk
              delta IAt
              dsimp only [G2.absSig]
              refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_pure_in4r (fun hrt6eq => ?_)
              refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_rw' (by xent) (outsCells_of_words v3.1.flatten ow rt1 how) ?_
              refine ConLecheX86.Prove.F11.NestN.Nctx.wpS_rw' (by xent)
                (PosAbs.chunk_csRO a.a.C a.a.p.memberCtors.flatten a.a.b.LpsL cw2
                  hcs.1 hcs.2.1 hcs.2.2) ?_
              dsimp only [afterCall]
              xrun hk
              have hax2 : s2.regs.rax.toBitVec = rt1 := by
                first | exact hax | (dsimp only [afterCall] at hax; exact hax)
              have hposT := posTail_ok (σ := RState) hmod1 hmod3 hmod4 hmod5 hmod6
              xcut (.ctor ⟨σ6, x6, φ6, rt3, rt1, v3.1, v3.2, kfw⟩ [] v3.1.flatten)
              · refine ⟨⟨?_, hrdi, ?_, ?_, ?_, ?_, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_⟩,
                  ⟨hposT,
                    ⟨hrep6, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo3
                      (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo4)
                        (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo5) hgeo6)))),
                      hka6, hext1.trans (hext3.trans (hext4.trans (hext5.trans hext6))),
                      Nat.le_trans hφ6 (Nat.le_trans hφ5 (Nat.le_trans hφ4
                        (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)))), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext3.trans (hext4.trans (hext5.trans hext6))) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans (hext4.trans (hext5.trans hext6))) hext2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 (hext4.trans (hext5.trans hext6)) hext3_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 (hext5.trans hext6) hext4_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5 hext6 hext5_pk hext6_pk))))),
                      show a.rt.toNat ≤ rt3.toNat by lia, hroom3⟩,
                    hrt1, ?_, hflat, hns3,
                    henv6.trans (hgeo5.2.2.1.trans (hgeo4.2.2.1.trans
                      (henv3.trans (hkeep.trans henv1))))⟩,
                  rfl, ?_, ?_, ?_, ?_, rfl⟩
                · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
                  rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
                · first | rfl | exact hsaved.2.2.2.2.1
                · first | rfl | exact hsaved.2.2.2.2.2
                · first | rfl | exact hdf
                · first | exact hkept | rfl
                · first | exact h14 | (rw [← hsaved.2.2.2.2.1]; exact h14) | (rw [hsaved.2.2.2.2.1]; exact h14)
                · first | exact h15 | (rw [← hsaved.2.2.2.2.2]; exact h15) | (rw [hsaved.2.2.2.2.2]; exact h15)
                · rw [← hsp]; exact hal16
                · show rt1.toNat + 16 * v3.1.flatten.length ≤ rt3.toNat
                  rw [hflat]; lia
                · show (0#64 : BitVec 64).toNat = ([] : List (List NestFieldKind × Handle)).length
                  rfl
                · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32))).toNat
                      = v3.1.flatten.length
                  rw [hflat, BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                  exact hn
                · show s2.regs.rax.toBitVec
                      = rt1 + BitVec.ofNat 64 (16 * ([] : List (List NestFieldKind × Handle)).length)
                  rw [hax2]; simp
                · first | rfl | trivial | decide
              · show _ ⊨ _
                unfold CM
                rw [hrt6eq] at hm
                rw [show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                  show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                  show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                  show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                  show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                  ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, hax2,
                  show OutsCells rt1 ([] : List (List NestFieldKind × Handle)) = SepProp.emp from rfl,
                  SepProp.emp_sepConj]
                have hrt2b : rt2 = rt1 + BitVec.ofNat 64 (16 * a.a.p.memberCtors.flatten.length) := by
                  apply BitVec.eq_of_toNat_eq
                  have h64 := rt2.isLt
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  lia
                rw [← hrt2', ← hrt2b]
                rw [hpa, ← ro_eq1 hhdr] at hm
                refine Satisfies.mono (entails_trans (sepConj_mono_right (sepConj_mono_right
                  (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                      (sepConj_mono_left (memRegion_entails_roomBytes _ _))))))))))) ?_) hm
                xent
              · show (_ - _) * (2 ^ 64 + 1) + 2 ^ 64 < 2 ^ 130
                have h1 : s.regs.rcx.toBitVec.toNat - s.regs.rdx.toBitVec.toNat ≤ 2 ^ 64 := by
                  have := s.regs.rcx.toBitVec.isLt; lia
                have h2 := Nat.mul_le_mul_right (2 ^ 64 + 1) h1
                lia

end Region

end ConLecheX86.F2.Prove.F11.NestN.Nctx
