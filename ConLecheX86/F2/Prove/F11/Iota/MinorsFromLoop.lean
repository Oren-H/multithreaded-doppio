import ConLecheX86.F2.Prove.F11.Iota.MinorsFromCuts
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.MinorsFromLoop
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_ex wpS_sat_pure wpS_sat_ent callEntry_r14' callEntry_rdi
  callEntry_rdi' callEntry_r15' end_any')

/-- `xcallKW hc with y (frame := f)`: a call to an `ibKW` function (`wpS_callKW`), the goals named by its
hypotheses (as `xcallI`). -/
syntax "xcallKW2 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKW2 $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callKW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

variable [XHost] (T : TierI)

omit [XHost] in
/-- The answer's cells: the buffer as words. -/
theorem out_of_cells (a : IArgs T MF) (L : List Nat) (cs : List (BitVec 32)) (X : BitVec 64)
    (hX : X = a.rt) (hLn : L.length ≤ a.a.pre.length) (hcsl : cs.length = 2 * nW T a)
    (hcsv : ∀ j (hj : j < L.length), (cs.getD j 0#32).toNat = L[j]) (hal : a.rt.toNat % 8 = 0)
    (ht : (top1 T a).toNat = a.rt.toNat + 8 * nW T a) :
    X86WP.Heap.pointsToWords32 a.rt cs ⊢ ∃∗ ws : List (BitVec 64), ⌜X = a.rt ∧
      ws.length = (a.a.pre.length + 1) / 2 ∧ SegList a.rt ws a.rt.toNat L⌝ ∗ RoomWords a.rt (top1 T a) ws := by
  have he : cs.length % 2 = 0 := by rw [hcsl]; omega
  have hpl : (ConLecheX86.Prove.F11.Iota.MinorsFrom.pair32 cs).length = nW T a := by rw [ConLecheX86.Prove.F11.Iota.MinorsFrom.pair32_length, hcsl]; omega
  refine entails_trans ?_ (sepExists_intro (ConLecheX86.Prove.F11.Iota.MinorsFrom.pair32 cs))
  unfold RoomWords
  rw [pure_sepConj_of_true ⟨hX, hpl, ⟨fun _ => ⟨Nat.le_refl _, by omega, by rw [hpl]; simp only [nW] at hcsl ⊢; omega⟩,
    fun j hj => by rw [Nat.sub_self, Nat.zero_div, Nat.zero_add, ConLecheX86.Prove.F11.Iota.MinorsFrom.segU32_pair cs j (by simp only [nW] at hcsl; omega) he]; exact hcsv j hj⟩⟩,
    pure_sepConj_of_true (by rw [ht, hpl])]
  rw [ConLecheX86.Prove.F11.Iota.MinorsFrom.words32_pair cs a.rt he]
  exact entails_refl _

set_option maxHeartbeats 20000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele"))
    (a : IArgs T MF) (R : SepProp) (ra : Int64) (t : MachineData) (q : Nat) (L : List Nat)
    (cs : List (BitVec 32)) (xc : KImg T.V) (φc : Nat) (w : BitVec 64) :
    (cuts T nd a R ra t).Region ((minorsFromXC T nd).Outcome 0 a R ra t) (.loop q L cs xc φc w) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, hqn, hLq, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hdone, hrep, hgeo, hka, henv, hφ, hφ_pk, hcsl, hcsv, hrl, hroom1⟩ := hpre
  obtain ⟨⟨-, -, ⟨⟨hdi, hsi, hdx, hseg, hlive⟩, hal4, hn32⟩, -, hφt, hlim, hneed, hroom0⟩, -⟩ := id hargs
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have hrl64 : a.rt.toNat + 8 * nW T a < 2 ^ 64 := Nat.lt_of_le_of_lt hrl a.rl.isLt
  have ht1 : (top1 T a).toNat = a.rt.toNat + 8 * nW T a := by
    show (a.rt + BitVec.ofNat 64 (8 * nW T a)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nW T a) (by omega),
      Nat.mod_eq_of_lt hrl64]
  simp only [loopMem] at hmem ⊢
  xrunH hk
  case ht =>
    rename_i hge
    have hq : q = a.a.pre.length := by
      have h' : ¬ (s.regs.rbx.toBitVec.toNat < s.regs.r13.toBitVec.toNat) := by simpa [BitVec.ult] using hge
      omega
    subst hq
    xend
    have hmod := @Done.last T.I _ _ _ _ hdone
    refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T L a.σ xc φc (top1 T a) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨⟨hmod, ?_, hrep, hgeo, hka, Store.Ext.refl _, hφ, hφ_pk, by rw [ht1]; omega, hroom1⟩, henv⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · show (BitVec.ofNat 64 L.length).toNat = L.length
      rw [BitVec.toNat_ofNat]; omega
    · rw [htsp, ConLecheX86.Prove.F11.Iota.MinorsFrom.frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; omega)]
      show m ⊨ _
      dsimp only [ConLecheX86.Prove.F11.Iota.MinorsFrom.sigMFX, sigMF0]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (out_of_cells T a L cs _ rfl (by omega) hcsl hcsv hroom0.al_top ht1)))))))) ?_
      have h1 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr (s.regs.rsp.toBitVec + 56#64) ra.toBitVec hm (by xent)
      have h2 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr (s.regs.rsp.toBitVec + 48#64) t.regs.rbx.toBitVec h1 (by xent)
      have h3 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr (s.regs.rsp.toBitVec + 40#64) t.regs.rbp.toBitVec h2 (by xent)
      have h4 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr (s.regs.rsp.toBitVec + 32#64) t.regs.r12.toBitVec h3 (by xent)
      have h5 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr (s.regs.rsp.toBitVec + 24#64) t.regs.r13.toBitVec h4 (by xent)
      have h6 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr (s.regs.rsp.toBitVec + 16#64) w h5 (by xent)
      have h7 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr (s.regs.rsp.toBitVec + 8#64) (BitVec.ofNat 64 L.length) h6 (by xent)
      have h8 := ConLecheX86.Prove.F11.Iota.MinorsFrom.sat_pts_mr s.regs.rsp.toBitVec a.rt h7 (by xent)
      xsep h8
  case h.hf =>
    rename_i hlt
    have hq : q < a.a.pre.length := by
      have h' : s.regs.rbx.toBitVec.toNat < s.regs.r13.toBitVec.toNat := by simpa [BitVec.ult] using hlt
      omega
    have hne : a.a.pre ≠ [] := fun h => by rw [h] at hq; exact absurd hq (Nat.not_lt_zero _)
    obtain ⟨hbP, -, hPin⟩ := hseg.1 hne
    have hrel := hal4 hne
    have hk0 : (a.a.P - a.a.base.toNat) / 4 + a.a.pre.length ≤ 2 * a.a.ws.length := by omega
    rw [ConLecheX86.Prove.F11.Iota.MinorsFrom.pre_split a.a.base s.regs.r12.toBitVec a.a.ws ((a.a.P - a.a.base.toNat) / 4) (by omega)
      (by rw [hr12]; omega)]
    have hb : s.regs.rbx.toBitVec.toNat < ((ConLecheX86.Prove.F11.Iota.MinorsFrom.unpair64 a.a.ws).drop ((a.a.P - a.a.base.toNat) / 4)).length := by
      rw [List.length_drop, ConLecheX86.Prove.F11.Iota.MinorsFrom.unpair64_length]; omega
    have hdq : (((ConLecheX86.Prove.F11.Iota.MinorsFrom.unpair64 a.a.ws).drop ((a.a.P - a.a.base.toNat) / 4)).getD s.regs.rbx.toBitVec.toNat 0#32).toNat =
        a.a.pre[q] := by
      rw [hrbx, ConLecheX86.Prove.F11.Iota.MinorsFrom.drop_getD _ _ _ (by omega)]; exact hseg.2 q hq
    have hI : ILaw T.I := ⟨T.store_eq, T.isEquivL_eq⟩
    have hwf := hrep.1.wf
    have hwf2 := hrep.1.wf2
    have hlq : LiveE a.σ.store a.a.pre[q] := hlive _ (List.getElem_mem hq)
    have hd32 : a.a.pre[q] < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlq
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    have hrdq : RdOK (s.regs.r12.toBitVec + s.regs.rbx.toBitVec * 4#64) 4 := by
      have h := hxa.sub (a.a.P - a.a.base.toNat + 4 * q) 4 (by omega)
      have e : a.a.base + BitVec.ofNat 64 (a.a.P - a.a.base.toNat + 4 * q) =
          s.regs.r12.toBitVec + s.regs.rbx.toBitVec * 4#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr12, hrbx]
        have := a.a.base.isLt
        omega
      rwa [e] at h
    xrunH hk
    xcallKW2 hpt with (⟨a.S, a.B, a.fe, xc, a.σ, φc, a.lo, a.lim, a.rb, top1 T a, a.rl, ⟨a.a.pre[q]⟩⟩ :
        IArgs T PT) (frame := F1)
    case hmem =>
      delta IAt sigPT
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, hlq⟩
      show (BitVec.setWidth 64 (((ConLecheX86.Prove.F11.Iota.MinorsFrom.unpair64 a.a.ws).drop ((a.a.P - a.a.base.toNat) / 4)).getD
        s.regs.rbx.toBitVec.toNat 0#32)).toNat = a.a.pre[q]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hdq]
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom1
    case hw => trivial
    case hacc => exact hka
    case hracc => exact hra.mono (by rw [ht1]; omega) (by rw [ht1]; omega)
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1' henv1
      rcases v with ⟨t1, b⟩
      obtain ⟨hσ1, hlb, ht1F⟩ := piTele_ok (I := T.I) hI coreWalkFuel hwf hlq hM1
      subst hσ1
      obtain ⟨hrax1, hrdx1, -⟩ := hres1
      refine wpS_sat_pure (by
        conv =>
          lhs
          delta IAt sigPT
          dsimp only
          simp only [sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hrt => ?_)
      subst hrt
      xrunH hk
      have hb32 : b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
      have hlo2 : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      xcallRe hsl with (⟨a.σ.store, x1.img, b⟩ : ConLecheX86.F2.Prove.F5.Spine.SpArgs)
      case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
      case hroom => omega
      case hD => omega
      case hmem =>
        simp only [Reg64s.get64, ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry_r15']
        rw [hlo2]
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [show s.regs.r15.toBitVec = a.B by rw [h15]; exact hB]
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hargs =>
        refine ⟨hrep1.1, hlb, ?_⟩
        have hd1 : s1.regs.rdx.toBitVec.toNat = b := hrdx1
        show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat = b
        simp only [BitVec.toNat_setWidth]
        rw [hd1, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt (Nat.lt_trans hb32 (by decide))]
      case hacc =>
        have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
          rw [h15, hB]; exact RdOK.of_wr hka1.1.2.1
        exact hBw
      case hstk =>
        simp only [Reg64s.get64]
        exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)
      case hend =>
        intro ra' a' s' hg _
        exact hg.elim
      case hret =>
        intro s2 hres2
        obtain ⟨kk, hh, hnum, hfn, hrax2, hrdx2, hvh⟩ := hres2
        have hd2 : s2.regs.rdx.toBitVec.toNat = hh := hrdx2
        obtain ⟨vh, hvh'⟩ := Option.isSome_iff_exists.mp hvh
        have hwf1 := hrep1.1.wf
        have har := hrep1.1.arena
        have hT8 := F2.Prove.F11.Iota.RecOf.tag8n (us := x1.img.us) hd2
          (F2.Prove.F11.Iota.RecOf.tag_v har hvh')
        have hsA := F2.Prove.F11.Iota.RecOf.span_e hrep1.1.wf2 hvh'
        have hlen := har.len
        have hj : s2.regs.rdx.toBitVec.toNat + 3 ≤ x1.img.us.length := by
          have h3 := ConLecheX86.Prove.F11.WalkPureAux.words_e_ge vh
          have h3u := Node.words_le_units (Node.e vh)
          simp only [Handle] at hsA; omega
        have hBr : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
          rw [h15, hB]; exact RdOK.of_wr hka1.1.2.1
        have hq' : a.a.pre[q]? = some a.a.pre[q] := List.getElem?_eq_getElem hq
        have hbF : b < 3 * coreWalkFuel := ConLecheX86.Prove.F11.WalkPureAux.lt_fuel hb32
        have hmq := isMinorAt_run (I := T.I) hI (mot := a.a.mot) hq' hM1 hwf hbF hfn hvh'
        have hdone' := Done.step (I := T.I) hq hmq hdone
        have hgeo' := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1
        have henv' : x1.env = a.x.env := henv1.trans henv
        have hφ' : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
        have hφ'_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img x1.img :=
          ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.refl _) hext1 hφ_pk hext1_pk
        simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, Reg64s.get64, callEntry_r15', MachineData.noMem]
        by_cases hbv : ∃ m, vh = .bvar m
        · obtain ⟨m, rfl⟩ := hbv
          have hT1 : BitVec.setWidth 8 (x1.img.us.getD s2.regs.rdx.toBitVec.toNat 0#32) = 1#8 := by
            rw [hT8]; rfl
          have hF6 : s2.regs.rdx.toBitVec.toNat + 6 ≤ x1.img.us.length := by
            have h3 := ConLecheX86.Prove.F11.WalkPureAux.words_e_ge (.bvar m)
            have hu : (Node.e (.bvar m)).units = 2 * (Node.e (.bvar m)).words := by unfold Node.units; rfl
            simp only [Handle] at hsA; omega
          have hF : u64At x1.img.us (s2.regs.rdx.toBitVec.toNat + 2) = BitVec.ofNat 64 m := by
            rw [hd2]; exact F2.Prove.F11.Iota.RecOf.fields_v har hvh'
          have hm16 : m < 2 ^ 16 := ConLecheX86.Prove.F11.Iota.MinorsFrom.bvar_fits hwf1 hvh'
          have hr1 : s1.regs.rax.toBitVec.toNat = t1 := hrax1
          have ht4 : t1 ≤ 4000000000 := ht1F
          have hnw : nW T a = (a.a.pre.length + 1) / 2 := rfl
          have hLn : L.length < cs.length := by rw [hcsl, hnw]; omega
          have hLi : (BitVec.ofNat 64 L.length).toNat = L.length := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hbL : (BitVec.ofNat 64 L.length).toNat < cs.length := by rw [hLi]; exact hLn
          have hwr : WrOK (a.rt + BitVec.ofNat 64 L.length * 4#64) 4 := by
            have h := hra.2.2.2.sub (4 * L.length) 4 (by rw [hnw] at hrl; omega)
            have e : BitVec.ofNat 64 (4 * L.length) = BitVec.ofNat 64 L.length * 4#64 := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
              omega
            rwa [e] at h
          xrunH hk
          ·
            rename_i _ hge2
            have hmge : ¬ a.a.mot < q := by
              have : ¬ s.regs.rbp.toBitVec.toNat < s.regs.rbx.toBitVec.toNat := by simpa [BitVec.ult] using hge2
              omega
            have hmF : ConLecheX86.Prove.F11.Iota.MinorsFrom.minB a.a.mot q t1 (.bvar m) = false := by simp [ConLecheX86.Prove.F11.Iota.MinorsFrom.minB, hmge]
            rw [hmF] at hdone'
            xcut (.loop (q + 1) L cs x1 φ1 s1.regs.rax.toBitVec)
            · unfold LoopRegs
              refine ⟨htsp, ?_, hrbp, hr12, hr13, hq, by omega, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
                hal, by simpa only [Bool.false_eq_true, ↓reduceIte] using hdone', hrep1, hgeo', hka1, henv', hφ', hφ'_pk, hcsl,
                hcsv, hrl, hroom1⟩
              show (s.regs.rbx.toBitVec + 1#64).toNat = q + 1
              rw [BitVec.toNat_add, hrbx, BitVec.toNat_ofNat]
              have : q + 1 < 2 ^ 64 := by omega
              simp only [Nat.reducePow, Nat.reduceMod] at this ⊢; omega
            · rw [hlo2, h15, hB] at hm
              simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
              rw [ConLecheX86.Prove.F11.Iota.MinorsFrom.pre_split a.a.base s.regs.r12.toBitVec a.a.ws ((a.a.P - a.a.base.toNat) / 4) (by omega)
                (by rw [hr12]; omega)]
              xsep hm
            · show a.a.pre.length - (q + 1) < a.a.pre.length - q
              omega
          ·
            rename_i _ hlt2 hneq
            have hmlt : a.a.mot < q := by
              have : s.regs.rbp.toBitVec.toNat < s.regs.rbx.toBitVec.toNat := by simpa [BitVec.ult] using hlt2
              omega
            rw [hF] at hneq
            have hnm : m ≠ t1 + (q - 1 - a.a.mot) := fun h =>
              ne_of_beq_false hneq ((ConLecheX86.Prove.F11.Iota.MinorsFrom.idx_eq_iff _ _ _ t1 q a.a.mot m hr1 hrbx hrbp hmlt ht4 (by omega) hm16).2 h)
            have hmF : ConLecheX86.Prove.F11.Iota.MinorsFrom.minB a.a.mot q t1 (.bvar m) = false := by
              simp only [ConLecheX86.Prove.F11.Iota.MinorsFrom.minB, hmlt, ↓reduceIte]; exact beq_false_of_ne hnm
            rw [hmF] at hdone'
            xcut (.loop (q + 1) L cs x1 φ1 s1.regs.rax.toBitVec)
            · unfold LoopRegs
              refine ⟨htsp, ?_, hrbp, hr12, hr13, hq, by omega, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
                hal, by simpa only [Bool.false_eq_true, ↓reduceIte] using hdone', hrep1, hgeo', hka1, henv', hφ', hφ'_pk, hcsl,
                hcsv, hrl, hroom1⟩
              show (s.regs.rbx.toBitVec + 1#64).toNat = q + 1
              rw [BitVec.toNat_add, hrbx, BitVec.toNat_ofNat]
              have : q + 1 < 2 ^ 64 := by omega
              simp only [Nat.reducePow, Nat.reduceMod] at this ⊢; omega
            · rw [hlo2, h15, hB] at hm
              simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
              rw [ConLecheX86.Prove.F11.Iota.MinorsFrom.pre_split a.a.base s.regs.r12.toBitVec a.a.ws ((a.a.P - a.a.base.toNat) / 4) (by omega)
                (by rw [hr12]; omega)]
              xsep hm
            · show a.a.pre.length - (q + 1) < a.a.pre.length - q
              omega
          ·
            rename_i _ hlt2 heq
            have hmlt : a.a.mot < q := by
              have : s.regs.rbp.toBitVec.toNat < s.regs.rbx.toBitVec.toNat := by simpa [BitVec.ult] using hlt2
              omega
            rw [hF] at heq
            have hmatch := (ConLecheX86.Prove.F11.Iota.MinorsFrom.idx_eq_iff _ _ _ t1 q a.a.mot m hr1 hrbx hrbp hmlt ht4 (by omega) hm16).1 heq
            have hmT : ConLecheX86.Prove.F11.Iota.MinorsFrom.minB a.a.mot q t1 (.bvar m) = true := by simp [ConLecheX86.Prove.F11.Iota.MinorsFrom.minB, hmlt, hmatch]
            rw [hmT] at hdone'
            xcut (.loop (q + 1) (L ++ [q]) (cs.set L.length (BitVec.setWidth 32 s.regs.rbx.toBitVec)) x1 φ1
              s1.regs.rax.toBitVec)
            · unfold LoopRegs
              refine ⟨htsp, ?_, hrbp, hr12, hr13, hq, by simp only [List.length_append, List.length_singleton]; omega,
                h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, by simpa only [↓reduceIte] using hdone',
                hrep1, hgeo', hka1, henv', hφ', hφ'_pk, by rw [List.length_set]; exact hcsl,
                ConLecheX86.Prove.F11.Iota.MinorsFrom.csv_snoc cs L q hLn hcsv _ ?_, hrl, hroom1⟩
              · show (s.regs.rbx.toBitVec + 1#64).toNat = q + 1
                rw [BitVec.toNat_add, hrbx, BitVec.toNat_ofNat]
                have : q + 1 < 2 ^ 64 := by omega
                simp only [Nat.reducePow, Nat.reduceMod] at this ⊢; omega
              · rw [BitVec.toNat_setWidth, hrbx]; exact Nat.mod_eq_of_lt (by omega)
            · rw [hlo2, h15, hB] at hm
              have h8 : BitVec.ofNat 64 L.length + 1#64 = BitVec.ofNat 64 (L ++ [q]).length := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, List.length_singleton]
                omega
              rw [h8, hLi] at hm
              simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
              rw [ConLecheX86.Prove.F11.Iota.MinorsFrom.pre_split a.a.base s.regs.r12.toBitVec a.a.ws ((a.a.P - a.a.base.toNat) / 4) (by omega)
                (by rw [hr12]; omega)]
              xsep hm
            · show a.a.pre.length - (q + 1) < a.a.pre.length - q
              omega
        · have hne : Store.tagOf (.e vh) ≠ 1 := by
            intro h; apply hbv; cases vh <;> simp [Store.tagOf] at h ⊢
          have hT : BitVec.setWidth 8 (x1.img.us.getD s2.regs.rdx.toBitVec.toNat 0#32) ≠ 1#8 :=
            F2.Prove.F11.Iota.RecOf.ne8 hT8 1 ⟨hne, by cases vh <;> simp only [Store.tagOf] <;> omega,
              by decide⟩
          have hmF : ConLecheX86.Prove.F11.Iota.MinorsFrom.minB a.a.mot q t1 vh = false := by
            cases vh <;> first | rfl | exact absurd ⟨_, rfl⟩ hbv
          rw [hmF] at hdone'
          xrunH hk
          xcut (.loop (q + 1) L cs x1 φ1 s1.regs.rax.toBitVec)
          · unfold LoopRegs
            refine ⟨htsp, ?_, hrbp, hr12, hr13, hq, by omega, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
              hal, by simpa only [Bool.false_eq_true, ↓reduceIte] using hdone', hrep1, hgeo', hka1, henv', hφ', hφ'_pk, hcsl,
              hcsv, hrl, hroom1⟩
            show (s.regs.rbx.toBitVec + 1#64).toNat = q + 1
            rw [BitVec.toNat_add, hrbx, BitVec.toNat_ofNat]
            have : q + 1 < 2 ^ 64 := by omega
            simp only [Nat.reducePow, Nat.reduceMod] at this ⊢; omega
          · rw [hlo2, h15, hB] at hm
            simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            rw [ConLecheX86.Prove.F11.Iota.MinorsFrom.pre_split a.a.base s.regs.r12.toBitVec a.a.ws ((a.a.P - a.a.base.toNat) / 4) (by omega)
              (by rw [hr12]; omega)]
            xsep hm
          · show a.a.pre.length - (q + 1) < a.a.pre.length - q
            omega

/-! ## The result -/

theorem mf_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")) :
    (minorsFromXC T nd).Meets 0 (Kraken.Labels.label! "ib_minors_from") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd hal x R ra t
         | .loop q L cs xc φc w => r_loop T hk nd hsl hpt x R ra t q L cs xc φc w)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

theorem ib_minors_from_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k)
    (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")) :
    (minorsFromXC T nd).Meets 0 (Kraken.Labels.label! "ib_minors_from") :=
  mf_meets_code T (code_eq_text ▸ hk) nd hal hsl hpt

end ConLecheX86.F2.Prove.F11.Iota.MinorsFrom

namespace ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

theorem ib_minors_from_meetsC [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")) :
    (minorsFromC T nd).Meets 0 (Kraken.Labels.label! "ib_minors_from") :=
  ib_minors_from_meets T hk nd hal hsl hpt

end ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
