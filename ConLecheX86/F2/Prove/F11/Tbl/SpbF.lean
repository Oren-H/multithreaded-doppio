import ConLecheX86.F2.Prove.F11.Tbl.SpbLemmas
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.Spb
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

omit [XHost] in
theorem tag_byte32s (w : BitVec 32) : (BitVec.setWidth 8 w).toNat = w.toNat % 256 := by
  simp [BitVec.toNat_setWidth]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_f {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Tbl.StructProjBodiesCode.code k) (nd : Nat)
    (hbvar : (mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hil : (instLiftK T nd).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hproj : (mkProjK T nd).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (a : IArgs T SpbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts2 T nd a R ra t).Region ((spbKC T nd).Outcome 0 a R ra t) (.f g) := by
  xenter hk
  have hL := hpre.1
  obtain ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hV2, hroom, hlv, hld, hlh, hlvs, hlbs, henv⟩, hkn, hvl, hbl, hdone⟩ := hpre
  obtain ⟨⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, hT, hcty, hnP, hnF, hdal, hdend⟩, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, hwd, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hk64 : g.k < 2 ^ 64 := by lia
  have hnP64 : a.a.nP < 2 ^ 64 := by lia
  have hnF64 : a.a.nF < 2 ^ 64 := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  have e56 : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e56] at hsr hsw
  have hVw : WrOK g.V (4 * (a.a.nP + a.a.nF)) := hra.2.2.2.within (by
    have := g.V.isLt; have := a.rt.isLt; have := hroom.le2
    unfold round8 at hV2
    rw [BitVec.toNat_sub]; lia)
  have hwd' : WrOK a.a.dst (4 * a.a.nF) := hwd
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hB']; exact hka.1.2.1
  have hwf : g.σ.store.WF2 := hrep.1.wf2
  have hao := hrep.1.arena
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlh
  have htag := ConLecheX86.F2.Prove.F11.viewE_tag hao hv
  have hsp := ConLecheX86.F2.Prove.F11.viewE_span hwf hao hv
  have h3 := words_e_ge v
  have hu3 := Node.words_le_units (Node.e v)
  have hidxB : s.regs.r13.toBitVec.toNat < g.x.img.us.length := by simp only [Handle] at *; lia
  simp only [LMem]
  rw [kcells_split hB', ← hbp, ← h12]
  rw [← hbp] at hVw hrt hV2
  rw [← h12] at hwd'
  have hh32 : g.h < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlh
  have hidx1 : s.regs.r13.toBitVec.toNat + 1 < g.x.img.us.length := by simp only [Handle] at *; lia
  have hidx2 : s.regs.r13.toBitVec.toNat + 2 < g.x.img.us.length := by simp only [Handle] at *; lia
  have hlenV : (u32s g.vs ++ g.cv).length = a.a.nP + a.a.nF := by
    rw [List.length_append, List.length_map]; lia
  have hlenD : (u32s g.bs ++ g.cd).length = a.a.nF := by
    rw [List.length_append, List.length_map]; lia
  have hrt2 : a.rt.toNat ≤ g.rt2.toNat := by unfold round8 at hV2; lia
  have hroomJ := room_join (r0 := a.rt) (r2 := g.rt2) hlenV hrt (by unfold round8 at hV2; lia)
  xrun hk
  rotate_left
  ·
    have hb : BitVec.ofNat 64 g.k = BitVec.ofNat 64 a.a.nF := by assumption
    have hkeq : g.k = a.a.nF := by
      have := congrArg BitVec.toNat hb; rwa [ofNat64_toNat hk64, ofNat64_toNat hnF64] at this
    rw [hkeq] at hdone
    have hM := DoneF.last T.I hdone
    have hcd0 : g.cd = [] := List.eq_nil_iff_length_eq_zero.mpr (by lia)
    xend
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T (some g.bs.toArray) g.σ g.x g.φ g.rt2 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM, ⟨rfl, ?_⟩, hrep, hgeo, hka, hext, hφ, hext_pk, hrt2, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · intro bs' hbs' b hb'
      cases hbs'
      rw [List.toList_toArray] at hb'
      exact hlbs b hb'
    · rw [htsp, frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; lia)]
      simp only [spbSig, spbOut, emp_sepConj]
      rw [kcells_split hB', ← h12]
      rw [hcd0, List.append_nil] at hm
      have hm2 := sat_pure_add (p := g.bs.toArray.size = a.a.nF) (by simp only [List.size_toArray]; lia) hm
      have hm3 := sat_weak (B := memRegion a.rt (g.rt2.toNat - a.rt.toNat)) hm2 (by xent) hroomJ
      xsep hm3
  ·
    have hb : (BitVec.setWidth 8 (g.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) == 7#8) =
        false := by assumption
    have hb2 : (BitVec.ofNat 64 g.k == BitVec.ofNat 64 a.a.nF) = false := by assumption
    have hlt : g.k < a.a.nF := by
      rcases Nat.lt_or_ge g.k a.a.nF with h | h
      · exact h
      · exfalso
        have he : g.k = a.a.nF := by lia
        rw [he] at hb2; simp at hb2
    rw [h13] at hb
    have hnp : ∀ ty b, v ≠ .forallE ty b := by
      rintro ty b rfl
      have h8 : BitVec.setWidth 8 (g.x.img.us.getD g.h 0#32) = 7#8 := by
        apply BitVec.eq_of_toNat_eq; rw [tag_byte32s]; exact htag
      rw [h8] at hb; exact absurd hb (by decide)
    have hM := DoneF.notpi T.I hlt hdone (by rw [T.store_eq]; exact hv) hnp
    xend
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T none g.σ g.x g.φ g.rt2 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM, ⟨rfl, fun _ h => by cases h⟩, hrep, hgeo, hka, hext, hφ, hext_pk, hrt2, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [htsp, frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; lia)]
      simp only [spbSig, spbOut, emp_sepConj]
      rw [kcells_split hB', ← h12]
      have hw := words32_region s.regs.r12.toBitVec (u32s g.bs ++ g.cd) (by rw [hlenD]; lia)
      rw [hlenD] at hw
      have hm2 := sat_weak hm (by xent) hw
      have hm3 := sat_weak (B := memRegion a.rt (g.rt2.toNat - a.rt.toNat)) hm2 (by xent) hroomJ
      xsep hm3
  have hb7 : BitVec.setWidth 8 (g.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) = 7#8 := by
    assumption
  have hb2 : (BitVec.ofNat 64 g.k == BitVec.ofNat 64 a.a.nF) = false := by assumption
  have hlt : g.k < a.a.nF := by
    rcases Nat.lt_or_ge g.k a.a.nF with h | h
    · exact h
    · exfalso
      have he : g.k = a.a.nF := by lia
      rw [he] at hb2; simp at hb2
  rw [h13] at hb7
  have h7 : ConLecheX86.Prove.Store.tagOf (.e v) = 7 := by
    rw [← htag]; have := congrArg BitVec.toNat hb7; rw [tag_byte32s] at this; exact this
  obtain ⟨fdom, body, rfl⟩ := (tag7_iff v).mp h7
  have hw1 : g.x.img.us.getD (g.h + 1) 0#32 = BitVec.ofNat 32 fdom ∧ g.x.img.us.getD (g.h + 2) 0#32 = BitVec.ofNat 32 body :=
    ConLecheX86.F2.Prove.F11.viewE_fields hao hv
  obtain ⟨hlfd, hlbd, hfd3, hbd3⟩ := echild2 hwf.toWF hv (Or.inr (Or.inr rfl))
  have hfd32 : fdom < 2 ^ 32 := by simp only [Handle] at *; lia
  have hbd32 : body < 2 ^ 32 := by simp only [Handle] at *; lia
  have hfd : (g.x.img.us.getD (s.regs.r13.toBitVec.toNat + 1) 0#32).toNat = fdom := by
    rw [h13, hw1.1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfd32
  have hfd64 : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.r13.toBitVec.toNat + 1) 0#32)).toNat = fdom := by
    rw [BitVec.toNat_setWidth, hfd]; lia
  have hkn : (BitVec.ofNat 64 g.k + BitVec.ofNat 64 a.a.nP).toNat = g.vs.length := by
    rw [BitVec.toNat_add, ofNat64_toNat hk64, ofNat64_toNat hnP64, hvl]; lia
  have h4 : (BitVec.ofNat 64 g.k + BitVec.ofNat 64 a.a.nP) * 4#64 = BitVec.ofNat 64 (4 * g.vs.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hkn, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have haddr : s.regs.rbp.toBitVec + (BitVec.ofNat 64 g.k + BitVec.ofNat 64 a.a.nP) * 4#64 -
      BitVec.ofNat 64 (4 * g.vs.length) = s.regs.rbp.toBitVec := by
    rw [h4, BitVec.add_sub_cancel]
  have htop : 4 * g.vs.length ≤ (s.regs.rbp.toBitVec + (BitVec.ofNat 64 g.k + BitVec.ofNat 64 a.a.nP) * 4#64).toNat := by
    rw [h4, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold round8 at hV2; have := g.rt2.isLt; lia
  have hVr : RdOK s.regs.rbp.toBitVec (4 * g.vs.length) :=
    RdOK.of_wr (hVw.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia))
  rw [WordList.words32_append s.regs.rbp.toBitVec (u32s g.vs) g.cv]
  xcallK hil with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨fdom, s.regs.rbp.toBitVec + (BitVec.ofNat 64 g.k + BitVec.ofNat 64 a.a.nP) * 4#64, g.vs, 0⟩⟩ : KArgs T.V ILA)
    (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    rw [haddr, kcells_split hB']
    xent
  case h14 => show s.regs.r14.toBitVec = _; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = _; rw [h15]; exact hB
  case hregs => exact ⟨hfd64, rfl, hkn, rfl, hlfd, hlvs, htop, by show 0 < 2 ^ 32; decide⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => show RdOK (_ - _) _; rw [haddr]; exact hVr
  case harea => exact harea'
  case hal => exact hal'
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · xdropL hm'
  case hret =>
    intro s1 b σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hres1' : s1.regs.rax.toBitVec.toNat = b ∧ LiveE σ1.store b := hres1
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    rw [haddr]
    refine wpS_rejoin32 (a := s.regs.rbp.toBitVec) (xs := u32s g.vs) (ys := g.cv) (by xent) ?_
    have hidxD : (BitVec.ofNat 64 g.k).toNat < (u32s g.bs ++ g.cd).length := by
      rw [ofNat64_toNat hk64, hlenD]; exact hlt
    xrun hk
    have hka1 := hka.of_geom hgeo1
    have hext01 : g.σ.store.Ext σ1.store := hext1
    have hext01_pk := hext1_pk
    xcallK hbvar with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨0⟩⟩ : KArgs T.V N1) (frame := F2)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => show s.regs.r14.toBitVec = _; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = _; rw [h15]; exact hB
    case hregs => rfl
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropL hm'
    case hret =>
      intro s2 b0 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hres2' : s2.regs.rax.toBitVec.toNat = b0 ∧ LiveE σ2.store b0 := hres2
      have hext12 : σ1.store.Ext σ2.store := hext2
      have hext12_pk := hext2_pk
      have hwf2 : σ2.store.WF := hrep2.1.wf
      have hb032 : b0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2'.2
      have hka2 := hka1.of_geom hgeo2
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcallK hproj with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.T, g.k, b0⟩⟩ : KArgs T.V ProjA)
        (frame := F3)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => show s.regs.r14.toBitVec = _; rw [h14]; exact hS
      case h15 => show s.regs.r15.toBitVec = _; rw [h15]; exact hB
      case hregs =>
        refine ⟨(zext64_toNat _).trans hbx, ofNat64_toNat hk64, ?_, ?_, hres2'.2, by show g.k < 2 ^ 32; lia⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = b0
          rw [zext64_toNat, BitVec.toNat_setWidth, hres2'.1]; exact Nat.mod_eq_of_lt hb032
        · exact ConLecheX86.Link.isSome_decodeN_ext ((hext.trans hext01).trans hext12) hT
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · xdropL hm'
      case hret =>
        intro s3 av σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hres3' : s3.regs.rax.toBitVec.toNat = av ∧ LiveE σ3.store av := hres3
        have hext23 : σ2.store.Ext σ3.store := hext3
        have hext23_pk := hext3_pk
        have hext03 : g.σ.store.Ext σ3.store := (hext01.trans hext12).trans hext23
        have hext03_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext01.trans hext12) hext23 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext01 hext12 hext01_pk hext12_pk) hext23_pk)
        have hwf3 : σ3.store.WF := hrep3.1.wf
        have hao3 := hrep3.1.arena
        have hv3 : σ3.store.viewE? g.h = some (.forallE fdom body) := hext03.viewE? hv
        have hw3 : x3.img.us.getD (g.h + 1) 0#32 = BitVec.ofNat 32 fdom ∧ x3.img.us.getD (g.h + 2) 0#32 = BitVec.ofNat 32 body :=
          ConLecheX86.F2.Prove.F11.viewE_fields hao3 hv3
        have hsp3 := ConLecheX86.F2.Prove.F11.viewE_span hrep3.1.wf2 hao3 hv3
        have hu33 := Node.words_le_units (Node.e (.forallE fdom body))
        have hka3 := hka2.of_geom hgeo3
        have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by rw [hB']; exact hka3.1.2.1
        have hidxV : (BitVec.ofNat 64 g.k + BitVec.ofNat 64 a.a.nP).toNat < (u32s g.vs ++ g.cv).length := by
          rw [hkn, hlenV]; lia
        have hidxV' : (BitVec.ofNat 64 a.a.nP + BitVec.ofNat 64 g.k).toNat < (u32s g.vs ++ g.cv).length := by
          rw [BitVec.add_comm, hkn, hlenV]; lia
        have h3b := words_e_ge (.forallE fdom body)
        have h12b : s.regs.r13.toBitVec.toNat + 2 < x3.img.us.length := by simp only [Handle] at *; lia
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        rw [kcells_split hB']
        xrun hk
        have hcv0 : 0 < g.cv.length := by lia
        have hcd0 : 0 < g.cd.length := by lia
        have hbody : (BitVec.setWidth 64 (x3.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = body := by
          rw [h13, hw3.2, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbd32]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hbd32 (by decide))
        xcut (.f ⟨g.k + 1, σ3, x3, φ3, g.V, g.rt2, body, g.vs ++ [av], g.bs ++ [b], g.cv.tail, g.cd.tail⟩)
        · refine ⟨⟨htsp, hbx, hbp, h12, hbody, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep3,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T ((hgeo1.trans hgeo2).trans hgeo3)), hka3, hext.trans hext03,
            Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext03 hext_pk hext03_pk), by rw [← hbp]; exact hrt,
            by rw [← hbp]; exact hV2, hroom, ?_, ?_, LiveE.ext hext03 hlbd, ?_, ?_, ((hgeo1.trans hgeo2).trans hgeo3).2.2.1.trans henv⟩, hlt, ?_, ?_,
            DoneF.step T.I hlt hdone (by rw [T.store_eq]; exact hv) hm1 hm2 hm3⟩
          · simp only [List.length_append, List.length_singleton, List.length_tail]; lia
          · simp only [List.length_append, List.length_singleton, List.length_tail]; lia
          · intro v hv'
            rcases List.mem_append.mp hv' with h | h
            · exact LiveE.ext hext03 (hlvs v h)
            · rw [List.mem_singleton.mp h]; exact hres3'.2
          · intro c hc
            rcases List.mem_append.mp hc with h | h
            · exact LiveE.ext hext03 (hlbs c h)
            · rw [List.mem_singleton.mp h]; exact LiveE.ext (hext12.trans hext23) hres1'.2
          · simp only [List.length_append, List.length_singleton]; lia
          · simp only [List.length_append, List.length_singleton]; lia
        · simp only [LMem]
          rw [kcells_split hB', ← hbp, ← h12]
          have hixD : (BitVec.ofNat 64 g.k).toNat = g.bs.length := by rw [ofNat64_toNat hk64, hbl]
          rw [hkn, set_u32s g.vs g.cv hcv0 _ av (lo32_handle hres3'.1), hixD,
            set_u32s g.bs g.cd hcd0 _ b (lo32_handle hres1'.1)] at hm
          rw [ofNat64_succ g.k]
          xsep hm
        · lia

end ConLecheX86.F2.Prove.F11.Tbl.Spb
