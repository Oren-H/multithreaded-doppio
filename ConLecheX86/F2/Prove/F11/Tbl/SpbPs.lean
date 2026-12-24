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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_ps {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Tbl.StructProjBodiesCode.code k) (nd : Nat)
    (hbvar : (mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (a : IArgs T SpbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts2 T nd a R ra t).Region ((spbKC T nd).Outcome 0 a R ra t) (.ps g) := by
  xenter hk
  have hL := hpre.1
  obtain ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hV2, hroom, hlv, hld, hlh, hlvs, hlbs, henv⟩, hkn, hvl, hbs, hdone⟩ := hpre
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
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  have e56 : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e56] at hsr hsw
  have hVw : WrOK g.V (4 * (a.a.nP + a.a.nF)) := hra.2.2.2.within (by
    have := g.V.isLt; have := a.rt.isLt; have := hroom.le2
    unfold round8 at hV2
    rw [BitVec.toNat_sub]; lia)
  simp only [LMem]
  xrun hk
  case ht =>
    have hkeq : g.k = a.a.nP := by
      first
      | (have hb : BitVec.ofNat 64 g.k = BitVec.ofNat 64 a.a.nP := by assumption
         have := congrArg BitVec.toNat hb
         rwa [ofNat64_toNat hk64, ofNat64_toNat hnP64] at this)
      | (have hb : BitVec.ofNat 64 a.a.nP = BitVec.ofNat 64 g.k := by assumption
         have := congrArg BitVec.toNat hb
         rw [ofNat64_toNat hk64, ofNat64_toNat hnP64] at this
         exact this.symm)
    have hd' := hdone
    rw [hkeq] at hd'
    have hdF := DonePs.last T.I hd'
    rw [← hbs] at hdF
    xcut (.f ⟨0, g.σ, g.x, g.φ, g.V, g.rt2, g.h, g.vs, g.bs, g.cv, g.cd⟩)
    · exact ⟨hL, Nat.zero_le _, by rw [hvl, hkeq], by rw [hbs]; rfl, hdF⟩
    · simp only [LMem]
      xsep hm
    · lia
  have hlt : g.k < a.a.nP := by
    rcases Nat.lt_or_ge g.k a.a.nP with h | h
    · exact h
    · exfalso
      have he : g.k = a.a.nP := by lia
      first
      | (have hb : (BitVec.ofNat 64 g.k == BitVec.ofNat 64 a.a.nP) = false := by assumption
         rw [he] at hb; simp at hb)
      | (have hb : (BitVec.ofNat 64 a.a.nP == BitVec.ofNat 64 g.k) = false := by assumption
         rw [he] at hb; simp at hb)
  have hsub : (BitVec.ofNat 64 a.a.nP - BitVec.ofNat 64 g.k).toNat = a.a.nP - g.k := by
    rw [BitVec.toNat_sub, ofNat64_toNat hk64, ofNat64_toNat hnP64]; lia
  have hcv0 : 0 < g.cv.length := by lia
  xcallK hbvar with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.nP - g.k⟩⟩ : KArgs T.V N1)
    (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => show s.regs.r14.toBitVec = _; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = _; rw [h15]; exact hB
  case hregs => exact hsub
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => trivial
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
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hres1' : s1.regs.rax.toBitVec.toNat = v1 ∧ LiveE σ1.store v1 := hres1
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    rw [← hbp] at hVw ⊢
    have hidx : (BitVec.ofNat 64 g.k).toNat < (u32s g.vs ++ g.cv).length := by
      rw [ofNat64_toNat hk64, List.length_append, List.length_map]; lia
    xrun hk
    xcut (.ps ⟨g.k + 1, σ1, x1, φ1, g.V, g.rt2, g.h, g.vs ++ [v1], [], g.cv.tail, g.cd⟩)
    · refine ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep1,
        ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt,
        hV2, hroom, ?_, ?_, LiveE.ext hext1 hlh, ?_, by simp, hgeo1.2.2.1.trans henv⟩, hlt, by simp [hvl], rfl, DonePs.step T.I hlt hdone hm1⟩
      · simp only [List.length_append, List.length_singleton, List.length_tail]; lia
      · rw [hbs] at hld; simpa using hld
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact LiveE.ext hext1 (hlvs v h)
        · rw [List.mem_singleton.mp h]; exact hres1'.2
    · simp only [LMem]
      have hix : (BitVec.ofNat 64 g.k).toNat = g.vs.length := by rw [ofNat64_toNat hk64, hvl]
      rw [hix, set_u32s g.vs g.cv hcv0 _ v1 (lo32_handle hres1'.1), hbs, hbp] at hm
      rw [ofNat64_succ g.k]
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F11.Tbl.Spb
