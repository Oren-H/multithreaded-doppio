import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLoops2
import ConLecheX86.F2.Prove.F11.Blk.RbLoopsLib2
import ConLecheX86.Prove.F9.LpsEq
import X86WP.Mech.CallRoom
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)
open ConLecheX86.F2.Prove.F11.Blk.RbCut
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.Blk.RbLoops
open_if_ns ConLecheX86.Prove.F11.Blk.RbLoops ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- An entailment applied to one part of a memory assertion (the rest framed). -/
theorem sat_lend {m : DataMem} {P A A' F : SepProp} (hm : m ⊨ P) (hP : P ⊢ A ∗ F) (hA : A ⊢ A') :
    m ⊨ A' ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_left hA)) hm

/-- The TYPE formers of a decoded BLOCK entry are `nT`. -/
theorem cvTs_len {T : TierI} (a : IArgs T RbA) (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) :
    (cvTs a).length = a.a.nT := by
  obtain ⟨hl, hk, -, -⟩ := blockAt_counts hblk
  obtain ⟨q, hq, h1, -, -⟩ := split_kinds a.a.block a.a.nT a.a.nC a.a.nR hl hk
  simp only [cvTs, parts, hq, Option.getD_some]
  exact h1

/-- A give-up's memory: every part but the frame `R` dropped into `anyHeap`. -/
theorem sat_anyR {m : DataMem} {P F R : SepProp} (hm : m ⊨ P) (hP : P ⊢ R ∗ F) : m ⊨ anyHeap ∗ R := by
  refine SepProp.Satisfies.mono (SepProp.entails_trans hP ?_) hm
  rw [sepConj_comm]; exact sepConj_mono_left (SepProp.entails_anyHeap _)

/-- A copy of a list of BLOCK given back, its cells as `lps_take` leaves them (count cell, then the handles). -/
theorem lps_give' (b : Blk) {L : BitVec 64} {lps : List Handle} (h : b.LpsL L lps) (htop : b.top ≤ b.bw.length) :
    (b.bb ↦₆₄ᵣ* b.bw) ∗ ((L ↦₃₂ᵣ BitVec.ofNat 32 lps.length) ∗ ((L + 4#64) ↦₃₂ᵣ* lpsCells lps)) ⊢
      (b.bb ↦₆₄ᵣ* b.bw) := by
  have := lps_give b h htop
  rwa [lpsList_eq] at this

theorem lpsL_lt {b : Blk} {L : BitVec 64} {lps : List Handle} (h : b.LpsL L lps) :
    lps.length < 2 ^ 32 ∧ ∀ x ∈ lps, x < 2 ^ 32 := by
  obtain ⟨l, -, hl⟩ := h
  exact lpsAt_lt hl

theorem setWidth_ofNat32 {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section RTl

variable [XHost] {T : TierI} {nd : Nat}

set_option maxHeartbeats 8000000 in
theorem r_tl {kk : Nat} (hk : XInfixAt RbCode.code kk)
    (hle : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (ns : List Nat) (w : W T) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.tl i ns w) := by
  xenter hk
  have hfx := hpre.toFx
  obtain ⟨hargs, hacc0⟩ := hfx.ent
  obtain ⟨-, -, ⟨⟨-, -, -, -, hblk, htopl, hnw, hlive⟩, -⟩, hrep, -, -, hneed, -⟩ := hargs
  obtain ⟨-, hroomacc, ⟨hbacc, -⟩, harea⟩ := hacc0
  have hnT0 := hfx.nT0
  have hle0 := hpre.le
  have hfit := hfx.fit
  have hroom := hfx.room.le2
  have hnT16 : a.a.nT < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hmwl : w.mw.length = 5 * a.a.nT := hpre.ms.1
  have hhdl : w.hdr.length = 9 := hpre.hdr.len
  have hWr := hroomacc.2.2.2
  have hr12 : s.regs.r12.toBitVec = msA a + BitVec.ofNat 64 (8 * (5 * i)) := by
    rw [hpre.r12]; congr 2; omega
  have hr12o : s.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (72 + 40 * i) := by
    rw [hr12]; simp only [msA]; rw [add_ofNat]; congr 2; omega
  have hrbx : s.regs.rbx.toBitVec = a.rt := hpre.rbx
  have hrbpN : s.regs.rbp.toBitVec.toNat = a.a.nT - i := by
    rw [hpre.rbp, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hround : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; omega
  have hRh : RdOK s.regs.rbx.toBitVec 72 := by
    rw [hrbx]; have := (RdOK.of_wr hWr).sub 0 72 (by omega); simpa using this
  simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList] at hmem ⊢
  rw [← words_join (msA a) w.mw (5 * i) (by omega), ← hr12,
    show (hA a ↦₆₄* w.hdr) = (s.regs.rbx.toBitVec ↦₆₄* w.hdr) by rw [hrbx]] at hmem ⊢
  by_cases hi : i < a.a.nT
  ·
    have hcvl := cvTs_len a hblk
    obtain ⟨cv, hcv⟩ : ∃ cv, (cvTs a)[i]? = some cv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hmsw := hpre.ms.2 i cv hi hcv
    have hL0 := hpre.hdr.lps
    have hLi : a.a.b.LpsL ((w.mw.drop (5 * i)).getD 3 0#64) cv.levelParams := by
      rw [drop_getD]; exact hmsw.lps
    have hR12 : RdOK s.regs.r12.toBitVec 40 := by
      rw [hr12o]; exact (RdOK.of_wr hWr).sub _ 40 (by omega)
    have hdl2 : (w.mw.drop (5 * i)).length = 5 * a.a.nT - 5 * i := by rw [List.length_drop, hmwl]
    have hRL0 := lps_rd a.a.b hL0 htopl hbacc
    have hRLi := lps_rd a.a.b hLi htopl hbacc
    refine wpS_conseq (fun m hm => sat_lend (sat_lend hm (by xent) (lps_take a.a.b hL0 htopl)) (by xent)
      (lps_take a.a.b hLi htopl)) ?_
    simp only [lpsList_eq]
    have hl0 := lpsL_lt hL0
    have hli := lpsL_lt hLi
    simp only [rbSig] at hneed
    have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
      have h1 := congrArg BitVec.toNat hfx.sp
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      have := s.regs.rsp.toBitVec.isLt
      have := harea.2.1
      omega
    have hal := hfx.al
    have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := a.lo.isLt; omega
    have hstk0 : StackAt 0 (t.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
      (harea.below (n := 80) (by omega)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    have e80 : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8 := by
      rw [hfx.sp]; bv_omega
    xrun hk
    ·
      exfalso
      rename_i hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, hrbpN, BitVec.toNat_ofNat] at this
      omega
    xcallRe hle with (⟨w.hdr.getD 4 0#64 + 4#64, (w.mw.drop (5 * i)).getD 3 0#64 + 4#64, lpsCells (lps0 a),
      lpsCells cv.levelParams⟩ : ConLecheX86.Prove.F9.LpsEq.Args)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [Reg64s.get64, ConLecheX86.Prove.F9.LpsEq.lpsEqC]
      rw [hlo']
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hfx.df
    case hargs =>
      refine ⟨rfl, ?_, rfl, ?_, by simp; omega, by simp; omega⟩
      · show BitVec.setWidth 64 (BitVec.ofNat 32 (lps0 a).length) = _
        rw [lpsCells_length, setWidth_ofNat32 hl0.1]
      · show BitVec.setWidth 64 (BitVec.ofNat 32 cv.levelParams.length) = _
        rw [lpsCells_length, setWidth_ofNat32 hli.1]
    case hacc =>
      refine ⟨?_, ?_⟩
      · show RdOK (w.hdr.getD 4 0#64 + 4#64) (4 * (lpsCells (lps0 a)).length)
        rw [lpsCells_length]; exact hRL0.sub 4 _ (by omega)
      · show RdOK ((w.mw.drop (5 * i)).getD 3 0#64 + 4#64) (4 * (lpsCells cv.levelParams).length)
        rw [lpsCells_length]; exact hRLi.sub 4 _ (by omega)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [← e80]; exact hstk0
    case hend =>
      intro ra' a' s' hg _
      exact hg.elim
    case hret =>
      intro s' hres
      obtain ⟨hrax, -⟩ := hres
      simp only [Reg64s.get64]
      rw [hlo']
      have hrax' : s'.regs.rax.toBitVec =
          if lpsCells (lps0 a) = lpsCells cv.levelParams then 1#64 else 0#64 := hrax
      xrun hk
      ·
        xend
        exact ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject hfx.r14 hfx.r15 rfl hfx.kept
          (sat_anyR hm (by xent))
      ·
        rename_i hnz
        have heq : lpsCells (lps0 a) = lpsCells cv.levelParams := by
          by_cases hne : lpsCells (lps0 a) = lpsCells cv.levelParams
          · exact hne
          · rw [hrax', if_neg hne] at hnz
            simp at hnz
        have hlpeq : cv.levelParams = lps0 a := lpsCells_inj hli.2 hl0.2 heq.symm
        have hi1 : i + 1 ≤ a.a.nT := by omega
        xcut (.tl (i + 1) ns w)
        · refine
            { toCntPre :=
                { toFx := { hfx with df := rfl }, rbx := hpre.rbx, hdr := hpre.hdr, ms := hpre.ms,
                  nidx := hpre.nidx, nm := hpre.nm, rs := hpre.rs, cnt := hpre.cnt },
              le := hi1, rbp := ?_, r12 := ?_, tl := ?_ }
          · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32) =
              BitVec.ofNat 64 (a.a.nT - (i + 1))
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hrbpN]
            omega
          · show s.regs.r12.toBitVec + 40#64 = msA a + BitVec.ofNat 64 (40 * (i + 1))
            rw [hpre.r12, add_ofNat, show 40 * (i + 1) = 40 * i + 40 by omega]
          · have htl := hpre.tl
            unfold TlUpTo at htl ⊢
            rw [List.take_add_one, hcv]
            simp [List.all_append, htl, hlpeq]
        · simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC] at hm
          have hm2 := sat_lend hm (by xent) (lps_give' a.a.b hL0 htopl)
          have hm3 := sat_lend hm2 (by xent) (lps_give' a.a.b hLi htopl)
          rw [hr12, words_join (msA a) w.mw (5 * i) (by omega), show s.regs.rbx.toBitVec = hA a from hrbx] at hm3
          simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList]
          xsep hm3
        · show 10 * ph + (a.a.nT - (i + 1)) < 10 * ph + (a.a.nT - i)
          omega
  ·
    have hiT : i = a.a.nT := by omega
    xrun hk
    · subst hiT
      xcut (.tlEnd ns w)
      · exact { hpre with }
      · rw [hr12, words_join (msA a) w.mw (5 * a.a.nT) (by omega), show s.regs.rbx.toBitVec = hA a from hrbx] at hm
        simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList]
        xsep hm
      · show 9 * ph < 10 * ph + (a.a.nT - a.a.nT)
        simp only [ph]; omega
    ·
      exfalso
      rename_i hnz
      have hz : BitVec.setWidth 32 s.regs.rbp.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, hrbpN, BitVec.toNat_ofNat]
        omega
      rw [hz] at hnz
      simp at hnz

end RTl

end ConLecheX86.F2.Prove.F11.Blk.RbLoops
