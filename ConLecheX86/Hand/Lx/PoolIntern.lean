import ConLecheX86.Hand.Lx.PoolInternAppend
import ConLecheX86.Hand.Lx.PoolInternNpc

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx.PoolIntern

variable [XHost]

section regions

variable {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (a : PIA) (hf : Facts a)
  (hdx : a.t.regs.rdx.toBitVec.toNat = a.n)
include hk hf hdx

theorem r_nh (i : Nat) : (cuts a).Region (post a) (.nh i) := by
  xenter hk
  obtain ⟨hK, hr9, hi⟩ := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hwrP, hks⟩ := hf
  have hokK : RdOK (s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64) 4 := by
    rw [hK.rdi]; exact (hks emp i _ hi hr9).1
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64)
    (w := .W32) (v := BitVec.ofNat 32 (a.ks.getD i 0)) (by rw [hK.rdi]; exact rdKs hks _ _ hi hr9) (fun hrdK => ?_)
  have hr9b := s.regs.r9.toBitVec.isLt
  have hdxs : s.regs.rdx.toBitVec.toNat = a.n := by rw [hK.rdx]; exact hdx
  xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
  ·
    rename_i hc
    have hc' := ult_t hc
    xcut (.nh (i + 1))
    · refine ⟨hK, ?_, ?_⟩
      · show (s.regs.r9.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hr9]; simp only [BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, hr9, hdxs] at hc'; simp only [BitVec.toNat_ofNat] at hc'; omega
    · exact hm
    · show 5 * MW + (a.n - (i + 1)) < 5 * MW + (a.n - i); omega
  ·
    rename_i hc _ _ _
    have hokS : RdOK (s.regs.r14.toBitVec + 3632#64) 8 := by rw [hK.r14]; exact hrdS
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r14.toBitVec + 3632#64) (w := .W64)
      (v := a.lxb) (rdBase _ _ _ _) (fun hrdS' => ?_)
    have hJ : J4 ((((BitVec.setWidth 64 (BitVec.ofNat 32 (a.ks.getD i 0)) + s.regs.r8.toBitVec) *
        s.regs.r11.toBitVec) >>> 46 &&& 262140#64).toNat) := by
      unfold J4; rw [BitVec.toNat_and]; exact and_mask _
    generalize ((BitVec.setWidth 64 (BitVec.ofNat 32 (a.ks.getD i 0)) + s.regs.r8.toBitVec) *
        s.regs.r11.toBitVec) >>> 46 &&& 262140#64 = j8 at hJ ⊢
    xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
    generalize hpbv : a.lxb + 16777216#64 = pb
    have hpb' : pb = poolBase a.lxb := by rw [← hpbv]; rfl
    have hlen : a.pws.length = 2097152 := hpok.1
    obtain ⟨hj0, hj1⟩ := hJ
    have heaI : (pb + j8 + 8#64 - poolBase a.lxb).toNat = 4 * (2 + j8.toNat / 4) := by
      rw [hpb', BitVec.add_assoc, off_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hokI : RdOK (pb + j8 + 8#64) 4 :=
      RdOK.within_wr hwrP (by rw [heaI]; simp only [poolBytes]; omega)
    have hcell := hpok.2.2 (j8.toNat / 4) (by simp only [poolIdxN]; omega)
    unfold idxCell at hcell
    have hoff32 : u32Of a.pws (2 + j8.toNat / 4) < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hrdI := rdPool (S := s.regs.r14.toBitVec) (F := a.F) (W := a.pws) heaI (by omega)
    generalize hoffd : u32Of a.pws (2 + j8.toNat / 4) = off at hcell hoff32 hrdI
    have hoffA : off % 4 = 0 ∧ off + 4 ≤ 16777216 := by
      rcases hcell with h0 | ⟨_, h2, h3, _⟩
      · omega
      · have hb := hpok.2.1
        simp only [poolRec0, poolLimit] at hb
        omega
    have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 off)).toNat = off := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have heaR : (pb + BitVec.setWidth 64 (BitVec.ofNat 32 off) - poolBase a.lxb).toNat = 4 * (off / 4) := by
      rw [hpb', off_eq, hsw]; omega
    have hokR : RdOK (pb + BitVec.setWidth 64 (BitVec.ofNat 32 off)) 4 :=
      RdOK.within_wr hwrP (by rw [heaR]; simp only [poolBytes]; omega)
    have hrdR := rdPool (S := s.regs.r14.toBitVec) (F := a.F) (W := a.pws) heaR (by omega)
    have hMW : a.n < MW := Nat.lt_trans hn32 (by decide)
    xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
    ·
      xcut (.npnew j8.toNat)
      · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hpb', rfl, ⟨hj0, hj1⟩⟩
      · exact hm
      · omega
    ·
      xcut (.npnew j8.toNat)
      · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hpb', rfl, ⟨hj0, hj1⟩⟩
      · exact hm
      · omega
    ·
      rename_i hz heq _
      have hoff0 : off ≠ 0 := by
        intro h
        rw [h] at hz
        exact absurd hz (by decide)
      have hrec : RecOK (poolBase a.lxb) a.pws (bumpOf a.pws) off := hcell.resolve_left hoff0
      have hrn : recN a.pws off = a.n := by
        have e := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hdxs] at e
        have hu : u32Of a.pws (off / 4) < 2 ^ 32 := Nat.mod_lt _ (by decide)
        unfold recN
        omega
      have hr10 : pb + BitVec.setWidth 64 (BitVec.ofNat 32 off) + 4#64 =
          poolBase a.lxb + BitVec.ofNat 64 (off + 4) := by
        rw [hpb', BitVec.add_assoc]
        have e : BitVec.setWidth 64 (BitVec.ofNat 32 off) + 4#64 = BitVec.ofNat 64 (off + 4) := by
          apply BitVec.eq_of_toNat_eq
          rw [ap_add_toNat hsw (ap_lit_toNat (c := 4) (by omega)) (by omega), ap_lit_toNat (by omega)]
        rw [e]
      xcut (.npc j8.toNat off 0)
      · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hpb', rfl, ⟨hj0, hj1⟩, hoffd,
          hrec, hrn, hr10, trivial, by omega, fun i' h => absurd h (Nat.not_lt_zero _)⟩
      · exact hm
      · omega

end regions

theorem pool_intern_runs {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (a : PIA)
    (hf : Facts a) (hr9 : a.t.regs.r9.toBitVec = 0#64) (hdx : a.t.regs.rdx.toBitVec.toNat = a.n)
    (hmem : Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) a.t.dmem) {Q : MachineState → Prop}
    (hok : ∀ (s : MachineData) (pws' : List (BitVec 64)) (pa : Nat),
      PoolGot (poolBase a.lxb) a.pws pws' a.n a.ks pa → FarSame a.pws pws' →
      s.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * pa) → Kept a.t s →
      Satisfies (pm a.t.regs.r14.toBitVec a.lxb pws' a.F) s.dmem →
      Runs (Kraken.Labels.label! "inst_lparams_x__npnote") s Q)
    (hfull : ∀ s : MachineData, Kept a.t s → Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) s.dmem →
      Runs (Kraken.Labels.label! "inst_lparams_x__npfull") s Q) :
    Runs (Kraken.Labels.label! "inst_lparams_x__nh") a.t Q := by
  have hreg : ∀ i, (cuts a).Region (post a) i := fun
    | .nh i => r_nh hk a hf hdx i
    | .npc j4 off i => r_npc hk a hf hdx j4 off i
    | .npnew j4 => r_npnew hk a hf hdx j4
    | .npb j4 b0 sk => r_npb hk a hf hdx j4 b0 sk
    | .npcp j4 r i => r_npcp hk a hf hdx j4 r i
  have hkept : Kept a.t a.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine runs_trans ((cuts a).runs_label hreg (.nh 0) rfl ⟨hkept, by rw [hr9]; rfl, hf.1⟩ hmem) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hkd, pws', pa, hgot, hfar, hrbx, hm⟩ | ⟨hpc, hkd, hm⟩)
  · simp only at hpc hkd hrbx hm ⊢
    rw [hpc]
    exact hok d pws' pa hgot hfar hrbx hkd hm
  · simp only at hpc hkd hm ⊢
    rw [hpc]
    exact hfull d hkd hm

end ConLecheX86.Hand.Lx.PoolIntern
