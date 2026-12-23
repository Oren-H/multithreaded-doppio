import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.F2.Prove.F7.LoopLim
import ConLecheX86.F2.Prove.F7.StepRec
import ConLecheX86.F2.Prove.F7.NatTest
import ConLecheX86.F2.Prove.F7.ReduceNatBinEntry
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Hand.Prove.F7.LazyArms441
import ConLecheX86.Hand.Prove.F7.OffPlain
import ConLecheX86.Hand.Prove.F7.ProjLazyAppBase
import ConLecheX86.Hand.Prove.F7.LazyInCode

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop
open ConLecheX86.F2.Prove.F7.Step (HeadIs hrank hcode hht hcode_le hcode_rank kb8 ofNat8_iff PlaceAt HtAt ht_read ht_acc lt_char)

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-- The word of a regular hint's rank. -/
theorem rk_word (h : Nat) : 4294967296#64 + BitVec.ofNat 64 h = BitVec.ofNat 64 (2 ^ 32 + h) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
theorem s_limA (W : KView) {k : Nat} (hk : XInfixAt code k) {n : Nat} (hSl : ConLecheX86.F2.Prove.F7.Arm.HSlots (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc r : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.limA sl σc xc φc r)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hr10, hr64,
    hM, ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨-, h0, -, -, -, hfb, hlh, hs1⟩ := id hslh
  have hfb' := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext _ hfb
  have hlh' := hlh.ext hext
  have hlb' := hlb.ext hext
  have hok := hrep.1
  have hwf := hok.wf
  have hh32 : h0 < 2 ^ 32 := hlh'.lt32 hwf
  have hi1 : (sl.getD 1 0#64).toNat = h0 := by
    rw [hs1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (show (h0 : Nat) < 2 ^ 32 from hh32) (by decide))
  obtain ⟨vo, hvo⟩ := Option.isSome_iff_exists.mp hlb'
  obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh'
  have hspo := span_of_viewE hok hvo
  have hsph := span_of_viewE hok hvh
  obtain ⟨⟨hSw, hBw, -, -, -⟩, -, -, hrH0, -⟩ := id hacc
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [h15s]; exact RdOK.of_wr hBw
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * xc.hs.length) := by rw [h14s]; exact hrH0
  obtain ⟨hhl, -, hs71⟩ := hSl y.fe σc.store xc.img xc.hs hrep.1 hrep.2.2.2.1
  have hioL : s.regs.rbp.toBitVec.toNat < xc.img.us.length := by rw [hbp]; omega
  have hihL : (sl.getD 1 0#64).toNat + 2 < xc.img.us.length := by rw [hi1]; omega
  have hto := ConLecheX86.F2.Prove.F7.Step.tag8 hok.arena hvo
  have hth := ConLecheX86.F2.Prove.F7.Step.tag8 hok.arena hvh
  have e71 : s.regs.r14.toBitVec + 8476#64 = s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 284 := by rw [BitVec.add_assoc]; rfl
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s, ← h14s] at hmem ⊢
  have hr71 : RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by rw [e71]; exact hHr.sub 284 4 (by omega)
  xrun hk
  ·
    have h5 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = 5#8 := by assumption
    have h4 : (BitVec.setWidth 8 (xc.img.us.getD (sl.getD 1 0#64).toNat 0#32) == 4#8) = false := by assumption
    rw [hbp] at h5
    rw [hi1] at h4
    obtain ⟨f, x, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvo h5)
    have hnc : ∀ c us, vh ≠ .const c us := by
      intro c us he
      exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff vh).mpr ⟨c, us, he⟩) (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hvh h4)
    xcut (.s y g w u (.unfA sl σc xc φc (some r))) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by rw [limW, ite_eq_left hr64]; exact hr10), hM.trans (contA_lim (lim_nconst hvo hfb' hvh hnc)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h5 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = 5#8 := by assumption
    have h4 : BitVec.setWidth 8 (xc.img.us.getD (sl.getD 1 0#64).toNat 0#32) = 4#8 := by assumption
    have h7 : (BitVec.setWidth 32 (sl.getD 1 0#64) == xc.hs.getD 71 0#32) = false := by assumption
    rw [hbp] at h5
    rw [hi1] at h4
    obtain ⟨f, x, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvo h5)
    obtain ⟨nm, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff vh).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvh h4)
    obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
    obtain ⟨-, hcn6, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.name_facts hok hcn
    have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
    have hne7 : h0 ≠ ConLecheX86.Prove.F7.Arm.slotH xc.hs 71 := by
      intro he
      rw [beq_eq_false_iff_ne] at h7
      apply h7
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hi1, he]
      exact Nat.mod_eq_of_lt (xc.hs.getD 71 0#32).isLt
    have hrC : (BitVec.setWidth 64 (xc.img.us.getD ((sl.getD 1 0#64).toNat + 2) 0#32)).toNat = nm := by
      rw [hi1]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
    generalize BitVec.setWidth 64 (xc.img.us.getD ((sl.getD 1 0#64).toNat + 2) 0#32) = rC at hrC ⊢
    have hrC6 : rC.toNat + 6 ≤ xc.img.us.length := by omega
    have hct := coded_test hrep.2.2.1.flags hcn
    xrun hk
    ·
      have h24 := hct
      have hz : (BitVec.setWidth 8 (xc.img.us.getD (nm + 5) 0#32) &&& 24#8 == 0#8) = true := by
        first
        | (rw [← hrC]; assumption)
        | (rw [← hrC, beq_iff_eq]; assumption)
      rw [hz] at h24
      have hcd : codedH y.fe nm = false := by simpa using h24.symm
      xcut (.s y g w u (.unfA sl σc xc φc (some r))) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          (by rw [limW, ite_eq_left hr64]; exact hr10), hM.trans (contA_lim (lim_rank hwf hvo hfb' hvh hus hs71 hne7 hcd)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
    ·
      have h24 := hct
      have hz : (BitVec.setWidth 8 (xc.img.us.getD (nm + 5) 0#32) &&& 24#8 == 0#8) = false := by
        rw [← hrC]; assumption
      rw [hz] at h24
      have hcd : codedH y.fe nm = true := by simpa using h24.symm
      xcut (.s y g w u (.unfA sl σc xc φc none)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          (by first | rfl | decide), hM.trans (contA_lim (lim_coded hvo hfb' hvh hus hcd)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h5 : (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) == 5#8) = false := by assumption
    rw [hbp] at h5
    have hna : ∀ f a, vo ≠ .app f a := by
      intro f a he
      exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mpr ⟨f, a, he⟩) (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hvo h5)
    xcut (.s y g w u (.unfA sl σc xc φc none)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by first | rfl | decide), hM.trans (contA_lim (lim_napp hvo hna)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h5 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = 5#8 := by assumption
    have h7 : BitVec.setWidth 32 (sl.getD 1 0#64) = xc.hs.getD 71 0#32 := by assumption
    rw [hbp] at h5
    obtain ⟨f, x, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvo h5)
    have he : ConLecheX86.Prove.F7.Arm.slotH xc.hs 71 = h0 := by
      have h8 := congrArg BitVec.toNat h7
      rw [BitVec.toNat_setWidth, hi1] at h8
      have : h0 % 2 ^ 32 = h0 := Nat.mod_eq_of_lt hh32
      exact (h8.symm.trans this)
    rw [he] at hs71
    xcut (.s y g w u (.unfA sl σc xc φc none)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by first | rfl | decide), hM.trans (contA_lim (lim_succ hvo hfb' hs71)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm

set_option maxHeartbeats 4000000 in
theorem s_limB (W : KView) {k : Nat} (hk : XInfixAt code k) {n : Nat} (hSl : ConLecheX86.F2.Prove.F7.Arm.HSlots (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64))
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc r : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.limB sl σc xc φc r)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hr10, hr64,
    hM, ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨h0, -, hfb, hlh, hs1, -, -, -⟩ := id hslh
  have hfb' := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext _ hfb
  have hlh' := hlh.ext hext
  have hlb' := hla.ext hext
  have hok := hrep.1
  have hwf := hok.wf
  have hh32 : h0 < 2 ^ 32 := hlh'.lt32 hwf
  have hi1 : (sl.getD 0 0#64).toNat = h0 := by
    rw [hs1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (show (h0 : Nat) < 2 ^ 32 from hh32) (by decide))
  obtain ⟨vo, hvo⟩ := Option.isSome_iff_exists.mp hlb'
  obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh'
  have hspo := span_of_viewE hok hvo
  have hsph := span_of_viewE hok hvh
  obtain ⟨⟨hSw, hBw, -, -, -⟩, -, -, hrH0, -⟩ := id hacc
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [h15s]; exact RdOK.of_wr hBw
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * xc.hs.length) := by rw [h14s]; exact hrH0
  obtain ⟨hhl, -, hs71⟩ := hSl y.fe σc.store xc.img xc.hs hrep.1 hrep.2.2.2.1
  have hioL : s.regs.rbx.toBitVec.toNat < xc.img.us.length := by rw [hbx]; omega
  have hihL : (sl.getD 0 0#64).toNat + 2 < xc.img.us.length := by rw [hi1]; omega
  have hto := ConLecheX86.F2.Prove.F7.Step.tag8 hok.arena hvo
  have hth := ConLecheX86.F2.Prove.F7.Step.tag8 hok.arena hvh
  have e71 : s.regs.r14.toBitVec + 8476#64 = s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 284 := by rw [BitVec.add_assoc]; rfl
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s, ← h14s] at hmem ⊢
  have hr71 : RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by rw [e71]; exact hHr.sub 284 4 (by omega)
  xrun hk
  ·
    have h5 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by assumption
    have h4 : (BitVec.setWidth 8 (xc.img.us.getD (sl.getD 0 0#64).toNat 0#32) == 4#8) = false := by assumption
    rw [hbx] at h5
    rw [hi1] at h4
    obtain ⟨f, x, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvo h5)
    have hnc : ∀ c us, vh ≠ .const c us := by
      intro c us he
      exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff vh).mpr ⟨c, us, he⟩) (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hvh h4)
    xcut (.s y g w u (.unfB sl σc xc φc (some r))) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by rw [limW, ite_eq_left hr64]; exact hr10), hM.trans (contB_lim (lim_nconst hvo hfb' hvh hnc)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h5 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by assumption
    have h4 : BitVec.setWidth 8 (xc.img.us.getD (sl.getD 0 0#64).toNat 0#32) = 4#8 := by assumption
    have h7 : (BitVec.setWidth 32 (sl.getD 0 0#64) == xc.hs.getD 71 0#32) = false := by assumption
    rw [hbx] at h5
    rw [hi1] at h4
    obtain ⟨f, x, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvo h5)
    obtain ⟨nm, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff vh).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvh h4)
    obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
    obtain ⟨-, hcn6, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.name_facts hok hcn
    have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
    have hne7 : h0 ≠ ConLecheX86.Prove.F7.Arm.slotH xc.hs 71 := by
      intro he
      rw [beq_eq_false_iff_ne] at h7
      apply h7
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hi1, he]
      exact Nat.mod_eq_of_lt (xc.hs.getD 71 0#32).isLt
    have hrC : (BitVec.setWidth 64 (xc.img.us.getD ((sl.getD 0 0#64).toNat + 2) 0#32)).toNat = nm := by
      rw [hi1]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
    generalize BitVec.setWidth 64 (xc.img.us.getD ((sl.getD 0 0#64).toNat + 2) 0#32) = rC at hrC ⊢
    have hrC6 : rC.toNat + 6 ≤ xc.img.us.length := by omega
    have hct := coded_test hrep.2.2.1.flags hcn
    xrun hk
    ·
      have h24 := hct
      have hz : (BitVec.setWidth 8 (xc.img.us.getD (nm + 5) 0#32) &&& 24#8 == 0#8) = true := by
        first
        | (rw [← hrC]; assumption)
        | (rw [← hrC, beq_iff_eq]; assumption)
      rw [hz] at h24
      have hcd : codedH y.fe nm = false := by simpa using h24.symm
      xcut (.s y g w u (.unfB sl σc xc φc (some r))) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          (by rw [limW, ite_eq_left hr64]; exact hr10), hM.trans (contB_lim (lim_rank hwf hvo hfb' hvh hus hs71 hne7 hcd)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
    ·
      have h24 := hct
      have hz : (BitVec.setWidth 8 (xc.img.us.getD (nm + 5) 0#32) &&& 24#8 == 0#8) = false := by
        rw [← hrC]; assumption
      rw [hz] at h24
      have hcd : codedH y.fe nm = true := by simpa using h24.symm
      xcut (.s y g w u (.unfB sl σc xc φc none)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          (by first | rfl | decide), hM.trans (contB_lim (lim_coded hvo hfb' hvh hus hcd)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h5 : (BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 5#8) = false := by assumption
    rw [hbx] at h5
    have hna : ∀ f a, vo ≠ .app f a := by
      intro f a he
      exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mpr ⟨f, a, he⟩) (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hvo h5)
    xcut (.s y g w u (.unfB sl σc xc φc none)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by first | rfl | decide), hM.trans (contB_lim (lim_napp hvo hna)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h5 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by assumption
    have h7 : BitVec.setWidth 32 (sl.getD 0 0#64) = xc.hs.getD 71 0#32 := by assumption
    rw [hbx] at h5
    obtain ⟨f, x, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vo).mp (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvo h5)
    have he : ConLecheX86.Prove.F7.Arm.slotH xc.hs 71 = h0 := by
      have h8 := congrArg BitVec.toNat h7
      rw [BitVec.toNat_setWidth, hi1] at h8
      have : h0 % 2 ^ 32 = h0 := Nat.mod_eq_of_lt hh32
      exact (h8.symm.trans this)
    rw [he] at hs71
    xcut (.s y g w u (.unfB sl σc xc φc none)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by first | rfl | decide), hM.trans (contB_lim (lim_succ hvo hfb' hs71)), ⟨hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s, ← h14s]; xsep hm

set_option maxHeartbeats 4000000 in
theorem s_rkA (W : KView) {k : Nat} (hk : XInfixAt code k) {n : Nat}
    (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64))
    (hintB : ReducibilityHint) (φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.rkA sl hintB φc)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨-, e6, e7, -⟩,
    hhlt, hnab, hM, hφ, hrep, hacc, hu⟩ := hpre
  have e6 := e6 rfl
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨⟨hSw, -, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact hSw
  have hWE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hWR : RdOK y.x.env.rb (8 * y.x.env.rws.length) := RdOK.of_wr hacc.2.2.1.2.2.2
  have hcB := hcode_le hintB
  have hb8B := kb8 e6 hcB
  have hLat : ConLecheX86.F2.Prove.F7.Step.Later (ConLecheX86.F2.Prove.F7.KView.withEnv W) y y.σ y.x φc :=
    ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl] at hmem ⊢
  simp only [Env.EnvCells] at hmem ⊢
  rw [← hsp, ← h15s, ← h14s] at hmem ⊢
  xrun hk
  ·
    have h2 : (BitVec.setWidth 8 (sl.getD 6 0#64 >>> 8) == 2#8) = false := by assumption
    have hrk : hintRank hintB = 1 := by
      rcases hintB with _ | _ | h
      · rfl
      · exact absurd rfl hnab
      · rw [hb8B] at h2; exact absurd h2 (by simp [hcode])
    xcut (.s y g w u (.limA sl y.σ y.x φc 1)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by first | rfl | decide), (by decide), hrk ▸ hM, hLat, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h2 : BitVec.setWidth 8 (sl.getD 6 0#64 >>> 8) = 2#8 := by assumption
    have hB2 : hcode hintB = 2 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h2)
    have hpB := PlaceAt.get (e7 rfl hB2)
    have hLat2 := hLat
    refine wpS_add (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ht_read hpB (by xent)) (ht_acc hpB hWE hWR))) RdM.reg64 WrM.reg64 ?_
    have hrk : hintRank hintB = 2 ^ 32 + hht hintB := by
      rcases hintB with _ | _ | h
      · exact absurd hB2 (by simp [hcode])
      · exact absurd rfl hnab
      · rfl
    have hwt : (BitVec.ofNat 64 (hht hintB)).toNat = hht hintB := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hhlt
    rw [hrk] at hM
    xrun hk
    ·
      have hc : decide (18446744069414584320 ≤ (BitVec.ofNat 64 (hht hintB)).toNat) = false := by assumption
      rw [hwt, decide_eq_false_iff_not] at hc
      have hw10 := rk_word (hht hintB)
      obtain ⟨r0, hr0⟩ : ∃ r0, r0 = 2 ^ 32 + hht hintB := ⟨_, rfl⟩
      rw [← hr0] at hM hw10
      xcut (.s y g w u (.limA sl y.σ y.x φc r0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          ((BitVec.add_comm _ _).trans hw10), (by omega), hM, hLat, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← hsp, ← h15s, ← h14s]; xsep hm
    ·
      have hc : decide (18446744069414584320 ≤ (BitVec.ofNat 64 (hht hintB)).toNat) = true := by assumption
      rw [hwt, decide_eq_true_eq] at hc
      obtain ⟨-, h0, -, -, -, hfb, hlh, -⟩ := id hslh
      obtain ⟨vo, hvo⟩ := Option.isSome_iff_exists.mp hlb
      obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
      obtain ⟨lim, hlr, hlo'⟩ := lim_total (fe := y.fe) (r := 2 ^ 32 + hht hintB) hvo hfb hvh (fun nm us he => by
        subst he
        obtain ⟨-, ⟨ls, hus⟩, -, -, -⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hrep.1 hvh
        exact ⟨ls, hus⟩)
      xcut (.s y g w u (.unfA sl y.σ y.x φc lim)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          (limW_big (by omega) hlo').symm, hM.trans (contA_lim hlr), hLat, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← hsp, ← h15s, ← h14s]; xsep hm

set_option maxHeartbeats 4000000 in
theorem s_rkB (W : KView) {k : Nat} (hk : XInfixAt code k) {n : Nat}
    (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64))
    (hintA : ReducibilityHint) (φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.rkB sl hintA φc)) := by
  xenter hk
  obtain ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨-, e6, e7, -⟩,
    hhlt, hnab, hM, hφ, hrep, hacc, hu⟩ := hpre
  have e6 := e6 rfl
  rw [show 3 + 3 * 0 = 3 from rfl] at e6
  rw [show 4 + 3 * 0 = 4 from rfl] at e7
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨⟨hSw, -, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact hSw
  have hWE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hWR : RdOK y.x.env.rb (8 * y.x.env.rws.length) := RdOK.of_wr hacc.2.2.1.2.2.2
  have hcB := hcode_le hintA
  have hb8B := kb8 e6 hcB
  have hLat : ConLecheX86.F2.Prove.F7.Step.Later (ConLecheX86.F2.Prove.F7.KView.withEnv W) y y.σ y.x φc :=
    ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl] at hmem ⊢
  simp only [Env.EnvCells] at hmem ⊢
  rw [← hsp, ← h15s, ← h14s] at hmem ⊢
  xrun hk
  ·
    have h2 : (BitVec.setWidth 8 (sl.getD 3 0#64 >>> 8) == 2#8) = false := by assumption
    have hrk : hintRank hintA = 1 := by
      rcases hintA with _ | _ | h
      · rfl
      · exact absurd rfl hnab
      · rw [hb8B] at h2; exact absurd h2 (by simp [hcode])
    xcut (.s y g w u (.limB sl y.σ y.x φc 1)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        (by first | rfl | decide), (by decide), hrk ▸ hM, hLat, hu⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← hsp, ← h15s, ← h14s]; xsep hm
  ·
    have h2 : BitVec.setWidth 8 (sl.getD 3 0#64 >>> 8) = 2#8 := by assumption
    have hB2 : hcode hintA = 2 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h2)
    have hpB := PlaceAt.get (e7 rfl hB2)
    have hLat2 := hLat
    refine wpS_add (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ht_read hpB (by xent)) (ht_acc hpB hWE hWR))) RdM.reg64 WrM.reg64 ?_
    have hrk : hintRank hintA = 2 ^ 32 + hht hintA := by
      rcases hintA with _ | _ | h
      · exact absurd hB2 (by simp [hcode])
      · exact absurd rfl hnab
      · rfl
    have hwt : (BitVec.ofNat 64 (hht hintA)).toNat = hht hintA := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hhlt
    rw [hrk] at hM
    xrun hk
    ·
      have hc : decide (18446744069414584320 ≤ (BitVec.ofNat 64 (hht hintA)).toNat) = false := by assumption
      rw [hwt, decide_eq_false_iff_not] at hc
      have hw10 := rk_word (hht hintA)
      obtain ⟨r0, hr0⟩ : ∃ r0, r0 = 2 ^ 32 + hht hintA := ⟨_, rfl⟩
      rw [← hr0] at hM hw10
      xcut (.s y g w u (.limB sl y.σ y.x φc r0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          ((BitVec.add_comm _ _).trans hw10), (by omega), hM, hLat, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← hsp, ← h15s, ← h14s]; xsep hm
    ·
      have hc : decide (18446744069414584320 ≤ (BitVec.ofNat 64 (hht hintA)).toNat) = true := by assumption
      rw [hwt, decide_eq_true_eq] at hc
      obtain ⟨h0, -, hfb, hlh, -, -, -, -⟩ := id hslh
      obtain ⟨vo, hvo⟩ := Option.isSome_iff_exists.mp hla
      obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
      obtain ⟨lim, hlr, hlo'⟩ := lim_total (fe := y.fe) (r := 2 ^ 32 + hht hintA) hvo hfb hvh (fun nm us he => by
        subst he
        obtain ⟨-, ⟨ls, hus⟩, -, -, -⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hrep.1 hvh
        exact ⟨ls, hus⟩)
      xcut (.s y g w u (.unfB sl y.σ y.x φc lim)) <;> try (show (_ : Nat) < _; simp only [sMeas]; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
          (limW_big (by omega) hlo').symm, hM.trans (contB_lim hlr), hLat, hu⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← hsp, ← h15s, ← h14s]; xsep hm

end ConLecheX86.F2.Prove.F7.Lazy
