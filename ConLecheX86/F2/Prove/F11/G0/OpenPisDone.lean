import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.OpenPisCut
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.OpenModel
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)
open ConLecheX86.F2.Prove.F11.G0.OpenModel
open ConLecheX86.Prove.F11.G0.OpenModel (run_bind tag_run view_run mapM_some lt32_of_view view_of_decode)
open ConLecheX86.F2.Prove.F11.G0.OpenPisCut
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
open ConLecheX86.F2.Prove.F11.G0.Strip (low32_toNat cells32_length round_top done_mem round8_ge)

namespace ConLecheX86.F2.Prove.F11.G0.OpenPisDone
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.F2.Prove.F11.G0.OpenPisCode (code)

variable [XHost]

omit [XHost] in
theorem need8 {lo T S : BitVec 64} {n : Nat} (hT : T = S + 40#64) (h : lo.toNat + 48 + n ≤ T.toNat) :
    lo.toNat + n ≤ (S - 8).toNat := by
  subst hT; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub48 {T S : BitVec 64} (hT : T = S + 40#64) : T - BitVec.ofNat 64 48 = S - 8 := by
  subst hT; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem stk0 (S : BitVec 64) : ((S - 8 - BitVec.ofNat 64 0) - (S - 8#64)).toNat + (0 + 8) ≤ 48 := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem lea4 {r12 r13 top : BitVec 64} {n : Nat} (h12 : r12 = top) (h13 : r13.toNat = n)
    (hle : top.toNat + 4 * n < 2 ^ 64) : r12 + r13 * 4#64 = top + BitVec.ofNat 64 (4 * n) := by
  subst h12
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13]
  lia

omit [XHost] in
theorem rsp48 (a : BitVec 64) : a + 48#64 = a + 40#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem off40 (a : BitVec 64) : a + 40#64 - 8#64 = a + 32#64 ∧ a + 40#64 - 16#64 = a + 24#64 ∧
    a + 40#64 - 24#64 = a + 16#64 ∧ a + 40#64 - 32#64 = a + 8#64 ∧ a + 40#64 - 40#64 = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 8000000 in
/-- **The end of the loop of `ib_open_pis`**, relative to `inst_list`'s contract `instListWC σ W`. -/
theorem r_done (σ : Type) [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) :
    OpenPisCut.DoneRegion σ W := by
  intro k hk hil x R ra t sm wi as
  xenter hk
  obtain ⟨⟨hr40, hal, h14, h15, hdf, hkept, hn, h12, h13, hview, hinv, hok, hwf, hWa, hlok, has, hi32, hple,
    hrok, hrA, hacc, hsa, hneed, hr48, hw48⟩, hbp0⟩ := hpre
  obtain ⟨hr936, hw944, hr952, hwroom⟩ := hacc
  have hT := s.regs.rsp.toBitVec.isLt
  have hL := x.lim.isLt
  have h40 : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
    have hn' := hneed
    rw [hr40, BitVec.toNat_add] at hn' ⊢
    simp only [BitVec.toNat_ofNat] at hn' ⊢
    lia
  have hbpN : s.regs.rbp.toBitVec.toNat = 0 := by rw [hbp0]; rfl
  have hbx32 := lt32_of_view hwf.toWF hview
  have hret8 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := by
    have h0 := (StackArea.guard (slack := 0) hsa (by lia)).1
    simp only [BitVec.sub_zero, Nat.zero_add] at h0
    rwa [hr40] at h0
  rw [← h14] at hw944 hr936 hr952
  try simp only [LMem] at hmem
  simp only [LMem]
  rw [← h14, ← h15, split8 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  xcallHe hil with (⟨sm, wi, x.top, cells32 as, x.lo⟩ : ILArgs σ W) (frame := F)
  case hd => decide
  case hmem =>
    simp only [instListWC, ConLecheX86.F2.Prove.F11.G0.SView.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [instListWC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hwf, ⟨?_, ?_, ?_⟩, hlok, need8 hr40 hneed, ?_, ?_, trivial, ?_⟩
    · rw [low32_toNat hbx32]; exact hbx32
    · rw [low32_toNat hbx32]; exact hview
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := cells32_mem hv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (has a ha).2]; exact (has a ha).1
    · rw [cells32_length]; exact lea4 h12 h13 (by lia)
    · rw [cells32_length]; exact h13
    · rw [cells32_length]; lia
  case hacc =>
    simp only [instListWC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, ?_, ?_⟩
    · rw [h14, h15]; exact hWa
    · rw [cells32_length]; exact RdOK.within_wr hwroom (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
    · have h := StackArea.below (n := 48) hsa (by lia)
      rwa [sub48 hr40] at h
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    exact ⟨hr48.within (stk0 _), hw48.within (stk0 _)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s' _
    refine wpS_open2 (fun sm' wi' hφ => ?_)
    obtain ⟨hrun', hok', hacc', hlok'⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun' hacc'
    xrun hk
    xend
    simp only [StackMem, callEntry, Reg64s.get64, Reg64s.set64] at hm
    have hlt : x.top.toNat + 4 * as.length < 2 ^ 64 := by lia
    have hP : (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64).toNat = x.top.toNat + 4 * as.length := by
      rw [lea4 h12 h13 hlt, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    obtain ⟨htop', hle8⟩ := round_top hP hple hrok.al_top hrok.al_lim
    have hp : (x.top + BitVec.ofNat 64 (4 * as.length)).toNat = x.top.toNat + 4 * as.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [htop', done_mem hp hle8 (round8_ge _)] at hm
    have htr : (x.top + BitVec.ofNat 64 (round8 (4 * as.length))).toNat =
        x.top.toNat + round8 (4 * as.length) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hok0 : IbRoomOK x.base (x.top + BitVec.ofNat 64 (round8 (4 * as.length))) x.lim := by
      have h1 := hrok.le1; have h2 := hrok.le2; have h3 := hrok.al_top; have h4 := hrok.al_lim
      refine ⟨?_, ?_, ?_, h4⟩ <;> rw [htr] <;> unfold round8 at hle8 ⊢ <;> lia
    have hgrow : IbRoomGrow x.base x.top (round8 (4 * as.length)) x.lim :=
      ⟨hok0, by have h := hok0.le2; rw [htr] at h; exact h⟩
    have h40' : (s.regs.rsp.toBitVec + 40#64).toNat = s.regs.rsp.toBitVec.toNat + 40 := by
      rw [← hr40]; exact h40
    refine ret_out ?_ ?_ ?_ ?_ (some (as, s'.regs.rax.toBitVec.toNat)) sm' wi' ?_ hok' ?_ hlok' ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hr40]; exact rsp48 _
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    · exact hkept
    · rw [hinv, hbpN]
      refine tail_zero ?_
      rw [low32_toNat hbx32, cells32_toNat as (fun a ha => (has a ha).2)] at hrun'
      exact hrun'
    · rw [← h14, ← h15]; exact hacc'
    · rfl
    · exact h12
    · show m ⊨ _
      rw [openout_some, X86WP.Heap.pure_sepConj_of_true hgrow, ibroom_eq, stackmem_eq, hr40,
        split40 (lo := x.lo) (T := s.regs.rsp.toBitVec + 40#64) (by rw [h40']; lia), (off40 _).1,
        (off40 _).2.1, (off40 _).2.2.1, (off40 _).2.2.2.1, (off40 _).2.2.2.2,
        split8 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia), ← h14, ← h15]
      simp only [memRegion_zero, SepProp.emp_sepConj]
      xnormt
      xsep hm

end ConLecheX86.F2.Prove.F11.G0.OpenPisDone
