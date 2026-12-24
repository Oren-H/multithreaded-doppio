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
open ConLecheX86.F2.Prove.F11.G0.Strip (low32_toNat)

namespace ConLecheX86.F2.Prove.F11.G0.OpenPisEntry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.F2.Prove.F11.G0.OpenPisCode (code)

variable [XHost]

omit [XHost] in
theorem rsp40_back (a : BitVec 64) : a = a - 40#64 + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem rsp40_al {a : BitVec 64} (h : a.toNat % 16 = 8) : (a - 40#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem rsp40_8 (a : BitVec 64) : a - 40#64 - 8#64 = a - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 4000000 in
/-- **The entry region of `ib_open_pis`**: from the entry to the loop head with no free variable made. -/
theorem r_entry (σ : Type) [IndCtx σ] (W : SView) : OpenPisCut.EntryRegion σ W := by
  intro k hk x R ra t
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hwf, hv, hrok, hneed, hlok⟩, ⟨hWa, hrA, hacc, hsa⟩, hstk,
    hdi, hsi, hdx⟩ := hpre
  obtain ⟨hr936, hw944, hr952, hwroom⟩ := hacc
  have hT := s.regs.rsp.toBitVec.isLt
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hsa (by lia)
  have hsi32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := lt32_of_view hwf.toWF hv
  rw [pre_eq, ← hsp, split40 (lo := x.lo) (T := s.regs.rsp.toBitVec) (by lia), ← hsaved.2.2.2.2.1,
    ← hsaved.2.2.2.2.2]
  xrun hk
  xcut (.loop x.s x.wi [])
  · unfold OpenPisCut.Inv
    dsimp only
    refine ⟨?_, rsp40_al hal, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, ?_, rfl, rfl, ?_, ?_,
      hok, hwf, ?_, hlok, ?_, Or.inl rfl, ?_, hrok, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hsp]; exact rsp40_back _
    · simp [hdi]
    · rw [low32_toNat hsi32]; exact hv
    · rw [low32_toNat hsi32, hdi, hsi]; exact congrFun (open_eq_tail _ _ _) x.s
    · rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]; exact hWa
    · intro a ha; cases ha
    · simpa using hrok.le2
    · rw [← hsaved.2.2.2.2.2]; exact hrA
    · rw [← hsaved.2.2.2.2.1]; exact ⟨hr936, hw944, hr952, hwroom⟩
    · rw [← hsp]; exact hsa
    · rw [← hsp]; exact hneed
    · rw [rsp40_8]; exact hr48.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
    · rw [rsp40_8]; exact hw48.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  · simp only [LMem, cells32_nil, iblist_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      SepProp.emp_sepConj]
    rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2,
      ← hdx]
    xsep hm
  · exact Nat.succ_lt_succ (BitVec.isLt _)

end ConLecheX86.F2.Prove.F11.G0.OpenPisEntry
