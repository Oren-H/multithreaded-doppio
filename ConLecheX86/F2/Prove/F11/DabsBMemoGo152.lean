import ConLecheX86.F2.Prove.F11.DabsBGo152Cuts
import ConLecheX86.Prove.F11.DabsTac
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB
import ConLecheX86.F2.Prove.F11.DabsBSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
namespace ConLecheX86.F2.Prove.F11.TargetAbsB.MemoGo152

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbsB
open ConLecheX86.F2.Prove.F11.TargetAbsB.Go152
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB (code)
variable [XHost]

omit [XHost] in
/-- A 32-bit move of a handle that fits in 32 bits is the handle (`movl %edi, %ecx`). -/
private theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

set_option maxHeartbeats 2000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .memo := by
  xenter hk
  obtain ⟨hE, hlim, htag, hvc⟩ := hpre
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hn⟩ := id hE
  obtain ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, hml, hwb, hmok, hmst, hslack⟩ := id hargs
  obtain ⟨hsa, hva, hW, hrc, hrm, hrh, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  rw [← hrdi] at h32 hdec
  have hr13 : s.regs.r13.toBitVec = x.ctx := by rw [h13']; exact h13
  have hsa0 := hsa
  rw [← h14, ← h15] at hsa
  have hRS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hsa.1
  simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
  rw [← h14, ← h15, ← hr13]
  have hsl : slotOf s.regs.rdi.toBitVec < 65536 := slotOf_lt s.regs.rdi.toBitVec
  have hml' : x.ws.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  xrun hk
  simp only [zext32 h32, slot_off, slot13]
  have hJ16 : (16 * slotOf s.regs.rdi.toBitVec + 13631488) % 16 = 0 := by lia
  have hJ2 : 16 * slotOf s.regs.rdi.toBitVec + 13631488 + 16 ≤ 16777216 := by lia
  have hj0 : (16 * slotOf s.regs.rdi.toBitVec + 13631488) / 16 =
      kslot absKind (slotOf s.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, absKind]; lia
  generalize hJ : 16 * slotOf s.regs.rdi.toBitVec + 13631488 = J at hJ16 hJ2 hj0 ⊢
  have hJl : J / 8 + 1 < x.ws.length := by lia
  rw [tslot_split x.wbase x.ws hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  rotate_left 2
  ·
    rename_i hkey hgen
    rw [hj0] at hkey hgen
    have hP := memo_hit hmok hsl hkey hgen
    rw [← hj0] at hP
    have hrun := hP s.regs.rdi.toBitVec.toNat h32 (by apply BitVec.eq_of_toNat_eq; simp)
    have hres : (BitVec.setWidth 64 (wRes x.ws (J / 16))).toNat = (wRes x.ws (J / 16)).toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := (wRes x.ws (J / 16)).isLt; lia)
    xend
    refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
      ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
    · xnormt; rw [hsp]
    · xn hdf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13'
      · xn h14
      · xn h15
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    · xnormt
      rw [hres, ← hrdi]
      exact hrun
    · xnormt; rw [hres]; exact (wRes x.ws (J / 16)).isLt
    · simp only [WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13]
      rw [← hA, ← tslot_split x.wbase x.ws hJ16 hJl, hsp] at hm
      exact hm
  all_goals
    tcutm Cut.miss
    · rw [cuts_pre_miss]
      refine ⟨⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, hargs, hacc, ?_, hn⟩,
        ?_, ?_, ?_, ?_⟩
      · tn hsp
      · tn hrdi
      · tn hbx
      · tn hbp
      · tn h12
      · tn h13'
      · tn h14
      · tn h15
      · tn hdf
      · tn hkept.1
      · tn hkept.2.1
      · tn hkept.2.2.1
      · tn hkept.2.2.2
      · tn hal
      · tn hrR
      · tn hlim
      · tn hvc
      · xnormt; rw [hrdi]
      · xnormt
        rw [← hA, ← hJ]
        simp only [slotA]
        rw [hrdi]
    · rw [cuts_mem_miss]
      rw [← hA, ← tslot_split x.wbase x.ws hJ16 hJl] at hm
      xnormt
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13]
      xsep hm
    · show 2 < 3
      decide

/-- `r_memo` at exactly the shape `goCn_meets` and `ib_target_abs_go_meets` ask for in their hypothesis
`hmemo`: apply this (or `r_memo` itself) to close it. -/
theorem hmemo_of {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) :
    ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .memo :=
  fun n x R ra t => r_memo hk V dm n x R ra t

end ConLecheX86.F2.Prove.F11.TargetAbsB.MemoGo152
