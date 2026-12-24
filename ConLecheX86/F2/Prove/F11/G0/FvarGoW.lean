import ConLecheX86.F2.Prove.F11.G0.FvarGo
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-! ## The write: the memo slot of the handle gets `r - 1`, then the return -/

set_option maxHeartbeats 4000000 in
theorem r_write {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (r : Nat) (mws' : List (BitVec 64)) :
    (cuts n x R ra t).Region ((fvrGoC n).Outcome 0 x R ra t) (.write r mws') := by
  xenter hk
  unfold Frame EntryOK at hpre
  obtain ⟨⟨hsp, hbp, hbx, h13, h14, h15, hdf, hkept, ⟨hal, hargs, hacc, hg⟩, hfv⟩, hr12, hr, hwa, ⟨v, hv, hcomp⟩⟩ :=
    hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hlive⟩ := id hwa
  obtain ⟨hml0, hmok0, hmst0, hslack, hwb⟩ := id hwk
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  rw [← h14] at h56 h532 h928
  rw [frameMem_at hsp]
  simp only [WalkCells]
  rw [← h14]
  have hsl : slotOf t.regs.rdi.toBitVec < 65536 := slotOf_lt t.regs.rdi.toBitVec
  have hml' : mws'.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hbx' : s.regs.rbx.toBitVec = x.wbase + 7340032#64 := by rw [hbx]; exact hrbx
  xrun hk
  rw [hbx', slot_off, slot7]
  have hJ16 : (16 * slotOf s.regs.rbp.toBitVec + 7340032) % 16 = 0 := by lia
  have hsl' : slotOf s.regs.rbp.toBitVec < 65536 := slotOf_lt _
  have hJ2 : 16 * slotOf s.regs.rbp.toBitVec + 7340032 + 16 ≤ 16777216 := by lia
  generalize hJ : 16 * slotOf s.regs.rbp.toBitVec + 7340032 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < mws'.length := by lia
  have hj : J / 16 = kslot fvKind (slotOf s.regs.rbp.toBitVec) := by
    simp only [kslot, kSlots, fvKind]; lia
  rw [slot_split x.wbase mws' hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hWs : WrOK s.regs.rsp.toBitVec 32 := hSA.2.2.within (by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  xrun hk
  xend
  have hne : fvP x.st t.regs.rdi.toBitVec.toNat ≠ 0 := by
    intro h0; rw [(fvP_zero_iff hwf.toWF _ hve).1 h0] at hfv; exact absurd hfv (by decide)
  have hle := fvP_le hwf.toWF t.regs.rdi.toBitVec.toNat
  have hp : FvSlot x.st s.regs.rbp.toBitVec (BitVec.setWidth 32 (s.regs.r12.toBitVec - 1#64)) := by
    show (BitVec.setWidth 32 (s.regs.r12.toBitVec - 1#64)).toNat + 1 = fvP x.st s.regs.rbp.toBitVec.toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hr12, show (1#64 : BitVec 64).toNat = 1 from rfl, hbp, ← hr]
    rw [← hr] at hne hle
    lia
  have hm2 : m ⊨ FrameMem x R ra t
      (wPut mws' (J / 16) s.regs.rbp.toBitVec x.gen (BitVec.setWidth 32 (s.regs.r12.toBitVec - 1#64))) := by
    rw [frameMem_at hsp]
    simp only [WalkCells]
    rw [← h14, ← slot_join x.wbase mws' hJ16 hJl, hA]
    xsep hm
  rw [hj] at hm2
  refine go_ret _ ?_ ?_ ?_ ?_ (area_put hwa hsl' hp) ?_ (frameMem_ret hlo32 hm2)
  · xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · fxs hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · fxs hbx
    · xnormt; try rfl
    · xnormt; try rfl
    · fxs h13
    · fxs h14
    · fxs h15
  · refine ⟨?_, ?_, ?_, ?_⟩
    · fxs hkept.1
    · fxs hkept.2.1
    · fxs hkept.2.2.1
    · fxs hkept.2.2.2
  · xnormt
    rw [hr12]; exact hr

end ConLecheX86.F2.Prove.F11.G0.FvarGo
