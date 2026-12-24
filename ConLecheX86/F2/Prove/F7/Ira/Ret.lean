import ConLecheX86.F2.Prove.F7.Ira.Code
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Ira.Ret

open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7.Ira.Code

variable [XHost]

theorem ira_ret_blk {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {A Fr : SepProp} {t u s : MachineData} {bp r : BitVec 64} {ra : Int64}
    (hbp : s.regs.rbp.toBitVec = bp) (hframe : bp = r - 56#64)
    (hdf : s.df = false) (hkept : Kept t s)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hsaved : Kraken.X64.SysV.SavedRegs t u)
    (hrd : RdOK bp 64)
    (hent : A ⊢ (bp + 24#64) ↦₆₄ u.regs.r13.toBitVec ∗ (bp + 32#64) ↦₆₄ u.regs.r12.toBitVec ∗
      (bp + 40#64) ↦₆₄ u.regs.rbp.toBitVec ∗ (bp + 48#64) ↦₆₄ u.regs.rbx.toBitVec ∗
      (bp + 56#64) ↦₆₄ ra.toBitVec ∗ Fr)
    (hout : ∀ st : MachineData, st.regs.rsp.toBitVec = r + 8#64 → st.regs.rax = s.regs.rax →
      st.df = false → Kraken.X64.SysV.SavedRegs t st → Kept t st → (st.dmem ⊨ A) → E ra st) :
    wpS b3 Q E s (SepProp.Satisfies A) := by
  have k13 : RdOK (s.regs.rbp.toBitVec + 24#64) 8 := by
    rw [hbp]; exact hrd.within (by rw [bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; lia)
  have k12 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := by
    rw [hbp]; exact hrd.within (by rw [bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; lia)
  have kbp : RdOK (s.regs.rbp.toBitVec + 40#64) 8 := by
    rw [hbp]; exact hrd.within (by rw [bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; lia)
  have kbx : RdOK (s.regs.rbp.toBitVec + 48#64) 8 := by
    rw [hbp]; exact hrd.within (by rw [bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; lia)
  have kra : RdOK (s.regs.rbp.toBitVec + 56#64) 8 := by
    rw [hbp]; exact hrd.within (by rw [bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; lia)
  have m13 : MemRd (SepProp.Satisfies A) (s.regs.rbp.toBitVec + 24#64) .W64 u.regs.r13.toBitVec := by
    rw [hbp]; exact MemRd.of_pts64 (SepProp.entails_trans hent (by xent))
  have m12 : MemRd (SepProp.Satisfies A) (s.regs.rbp.toBitVec + 32#64) .W64 u.regs.r12.toBitVec := by
    rw [hbp]; exact MemRd.of_pts64 (SepProp.entails_trans hent (by xent))
  have mbp : MemRd (SepProp.Satisfies A) (s.regs.rbp.toBitVec + 40#64) .W64 u.regs.rbp.toBitVec := by
    rw [hbp]; exact MemRd.of_pts64 (SepProp.entails_trans hent (by xent))
  have mbx : MemRd (SepProp.Satisfies A) (s.regs.rbp.toBitVec + 48#64) .W64 u.regs.rbx.toBitVec := by
    rw [hbp]; exact MemRd.of_pts64 (SepProp.entails_trans hent (by xent))
  have mra : MemRd (SepProp.Satisfies A) (s.regs.rbp.toBitVec + 56#64) .W64 ra.toBitVec := by
    rw [hbp]; exact MemRd.of_pts64 (SepProp.entails_trans hent (by xent))
  xnorm_at k13
  xnorm_at k12
  xnorm_at kbp
  xnorm_at kbx
  xnorm_at kra
  xnorm_at m13
  xnorm_at m12
  xnorm_at mbp
  xnorm_at mbx
  xnorm_at mra
  xstep
  intro m hm
  refine hout _ ?_ rfl hdf ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, h14, h15⟩ hkept hm
  show s.regs.rbp.toBitVec + 64#64 = r + 8#64
  rw [hbp, hframe]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

end ConLecheX86.F2.Prove.F7.Ira.Ret
