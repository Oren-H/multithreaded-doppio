import ConLecheX86.F2.Prove.F1.PsLines2MaskSel
import ConLecheX86.F2.Prove.F1.PsLines2MaskLoop
import ConLecheX86.F2.Prove.F1.PsLines2Fld

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

section
variable {V : Tables2} {W : RestView} [XHost] {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r idx S : BitVec 64}

theorem lm_ne_rd (hS : S = t.regs.r14.toBitVec) : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + 1064#64) .W64 (BitVec.ofNat 64 q.ids.ne) := by
  subst hS
  exact MemRd.of_pts64 (F := _) (by simp only [LoopMem, PCells, IdCells, show (toW q).ids = q.ids from rfl]; xent)

/-- The length of the masks' list. -/
theorem lm_xl_rd (hS : S = t.regs.r14.toBitVec) : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + 4048#64) .W64 (BitVec.ofNat 64 q.ids.xl) := by
  subst hS
  exact xl_rd (F := _) (by simp only [LoopMem, PCells, IdCells, show (toW q).ids = q.ids from rfl]; xent)

/-- The place of the expressions' map. -/
theorem lm_exb_rd (hS : S = t.regs.r14.toBitVec) : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + 1040#64) .W64 q.ids.ex.base := by
  subst hS
  exact MemRd.of_pts64 (F := _) (by simp only [LoopMem, PCells, IdCells, show (toW q).ids = q.ids from rfl]; xent)

theorem exb_ok (h : X86WP.WrOK S 4096) : X86WP.RdOK (S + 1040#64) 8 := X86WP.RdOK.of_wr (h.within (by rw [show S + 1040#64 - S = 1040#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide))

theorem lm_xm_rd (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (hb : idx.toNat < q.ids.xl) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (q.ids.ex.base + idx * 4#64 - 536868800#64) .W32 (q.ids.exm.getD idx.toNat 0#32) := by
  exact xm_rd (by simp only [LoopMem, PCells, IdCells, show (toW q).ids = q.ids from rfl]; xent) hl hb

theorem lm_xm_prev (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (h0 : 0 < idx.toNat) (hb : idx.toNat ≤ q.ids.xl) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (q.ids.ex.base + idx * 4#64 - 536868804#64) .W32 (q.ids.exm.getD (idx.toNat - 1) 0#32) := by
  exact xm_prev_rd (by simp only [LoopMem, PCells, IdCells, show (toW q).ids = q.ids from rfl]; xent) hl h0 hb

theorem macc_ok (h : X86WP.WrOK S 4096) : X86WP.WrOK (S + 4032#64) 4 := h.within (by rw [show S + 4032#64 - S = 4032#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)

theorem ne_ok (h : X86WP.WrOK S 4096) : X86WP.RdOK (S + 1064#64) 8 := X86WP.RdOK.of_wr (h.within (by rw [show S + 1064#64 - S = 1064#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide))

theorem xl_ok (h : X86WP.WrOK S 4096) : X86WP.RdOK (S + 4048#64) 8 := X86WP.RdOK.of_wr (h.within (by rw [show S + 4048#64 - S = 4048#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide))

/-- The access to a mask beside a place of the number table. -/
theorem nmask_ok (h : RdTabAcc S) (hi : idx.toNat < 4096) : X86WP.WrOK (S + idx * 4#64 + 3112960#64) 4 := by
  have e : S + idx * 4#64 + 3112960#64 = S + BitVec.ofNat 64 (3112960 + 4 * idx.toNat) := by
    have e1 : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    rw [e1, BitVec.add_assoc, show (3112960#64) = BitVec.ofNat 64 3112960 from rfl, BitVec.ofNat_add_ofNat, Nat.add_comm]
  rw [e]
  exact mkTab_wr h _ 4 (by lia) (by lia)

/-! ### A number put into its table: the word at 4044 holds the child's mask on the way -/

theorem c4_ok (h : X86WP.WrOK S 4096) : X86WP.WrOK (S + 4044#64) 4 := h.within (by rw [show S + 4044#64 - S = 4044#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)

/-- The store of the word at 4044. -/
theorem lm_c4_wr (hS : S = t.regs.r14.toBitVec) (v : BitVec 32) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + 4044#64) .W32 v (Satisfies (LoopMemK dc x R ra t q g (MkC4 S g.macc v g.mn g.ml) r)) := by
  subst hS; rw [loopMem_K]; exact K_wr fun F => mk4_wr (entails_refl _)

variable {K : SepProp} {a c : BitVec 32} {mn ml : List (BitVec 32)}

theorem lmK_c4_rd : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g (MkC4 S a c mn ml) r)) (S + 4044#64) .W32 c := K_rd fun F => mk4_rd (entails_refl _)

/-- The store of the mask beside the number's text. -/
theorem lmK_num_wr (v : BitVec 32) (hl : mn.length = 4096) (hb : idx.toNat < 4096) :
    X86WP.MemWr (Satisfies (LoopMemK dc x R ra t q g (MkC4 S a c mn ml) r)) (S + idx * 4#64 + 3112960#64) .W32 v
      (Satisfies (LoopMemK dc x R ra t q g (MkC4 S a c (mn.set idx.toNat v) ml) r)) := K_wr fun F => mk4_num_wr (entails_refl _) hl hb

theorem lmK_lim (hS : S = t.regs.r14.toBitVec) : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g K r)) (S + 2424888#64) .W64 g.lim := by
  subst hS
  exact MemRd.of_pts64 (F := _) (by simp only [LoopMemK, LoopR, RdTs]; xent)

/-- The loop's memory again, the word at 4044 given back. -/
theorem lmK_close (hS : S = t.regs.r14.toBitVec) : LoopMemK dc x R ra t q g (MkC4 S a c mn ml) r ⊢ LoopMem dc x R ra t q { g with macc := a, mn := mn, ml := ml } r := by
  subst hS; exact loopMemK_out mk4_close

/-- A load of the loop's memory holds while the word at 4044 is in use. -/
theorem lmK_rd (hS : S = t.regs.r14.toBitVec) {b : BitVec 64} {w : Width} {v : w.type}
    (h : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q { g with macc := a, mn := mn, ml := ml } r)) b w v) :
    X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g (MkC4 S a c mn ml) r)) b w v := fun m hm => h m (Satisfies.mono (lmK_close hS) hm)

end

end ConLecheX86.F2.Prove.F1.PsLines2
