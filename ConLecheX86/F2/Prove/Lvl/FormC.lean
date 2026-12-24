import ConLecheX86.F2.Prove.Lvl.FlatCuts
import ConLecheX86.Level.Form
import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link ConLecheX86.Model.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.FormC

/-- **The contract of a level comparison by a form** (System V, reservation 0; not guarded). -/
def formC [XHost] (need : Nat) (f : Level → Level → Nat) : Contract Flat.Args where
  pre x t := Flat.Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ x.st.WF2 ∧ ArenaOK2 x.st x.us ∧
    x.st.decodeL x.u = some x.l ∧ x.st.decodeL x.v = some x.m ∧ x.lo.toNat + need ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := Flat.Cells x t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (f x.l x.m)
  ends _ _ _ _ := False
  acc x t := RdOK x.B (4 * x.us.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- `lvl_nf`'s stack: its frame, its saves and its nested calls. -/
abbrev nfNeed : Nat := 321200

/-- **The two routines stand at their labels**: one premise for the two callers. -/
structure LvlFormC [XHost] : Prop where
  flat : (formC 5224 Level.Flat.flatCode).Meets 0 (Kraken.Labels.label! "lvl_flat")
  nf : (formC nfNeed Level.Nf.nfCode).Meets 0 (Kraken.Labels.label! "lvl_nf")

theorem flat_le (l r : Level) : Level.Flat.flatCode l r < 8 := by
  unfold Level.Flat.flatCode
  split
  · decide
  · split
    · decide
    · rename_i L _ _ _ R _ _
      have h1 := Bool.toNat_le (Level.Flat.constLe L R && Level.Flat.paramLe L R)
      have h2 := Bool.toNat_le (Level.Flat.constLe R L && Level.Flat.paramLe R L)
      omega

theorem nf_le (l r : Level) : Level.Nf.nfCode l r < 8 := by
  unfold Level.Nf.nfCode
  repeat' split
  all_goals first
    | decide
    | (rename_i x _ _ _ y _ _
       have h1 := Bool.toNat_le x
       have h2 := Bool.toNat_le y
       omega)

/-- The answer of the first where it has one, else the second's. -/
theorem form_flat {l r : Level} (h : Level.Flat.flatCode l r ≠ 0) : Level.form l r = Level.Flat.flatCode l r := by
  unfold Level.form; rw [ite_eq_right h]

theorem form_nf {l r : Level} (h : Level.Flat.flatCode l r = 0) : Level.form l r = Level.Nf.nfCode l r := by
  unfold Level.form; rw [ite_eq_left h]

/-! ## The callers' tests -/

theorem t_zero {r : BitVec 64} {c : Nat} (hc : c < 8) (h : r = BitVec.ofNat 64 c) (hz : BitVec.setWidth 32 r = 0#32) : c = 0 := by
  subst h
  have h1 := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  omega

theorem t_pos {r : BitVec 64} {c : Nat} (h : r = BitVec.ofNat 64 c) (hz : (BitVec.setWidth 32 r == 0#32) = false) : c ≠ 0 := by
  rintro rfl
  rw [h] at hz
  exact absurd hz (by decide)

theorem ocode_some (b : Bool) : ConLecheX86.Prove.Lvl.LvlC.ocode (some b) = b.toNat := by cases b <;> rfl

/-- `xorl %edx, %edx; cmpl $7, %eax; sete %dl`. -/
theorem t_seven {r : BitVec 64} {c : Nat} (hc : c < 8) (h : r = BitVec.ofNat 64 c) : (BitVec.setWidth 32 r == 7#32) = (c == 7) := by
  subst h
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h1
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
    omega
  · rintro rfl; rfl

/-- `andl $1, %eax`. -/
theorem t_bit {r : BitVec 64} {c : Nat} (hc : c < 8) (h : r = BitVec.ofNat 64 c) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r &&& 1#32)).toNat = (c % 2 == 1).toNat := by
  subst h
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

end ConLecheX86.F2.Prove.Lvl.FormC
