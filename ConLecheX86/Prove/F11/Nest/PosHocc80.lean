import ConLecheX86.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.MentionsGo
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Nest.PosHocc80L

/-! ## Reading a word of a read-only word list -/

/-- A read-only word list around cell `j`, in the shape `WordsAt`'s side-goal search wants. -/
theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

private theorem addr_idx {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

private theorem addr_at {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

/-- A 64-bit load inside a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD (off / 8) 0#64) := by
  rw [addr_idx hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64RO h

/-- A load of any width at the start of a word of a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in_low {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [addr_idx hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64RO_low h

/-- A narrow load at a byte offset (not 0) inside a word of a read-only word list (`movl 28(%rdx)` on the
`PH_NIDX` field of a PROG hole). -/
@[xside] theorem MemRd.of_words64RO_in_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (_hnz : off % 8 ≠ 0)
    (hw : off % 8 + w.bytes ≤ 8) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth w.bits) := by
  rw [addr_at hk]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  rw [← X86WP.Heap.wordOfBytes_bytesW64 _ _ _ hw]
  exact X86WP.Heap.MemRd.of_pts64RO_at h hw

/-! ## Reading a cell of a read-only u32 list at an index register -/

/-- A read-only u32 list around cell `j`, a machine word, in the shape the side-goal search wants. -/
theorem words32RO_cellB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    (a ↦₃₂ᵣ* vs) = ((a + j * 4#64) ↦₃₂ᵣ vs.getD j.toNat 0#32) ∗
      ((a ↦₃₂ᵣ* vs.take j.toNat) ∗ ((a + j * 4#64 + 4#64) ↦₃₂ᵣ* vs.drop (j.toNat + 1))) := by
  rw [ConLecheX86.Prove.F9.words32RO_splitB a j vs hj]
  exact sepConj_left_comm _ _ _

/-- `movl (%a,%idx,4), r`: cell `idx` of a read-only u32 list at `a` (`NC_NIDXS`). -/
@[xside] theorem MemRd.of_h32RO_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    (hk : ea = e) (hf : X86WP.Heap.Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂ᵣ* vs) ∗ F)
    (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD idx.toNat 0#32) := by
  subst hk; simp only [X86WP.Heap.Ix0Form] at hf; subst hf
  rw [words32RO_cellB a idx vs hb, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts32RO h

end ConLecheX86.Prove.F11.Nest.PosHocc80L

namespace ConLecheX86.Prove.F11.Nest.Pos

open ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l)
open ConLecheX86.Prove.F9 (words32RO_splitB)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]
