import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Env.Contracts
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.ReduceProj

open ConLecheX86.Prove.F7

/-- The two words of a CREC that `reduce_proj` reads (the kind byte at `0(%rax)`, the type at `16(%rax)`) split
out of one list of the environment's cells. -/
theorem crec_words (base rax : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (ho : o + 2 < ws.length)
    (hax : rax = base + BitVec.ofNat 64 (8 * o)) :
    ∃ Rest : SepProp, (base ↦₆₄* ws) = (rax ↦₆₄ ws.getD o 0#64) ∗ ((rax + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗ Rest := by
  have h1 : 1 < (ws.drop (o + 1)).length := by simp only [List.length_drop]; lia
  refine ⟨((rax + 8#64) ↦₆₄* (ws.drop (o + 1)).take 1) ∗ ((base ↦₆₄* ws.take o) ∗
    ((rax + 8#64 + BitVec.ofNat 64 (8 * 1) + 8#64) ↦₆₄* (ws.drop (o + 1)).drop (1 + 1))), ?_⟩
  rw [words_cell base ws o (by lia), ← hax, words_cell (rax + 8#64) (ws.drop (o + 1)) 1 h1]
  have e : rax + 8#64 + BitVec.ofNat 64 (8 * 1) = rax + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have g : (ws.drop (o + 1)).getD 1 0#64 = ws.getD (o + 2) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [e, g]
  ac_rfl

end ConLecheX86.Prove.F7.ReduceProj
