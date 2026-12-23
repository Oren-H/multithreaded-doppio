import ConLecheX86.Prove.F11.TpdForm
import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.TpdEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.PartTpd

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)
open ConLecheX86.Prove.F9 (words32RO_splitB)

variable (T : TierI) [XHost]

/-- **One word of a read-only u64 array**, at the offset the text uses (`24(%rbx)` is `j = 3`): the words before
it, the word itself, the words after it. -/
theorem roWordAt (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (b ↦₆₄ᵣ* ws) = (b ↦₆₄ᵣ* ws.take j) ∗ ((b + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((b + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1)) := by
  rw [wordsRO_split b ws j, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  congr 1
  rw [show ws.drop j = ws.getD j 0#64 :: ws.drop (j + 1) from ?_]
  · rfl
  · rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl

omit [XHost] in
theorem pure_of_sat' {φ : Prop} {P F : SepProp} {m : Mem 64} (he : P ⊢ ⌜φ⌝ ∗ F) (h : m ⊨ P) : φ :=
  satisfies_pure (SepProp.Satisfies.mono he h)

theorem hsRO_intro {a : BitVec 64} {ws : List (BitVec 32)} {hs : List Handle}
    (h1 : ws.map BitVec.toNat = hs) (h2 : RdOK a (4 * ws.length)) : (a ↦₃₂ᵣ* ws) ⊢ HsRO a hs :=
  Entails.sepExists_right ws (pure_intro ⟨h1, h2⟩)

end ConLecheX86.Prove.F11.PartTpd
