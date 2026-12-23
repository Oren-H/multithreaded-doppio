import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.Prove.F10.FrMainC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes runBytes_lits)
open ConLecheX86.F2.Prove.F9.RoChunks (rodata_data)
open ConLecheX86.Prove.F10.FrMain (preA preLenA)
open ConLecheX86.F2.Compose.Value (preIdx preWordCount preLen prelude3 prelude3_length
  rodata_preIdx rodata_preLen)

namespace ConLecheX86.F2.Tables.FrPre

/-- The run's 1,127 directives as literal words (width and value), the form `runBytes_lits` takes. -/
def preLits : List (Nat × Int64) :=
  ((ConLecheX86.Text.Version14.rodata.drop (preIdx + 1)).take preWordCount).filterMap litOf

theorem pre_run :
    (ConLecheX86.Text.Version14.rodata.drop (preIdx + 1)).take preWordCount = preLits.map litDir := by
  decide +kernel

/-- **Step 2**: their bytes are the prelude's bytes, and three more. -/
theorem pre_bytes : preLits.flatMap litBytes = prelude3 ++ (preLits.flatMap litBytes).drop preLen := by
  conv => lhs; rw [← List.take_append_drop preLen (preLits.flatMap litBytes)]
  rw [show (preLits.flatMap litBytes).take preLen = prelude3 by decide +kernel]

/-- **Step 3**: the chunk at the label's address is the prelude's bytes beside the three that follow, at every
addressing function (a run of literals has the same bytes everywhere).

The address is written out as `(Kraken.Labels.label! "fr_main__prelude_text").toBitVec`, not as the equal
abbreviation `preA`: this lemma is used to REWRITE the split's equality, and
`rw` matches syntactically and does not unfold a reducible abbreviation on the way.  The two exported theorems
below state `preA`, which they may, because `exact` closes up to definitional equality. -/
theorem pre_chunk [Kraken.Labels] [X86WP.XHost] (addr : Nat → Int64) :
    ((Kraken.Labels.label! "fr_main__prelude_text").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version14.rodata.drop (preIdx + 1)).take preWordCount) (preIdx + 1))
      = ((Kraken.Labels.label! "fr_main__prelude_text").toBitVec ↦ᵣ prelude3) ∗
        (((Kraken.Labels.label! "fr_main__prelude_text").toBitVec + BitVec.ofNat 64 preLen) ↦ᵣ
          (preLits.flatMap litBytes).drop preLen) := by
  conv => lhs; rw [pre_run, runBytes_lits, pre_bytes]
  rw [pointsToBytesRO_append, prelude3_length]

/-- The one-directive run after `fr_main__prelude_len`. -/
def lenLits : List (Nat × Int64) := [(8, Int64.ofNat preLen)]

theorem len_run :
    (ConLecheX86.Text.Version14.rodata.drop (preIdx - 2 + 1)).take 1 = lenLits.map litDir := by
  decide +kernel

/-- **Step 2**: its bytes are the word's bytes. -/
theorem len_bytes : lenLits.flatMap litBytes = unpack64 (BitVec.ofNat 64 preLen) := by
  decide +kernel

/-- **Step 3**: the chunk at the length label's address IS the length word. -/
theorem len_chunk [Kraken.Labels] [X86WP.XHost] (addr : Nat → Int64) :
    ((Kraken.Labels.label! "fr_main__prelude_len").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version14.rodata.drop (preIdx - 2 + 1)).take 1) (preIdx - 2 + 1))
      = ((Kraken.Labels.label! "fr_main__prelude_len").toBitVec ↦₆₄ᵣ BitVec.ofNat 64 preLen) := by
  rw [len_run, runBytes_lits, len_bytes, pointsTo64RO_eq_pointsToBytesRO]

variable [XHost]

/-- **`hp`**: the prelude's bytes are the image of the `.rodata` run at `fr_main__prelude_text`, the rest of the
image the frame. -/
theorem fr_pre_image {code : Program} {k0 k1 : Nat} (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    ∃ Xp, textImage code ConLecheX86.Text.Version14.rodata k0 k1 = (preA ↦ᵣ prelude3) ∗ Xp := by
  have h := ConLecheX86.Compose.RoSplit.image_at_label (code := code) (k0 := k0) preWordCount hro
    rodata_data rodata_preIdx
  rw [pre_chunk, sepConj_assoc] at h
  exact ⟨_, h⟩

/-- **`hw`**: the length word is the image of the one-`.quad` run at `fr_main__prelude_len`. -/
theorem fr_pre_len_image {code : Program} {k0 k1 : Nat}
    (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    ∃ Xw, textImage code ConLecheX86.Text.Version14.rodata k0 k1
      = (preLenA ↦₆₄ᵣ BitVec.ofNat 64 prelude3.length) ∗ Xw := by
  have h := ConLecheX86.Compose.RoSplit.image_at_label (code := code) (k0 := k0) 1 hro rodata_data
    rodata_preLen.1
  rw [len_chunk] at h
  rw [prelude3_length]
  exact ⟨_, h⟩

end ConLecheX86.F2.Tables.FrPre
