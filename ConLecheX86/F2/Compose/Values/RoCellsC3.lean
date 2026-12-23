import ConLecheX86Text.Version14
import ConLecheX86.Prove.F10.BiInit.RoKeep249
import ConLecheX86.Prove.F9.RoChunks113
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86Text.F2
import ConLecheX86.F2.Roots.TieRodata

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Text
open ConLecheX86.Prove.F9.ClCheck (RO3)
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes runBytes_lits)
open ConLecheX86.Prove.F10.BiInit (stepsA nstepsA strlenA strsA RoCells)
open ConLecheX86.Prove.F10.BiInit.PartRo (groupFrame image_bytes_at roCells_keep)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (biSteps_length biStrs_length)

namespace ConLecheX86.F2.Compose.Values.RoCellsC3

theorem f2_rodata_data : ∀ d ∈ ConLecheX86.Text.Version14.rodata, isInstrDir d = false :=
  ConLecheX86.F2.Roots.TieRodata.rodata_data_f2

theorem f2_rodata_nsteps :
    ConLecheX86.Text.Version14.rodata[0]? = some (.label "bi_init__nsteps") := by
  decide +kernel

theorem f2_rodata_strlen :
    ConLecheX86.Text.Version14.rodata[2]? = some (.label "bi_init__strlen") := by
  decide +kernel

theorem f2_rodata_steps :
    ConLecheX86.Text.Version14.rodata[4]? = some (.label "bi_init__steps") := by
  decide +kernel

theorem f2_rodata_strs :
    ConLecheX86.Text.Version14.rodata[1691]? = some (.label "bi_init__strs") := by
  decide +kernel

/-- The pinned step words as the contract holds them (`FrPreGhost.biG`'s `bi.ws`). -/
abbrev biWs : List (BitVec 64) := ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)

theorem biWs_length : biWs.length = 1686 := by rw [List.length_map]; exact biSteps_length

def nstepsLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 1).take 1).filterMap litOf
def strlenLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3).take 1).filterMap litOf
def stepsLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 5).take 1686).filterMap litOf
def strsLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 1692).take 49).filterMap litOf

theorem nsteps_run : (ConLecheX86.Text.Version14.rodata.drop 1).take 1 = nstepsLits.map litDir := by decide +kernel
theorem strlen_run : (ConLecheX86.Text.Version14.rodata.drop 3).take 1 = strlenLits.map litDir := by decide +kernel
theorem steps_run : (ConLecheX86.Text.Version14.rodata.drop 5).take 1686 = stepsLits.map litDir := by decide +kernel
theorem strs_run : (ConLecheX86.Text.Version14.rodata.drop 1692).take 49 = strsLits.map litDir := by decide +kernel

theorem nsteps_bytes : nstepsLits.flatMap litBytes = unpack64 (BitVec.ofNat 64 1686) := by decide +kernel
theorem strlen_bytes : strlenLits.flatMap litBytes = unpack64 (BitVec.ofNat 64 391) := by decide +kernel
theorem steps_bytes : stepsLits.flatMap litBytes = unpackL biWs := by decide +kernel

/-- The strings' run is 392 bytes: the 391 string bytes and the 1 the last `.quad` pads with. -/
theorem strs_bytes :
    strsLits.flatMap litBytes =
      ConLecheX86.Model.Builtin.biStrs.map UInt8.toBitVec ++ [0#8] := by
  decide +kernel

/-! ## The four equalities `roCells_keep` takes -/

variable [XHost] {code : Program} {k0 k1 : Nat}

/-- **The step table** at `bi_init__steps`: 1686 words, the pinned table. -/
theorem steps_eq (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    textImage code ConLecheX86.Text.Version14.rodata k0 k1 =
      (stepsA ↦₆₄ᵣ* biWs) ∗ groupFrame code ConLecheX86.Text.Version14.rodata k0 k1 4 1686 := by
  rw [pointsToWords64RO_eq_pointsToBytesRO]
  exact image_bytes_at (m := 1686) hro f2_rodata_data f2_rodata_steps
    (by rw [steps_run, runBytes_lits, steps_bytes])

/-- **The count word** at `bi_init__nsteps`. -/
theorem nsteps_eq (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    textImage code ConLecheX86.Text.Version14.rodata k0 k1 =
      (nstepsA ↦₆₄ᵣ BitVec.ofNat 64 biWs.length) ∗ groupFrame code ConLecheX86.Text.Version14.rodata k0 k1 0 1 := by
  rw [biWs_length, pointsTo64RO_eq_pointsToBytesRO]
  exact image_bytes_at (m := 1) hro f2_rodata_data f2_rodata_nsteps
    (by rw [nsteps_run, runBytes_lits, nsteps_bytes])

/-- **The string length word** at `bi_init__strlen`. -/
theorem strlen_eq (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    textImage code ConLecheX86.Text.Version14.rodata k0 k1 =
      (strlenA ↦₆₄ᵣ BitVec.ofNat 64 ConLecheX86.Model.Builtin.biStrs.length) ∗
        groupFrame code ConLecheX86.Text.Version14.rodata k0 k1 2 1 := by
  rw [biStrs_length, pointsTo64RO_eq_pointsToBytesRO]
  exact image_bytes_at (m := 1) hro f2_rodata_data f2_rodata_strlen
    (by rw [strlen_run, runBytes_lits, strlen_bytes])

/-- **The string block** at `bi_init__strs`, with the padding bytes of the last `.quad` in the frame. -/
theorem strs_eq (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    textImage code ConLecheX86.Text.Version14.rodata k0 k1 =
      (strsA ↦ᵣ ConLecheX86.Model.Builtin.biStrs.map UInt8.toBitVec) ∗
        (((strsA + BitVec.ofNat 64 391) ↦ᵣ [0#8]) ∗
          groupFrame code ConLecheX86.Text.Version14.rodata k0 k1 1691 49) := by
  rw [image_bytes_at (m := 49) (code := code) (k0 := k0) hro f2_rodata_data
      f2_rodata_strs (by rw [strs_run, runBytes_lits, strs_bytes]),
    pointsToBytesRO_append, List.length_map, biStrs_length, sepConj_assoc]

/-- **`RoCells` at the pinned text**, `RO3` in and `RO3` back out: `roCells_keep` with its four equalities
discharged. The table is the pinned one, which is what `FrPreGhost.biG` puts in the ghost. -/
theorem roCells_c3 (a : CallArgs) (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    RO3 code ConLecheX86.Text.Version14.rodata k0 k1 a ⊢
      RoCells biWs ConLecheX86.Model.Builtin.biStrs ∗ RO3 code ConLecheX86.Text.Version14.rodata k0 k1 a :=
  roCells_keep a _ _ _ _ (steps_eq hro) (nsteps_eq hro) (strlen_eq hro) (strs_eq hro)

end ConLecheX86.F2.Compose.Values.RoCellsC3

/-! ## The axioms of what this file adds -/
