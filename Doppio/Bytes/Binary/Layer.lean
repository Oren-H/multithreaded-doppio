module

public import Doppio.Headline.Layer
public import Doppio.Bytes.Binary.Parts.All
import all ConLecheX86Text.Version26
import all ConLecheX86Text.PinData_7dff9c53
import all Doppio.Start.Text

/-!
# The binary holds the two texts

`Doppio.binaryLayer`: what the proof of the theorem takes of the binary (`Doppio/Headline/Layer.lean`). Every field is
checked by Lean's kernel by evaluation on the bytes of `Doppio.binary`.

Written by `checker/maker/bytes_layer.py`; not to be edited.
-/

@[expose] public section

namespace Doppio

open Doppio.Bytes Doppio.Bytes.Binary

/-- The six routines of `checker/start/os.s` are in `.text` after the start code. -/
theorem binary_routines : Holds labels startText osStart osPart startTextSegment.filesz :=
  (Laid.of_fast (tables := true) binary_wf (by decide +kernel)).holds

/-- **The binary holds the start code, the six routines and the checker's text.** -/
def binaryLayer : Layer binary checkerCode checkerRodata where
  labels := labels
  start := startTextSegment
  startRo := startRodataSegment
  text := textSegment
  textRo := rodataSegment
  os := osStart
  loaded_eq := by decide +kernel
  code_eq := by decide +kernel
  entry_eq := by decide +kernel
  memsz_eq := by decide
  order := by decide
  start_holds := startCode_laid.holds
  startRo_holds := startTables_laid.holds
  os_holds := binary_routines
  os_at := by intro c; cases c <;> decide +kernel
  os_mov := by intro c; cases c <;> decide +kernel
  os_syscall := by intro c; cases c <;> decide +kernel
  os_ret := by intro c h; cases c <;> first | exact absurd rfl h | decide +kernel
  text_holds := checkerCode_laid.holds
  textRo_holds := checkerRodata_laid.holds
  code_dirs := List.all_eq_true.mpr checkerCode_laid.dirs
  ro_dirs := List.all_eq_true.mpr checkerRodata_laid.dirs

end Doppio
