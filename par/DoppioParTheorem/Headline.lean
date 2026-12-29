import DoppioParTheorem.Routines
import DoppioParBinary.Layer
import DoppioParBinary.Sha

/-!
**NOT CHECKED BY LEAN YET: a draft, until this line is gone.**

# The theorem about the bytes of `doppio-par`

`doppio_par_sound`: `SoundnessPar` (`par/DoppioParOs/Contract.lean`) of the file whose SHA-256 stands here. Taken for granted: Kraken's
semantics of x86-64, the decoder, the contract of Linux for the nine system calls (`parStep`), and that Lean's words have 64 bits.
-/

namespace Doppio.Par

/-- **Every run of `doppio-par` comes to its exit, and exits with 0 only if con-leche accepts the file.** -/
theorem doppio_par_sound.{w} (h64 : System.Platform.numBits = 64) :
    SoundnessPar.{w} binary 0x3af8d781225aa0dab7e2d8a29b490901afe7207aa6539c16a052421c7e8e7b12 :=
  Link.LayerPar.soundness_of (code := Theorem.C) (extra := Theorem.workerText) (ro := Theorem.R) binaryLayer binary_sha256
    Theorem.text_closed.base Theorem.parse_in Theorem.fold_in Theorem.worker_in (Theorem.routines_do h64) (fun _ h => h)

end Doppio.Par

#print axioms Doppio.Par.doppio_par_sound
