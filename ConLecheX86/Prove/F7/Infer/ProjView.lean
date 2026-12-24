import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.M3a.Shared
import ConLecheX86.Prove.F5.ReadC

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.Infer.Body.ProjView

/-- A table of the image has `numFields` bodies. -/
theorem tableOfK_size {V : EnvV} {ews : List (BitVec 64)} {off : List Nat} {k : Nat} {t : ProjTableH}
    (h : tableOfK V ews off k = some t) : t.bodies.size = t.numFields := by
  delta tableOfK at h
  split at h
  · split at h
    · cases h
      exact Array.size_ofFn
    · cases h
  · cases h

end ConLecheX86.Prove.F7.Infer.Body.ProjView
