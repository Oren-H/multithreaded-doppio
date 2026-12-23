import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Tier

open Kraken.X64

namespace ConLecheX86.Prove.F11

open ConLecheX86.Model

/-- Every u32 of a list is a live expression handle of the store. -/
def AllLive (st : Store) (vs : List (BitVec 32)) : Prop := ∀ v ∈ vs, ConLecheX86.Prove.F7.LiveE st v.toNat

/-- Every handle of a list is a live expression handle of the store. -/
def AllLiveH (st : Store) (hs : List Handle) : Prop := ∀ h ∈ hs, ConLecheX86.Prove.F7.LiveE st h

end ConLecheX86.Prove.F11
