import X86WP.Mech.Conseq
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
open ConLecheX86.Prove.F10 (Mk0.mk0C Mk0.mkNAnonC Mk0.mkLZeroC)
open ConLecheX86.Prove.F11 (TierI mkNAnonK resName)

namespace ConLecheX86.Compose.Bridge.MakerK

/-! ## One intern: the store step, the growth, the model run -/

/-- The model's `Red.runW f` runs `.ok` with `f`'s answer, the state's store replaced. -/
theorem runW_of {f : Store → Option (Handle × Store)} {σ : RState} {h : Handle} {st' : Store}
    (hf : f σ.store = some (h, st')) : Red.runW f σ = .ok (h, { σ with store := st' }) := by
  simp [Red.runW, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set,
    StateT.set, Pure.pure, StateT.pure, Except.pure, Except.bind]

variable [XHost]

end ConLecheX86.Compose.Bridge.MakerK
