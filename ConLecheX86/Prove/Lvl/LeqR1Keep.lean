import ConLecheX86.Prove.Lvl.LeqR1Facts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC ConLecheX86.Prove.Lvl.LeqModel

namespace ConLecheX86.Prove.Lvl.LeqR1

/-- A handle that decodes to a level still decodes to it when the store only grows. -/
theorem decodeL_isSome_ext {st st' : Store} (hx : st.Ext st') {h : Nat}
    (hd : (st.decodeL h).isSome) : (st'.decodeL h).isSome := by
  rcases hu : st.decodeL h with _ | u
  · rw [hu] at hd; exact absurd hd (by simp)
  · rw [decodeL_ext hx hu]; rfl

/-- **`LArg` survives a call**: `rbx` and `rbp` are still levels of the state the callee left behind. -/
theorem LArg.ext {σ σ' : RState} (hx : σ.store.Ext σ'.store) {r : BitVec 64} (h : LArg σ r) :
    LArg σ' r := ⟨h.1, decodeL_isSome_ext hx h.2⟩

end ConLecheX86.Prove.Lvl.LeqR1
