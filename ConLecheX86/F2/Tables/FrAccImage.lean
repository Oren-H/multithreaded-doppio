import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.Prove.F10.FrMainC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (dirLen runBytes_length split_label)

namespace ConLecheX86.F2.Tables.FrAccImage

/-- **The first `n` bytes of a run of the `.rodata` are in the text's image**. -/
theorem imageSet_run [Host] {code ro : Program} {k0 k1 : Nat} (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) {pre run post : Program} (hsplit : ro = pre ++ run ++ post) {n : Nat}
    (hn : n ≤ (runBytes (fun i => Host.addrOf (k1 + i)) run pre.length).length) :
    ∀ m, m < n → ConLecheX86.Check.V2.ImageSet code ro k0 k1
      (((Host.addrOf (k1 + pre.length)).toBitVec.toNat + m) % 2 ^ 64) := by
  intro m hm
  have hb := backToBack_ro hro hdata pre.length hsplit rfl
  obtain ⟨i, d, hi, i', hi', he⟩ := runBytes_cover _ run pre.length hb m (by omega)
  have hro' : ro[pre.length + i]? = some d := by
    rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        rcases Nat.lt_or_ge i run.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hi), hi]
  exact Or.inr ⟨pre.length + i, d, hro', i', hi', he⟩

end ConLecheX86.F2.Tables.FrAccImage
