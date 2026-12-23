import ConLecheX86.F2.Compose.Bridge.MakerKnotC2
import ConLecheX86.F2.Compose.Bridge.LeafMakersA
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.Compose.Bridge.MakerLListX
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.Prove.Env.Halves (halves words_halves length_halves)
open ConLecheX86.Compose.Bridge.MakerLListX (lls_words32_split envCells_eb envCells_rb slice_eq liveL_of_decodeL)

namespace ConLecheX86.F2.Compose.Bridge.MakerLListX

/-! ## The environment's words as u32 cells -/

/-- **The u32 cells of a list inside the environment's image, carved out of the environment's cells**. -/
theorem envCells_u32s (S : BitVec 64) (e : EnvImg) (A : BitVec 64) (hs : List Handle)
    (het : e.et ≤ e.ews.length) (hrt : e.rt ≤ e.rws.length)
    (hu : ConLecheX86.F2.Prove.F11.Iota.PA.EnvU32At e A hs) :
    ∃ G, EnvCells S e = X86WP.Heap.pointsToWords32 A (ConLecheX86.Prove.F11.Leaf.u32s hs) ∗ G := by
  rcases hu with ⟨q, ⟨hA, hb, hpt⟩ | ⟨hA, hb, hpt⟩⟩
  · obtain ⟨G0, hG0⟩ := envCells_eb S e
    refine ⟨X86WP.Heap.pointsToWords32 e.eb ((halves e.ews).take q) ∗
      X86WP.Heap.pointsToWords32 (A + BitVec.ofNat 64 (4 * hs.length))
        (((halves e.ews).drop q).drop hs.length) ∗ G0, ?_⟩
    rw [hG0, words_halves,
      lls_words32_split e.eb (halves e.ews) q (by rw [length_halves]; omega),
      lls_words32_split _ ((halves e.ews).drop q) hs.length
        (by rw [List.length_drop, length_halves]; omega),
      slice_eq e.ews q hs (by omega) hpt, ← hA]
    ac_rfl
  · obtain ⟨G0, hG0⟩ := envCells_rb S e
    refine ⟨X86WP.Heap.pointsToWords32 e.rb ((halves e.rws).take q) ∗
      X86WP.Heap.pointsToWords32 (A + BitVec.ofNat 64 (4 * hs.length))
        (((halves e.rws).drop q).drop hs.length) ∗ G0, ?_⟩
    rw [hG0, words_halves,
      lls_words32_split e.rb (halves e.rws) q (by rw [length_halves]; omega),
      lls_words32_split _ ((halves e.rws).drop q) hs.length
        (by rw [List.length_drop, length_halves]; omega),
      slice_eq e.rws q hs (by omega) hpt, ← hA]
    ac_rfl

variable [XHost]

/-- **A list inside the image is readable**. -/
theorem envAcc_rdOK (e : EnvImg) (A : BitVec 64) (hs : List Handle) (het : e.et ≤ e.ews.length)
    (hrt : e.rt ≤ e.rws.length) (ha : EnvAcc e) (hu : ConLecheX86.F2.Prove.F11.Iota.PA.EnvU32At e A hs) :
    RdOK A (4 * hs.length) := by
  rcases hu with ⟨q, ⟨hA, hb, -⟩ | ⟨hA, hb, -⟩⟩
  · rw [hA]; exact RdOK.sub (RdOK.of_wr ha.1) (4 * q) (4 * hs.length) (by omega)
  · rw [hA]; exact RdOK.sub (RdOK.of_wr ha.2.2.2) (4 * q) (4 * hs.length) (by omega)

/-! ## The bridge -/

end ConLecheX86.F2.Compose.Bridge.MakerLListX
