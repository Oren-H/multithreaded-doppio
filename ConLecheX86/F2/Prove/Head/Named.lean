import ConLecheX86.F2.Prove.Head.RegStated
import ConLecheX86.F2.Prove.Head.ProjCuts
import ConLecheX86.F2.Prove.Head.NameFacts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE FireLive NFlagW flagNumW)
open ConLecheX86.Prove.F7.IotaB (IsName)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable [XHost]

/-! ## The value kept at a constant's node -/

/-- **`KeptValOK` from the view's law** of the kept values (`CvT9`). -/
theorem keptVal_ok {W : KView} (h : Pj.KvLaw W) : KeptValOK W := by
  intro fe x σ k n us hr hv
  obtain ⟨h1, h2⟩ := h hr.2.2.2.2 k ⟨n, us, ConLecheX86.Link.node?_of_viewE hv⟩
  rw [ConLecheX86.Prove.Kept.dec32_def] at h1
  exact ⟨h1, h2⟩

/-- **`RecLiveOK` at every view with the environment part.** -/
theorem recLive_ok (W : KView) : RecLiveOK W := fun hr hf => rec_live W hr hf

end ConLecheX86.F2.Prove.Head
