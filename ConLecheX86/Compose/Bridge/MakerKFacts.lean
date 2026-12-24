import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.F7

namespace ConLecheX86.Compose.Bridge

/-- A live level handle decodes (under `WF`). -/
theorem decodeL_of_liveL {st : Store} {u : Handle} (hwf : st.WF)
    (hu : ConLecheX86.Prove.F7.Infer.LiveL st u) : (st.decodeL u).isSome := by
  unfold ConLecheX86.Prove.F7.Infer.LiveL at hu
  cases hv : st.viewL? u with
  | none => rw [hv] at hu; exact absurd hu (by simp)
  | some w => exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv

end ConLecheX86.Compose.Bridge
