import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.IotaRecBLoops
import ConLecheX86.F2.Prove.F7.IotaRecBCase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.MakerKnot (ext_of_intern storeStep_of_intern bvarOK_of_intern2)

namespace ConLecheX86.F2.Compose.Bridge.L56

/-- `IsName` gives what the native contract asks of the name handle, under the store's `WF`. -/
theorem decodeN_of_isName {st : Store} (hwf : st.WF) {h : Handle}
    (hn : ConLecheX86.Prove.F7.IotaB.IsName st h) : (st.decodeN h).isSome := by
  obtain ⟨nm, hnm⟩ := hn
  exact hwf.decodes_node hnm

variable [XHost]

end ConLecheX86.F2.Compose.Bridge.L56
