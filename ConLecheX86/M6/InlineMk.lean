module

public import ConLecheX86.M6.PinsLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- Under `WF`, a handle whose node is `v` is what `intern v` returns, with the store unchanged. -/
theorem intern_of_node {st : Store} (hwf : st.WF) {v : Node} {h : Handle} (hn : st.node? h = some v) :
    st.intern v = some (h, st) := by
  unfold Store.intern
  rw [(hwf.index v h).mpr hn]

/-- `mkNAnon` returns `anonH` and keeps the store. -/
theorem InlineOK.mkNAnon {st : Store} {anonH lzH : Handle} (hwf : st.WF) (hin : InlineOK st anonH lzH) :
    st.mkNAnon = some (anonH, st) := by
  have hv : st.viewN? anonH = some .anonymous := decodeN_inv hin.anon
  have hn : st.node? anonH = some (.n .anonymous) := by
    unfold Store.viewN? at hv
    split at hv
    · rename_i w hw
      cases hv
      exact hw
    · cases hv
  exact intern_of_node hwf hn

/-- `mkLZero` returns `lzH` and keeps the store. -/
theorem InlineOK.mkLZero {st : Store} {anonH lzH : Handle} (hwf : st.WF) (hin : InlineOK st anonH lzH) :
    st.mkLZero = some (lzH, st) := by
  have hv : st.viewL? lzH = some .zero := decodeL_inv hin.lzero
  have hn : st.node? lzH = some (.l .zero) := by
    unfold Store.viewL? at hv
    split at hv
    · rename_i w hw
      cases hv
      exact hw
    · cases hv
  exact intern_of_node hwf hn

end ConLecheX86.Link
