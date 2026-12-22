import ConLecheX86.M1.LinkBase
import ConLecheX86.FlushCone.Cap16.PromoteRename
import ConLecheX86.M1.LinkInternAux

namespace ConLecheX86.Model.Cap16

open ConLeche ConLecheX86.Model
open ConLecheX86.Cap16 (denoteAgree)

variable {st src tgt : Store} {rho : Handle → Handle} {h h' : Handle}

/-! ## The renaming of a node -/

/-! ## Reading a view off a node -/

theorem viewS_of {x : String} (hn : st.node? h = some (.s x)) : st.viewS? h = some x := by
  simp [Store.viewS?, hn]

theorem viewB_of_s {x : String} (hn : st.node? h = some (.s x)) : st.viewB? h = some x.toUTF8 := by
  simp [Store.viewB?, hn]

theorem viewB_of_bs {b : ByteArray} (hn : st.node? h = some (.bs b)) : st.viewB? h = some b := by
  simp [Store.viewB?, hn]

/-! ## A decoder of the wrong kind, and a handle with no node, give `none` -/

theorem decodeE_none (hv : st.viewE? h = none) : st.decodeE h = none := by
  rw [Store.decodeE.eq_def, hv]

theorem decodeL_none (hv : st.viewL? h = none) : st.decodeL h = none := by
  rw [Store.decodeL.eq_def, hv]

theorem decodeLs_none (hv : st.viewLs? h = none) : st.decodeLs h = none := by
  rw [Store.decodeLs, hv]

theorem decodeN_none (hv : st.viewN? h = none) : st.decodeN h = none := by
  rw [Store.decodeN.eq_def, hv]

theorem decodeS_none (hv : st.viewS? h = none) : st.decodeS h = none := by
  rw [Store.decodeS, hv]

theorem decodeB_none (hv : st.viewB? h = none) : st.decodeB h = none := by
  rw [Store.decodeB, hv]

/-! ## The decoders of the other kinds agree, for each kind of node -/

/-- An EXPRESSION node: the other decoders are `none` at both handles, so the expression decode is all
that has to be shown. -/
theorem agree_e {v v' : NodeE} (hn : src.node? h = some (.e v)) (hn' : tgt.node? h' = some (.e v'))
    (hE : tgt.decodeE h' = src.decodeE h) : denoteAgree src tgt h h' := by
  refine ⟨hE, ?_, ?_, ?_, ?_, ?_⟩
  · rw [decodeL_none (by simp [Store.viewL?, hn']), decodeL_none (by simp [Store.viewL?, hn])]
  · rw [decodeLs_none (by simp [Store.viewLs?, hn']), decodeLs_none (by simp [Store.viewLs?, hn])]
  · rw [decodeN_none (by simp [Store.viewN?, hn']), decodeN_none (by simp [Store.viewN?, hn])]
  · rw [decodeS_none (by simp [Store.viewS?, hn']), decodeS_none (by simp [Store.viewS?, hn])]
  · rw [decodeB_none (by simp [Store.viewB?, hn']), decodeB_none (by simp [Store.viewB?, hn])]

/-- A LEVEL node. -/
theorem agree_l {v v' : NodeL} (hn : src.node? h = some (.l v)) (hn' : tgt.node? h' = some (.l v'))
    (hL : tgt.decodeL h' = src.decodeL h) : denoteAgree src tgt h h' := by
  refine ⟨?_, hL, ?_, ?_, ?_, ?_⟩
  · rw [decodeE_none (by simp [Store.viewE?, hn']), decodeE_none (by simp [Store.viewE?, hn])]
  · rw [decodeLs_none (by simp [Store.viewLs?, hn']), decodeLs_none (by simp [Store.viewLs?, hn])]
  · rw [decodeN_none (by simp [Store.viewN?, hn']), decodeN_none (by simp [Store.viewN?, hn])]
  · rw [decodeS_none (by simp [Store.viewS?, hn']), decodeS_none (by simp [Store.viewS?, hn])]
  · rw [decodeB_none (by simp [Store.viewB?, hn']), decodeB_none (by simp [Store.viewB?, hn])]

/-- A LEVEL LIST node. -/
theorem agree_ls {us us' : List Handle} (hn : src.node? h = some (.ls us))
    (hn' : tgt.node? h' = some (.ls us')) (hLs : tgt.decodeLs h' = src.decodeLs h) :
    denoteAgree src tgt h h' := by
  refine ⟨?_, ?_, hLs, ?_, ?_, ?_⟩
  · rw [decodeE_none (by simp [Store.viewE?, hn']), decodeE_none (by simp [Store.viewE?, hn])]
  · rw [decodeL_none (by simp [Store.viewL?, hn']), decodeL_none (by simp [Store.viewL?, hn])]
  · rw [decodeN_none (by simp [Store.viewN?, hn']), decodeN_none (by simp [Store.viewN?, hn])]
  · rw [decodeS_none (by simp [Store.viewS?, hn']), decodeS_none (by simp [Store.viewS?, hn])]
  · rw [decodeB_none (by simp [Store.viewB?, hn']), decodeB_none (by simp [Store.viewB?, hn])]

/-- A NAME node. -/
theorem agree_n {v v' : NodeN} (hn : src.node? h = some (.n v)) (hn' : tgt.node? h' = some (.n v'))
    (hN : tgt.decodeN h' = src.decodeN h) : denoteAgree src tgt h h' := by
  refine ⟨?_, ?_, ?_, hN, ?_, ?_⟩
  · rw [decodeE_none (by simp [Store.viewE?, hn']), decodeE_none (by simp [Store.viewE?, hn])]
  · rw [decodeL_none (by simp [Store.viewL?, hn']), decodeL_none (by simp [Store.viewL?, hn])]
  · rw [decodeLs_none (by simp [Store.viewLs?, hn']), decodeLs_none (by simp [Store.viewLs?, hn])]
  · rw [decodeS_none (by simp [Store.viewS?, hn']), decodeS_none (by simp [Store.viewS?, hn])]
  · rw [decodeB_none (by simp [Store.viewB?, hn']), decodeB_none (by simp [Store.viewB?, hn])]

theorem agree_s {x : String} (hn : src.node? h = some (.s x)) (hn' : tgt.node? h' = some (.s x)) :
    denoteAgree src tgt h h' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [decodeE_none (by simp [Store.viewE?, hn']), decodeE_none (by simp [Store.viewE?, hn])]
  · rw [decodeL_none (by simp [Store.viewL?, hn']), decodeL_none (by simp [Store.viewL?, hn])]
  · rw [decodeLs_none (by simp [Store.viewLs?, hn']), decodeLs_none (by simp [Store.viewLs?, hn])]
  · rw [decodeN_none (by simp [Store.viewN?, hn']), decodeN_none (by simp [Store.viewN?, hn])]
  · rw [Store.decodeS, Store.decodeS, viewS_of hn, viewS_of hn']
  · rw [Store.decodeB, Store.decodeB, viewB_of_s hn, viewB_of_s hn']

/-- A STRING node over bytes that are the encoding of no string. -/
theorem agree_bs {b : ByteArray} (hn : src.node? h = some (.bs b)) (hn' : tgt.node? h' = some (.bs b)) :
    denoteAgree src tgt h h' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [decodeE_none (by simp [Store.viewE?, hn']), decodeE_none (by simp [Store.viewE?, hn])]
  · rw [decodeL_none (by simp [Store.viewL?, hn']), decodeL_none (by simp [Store.viewL?, hn])]
  · rw [decodeLs_none (by simp [Store.viewLs?, hn']), decodeLs_none (by simp [Store.viewLs?, hn])]
  · rw [decodeN_none (by simp [Store.viewN?, hn']), decodeN_none (by simp [Store.viewN?, hn])]
  · rw [decodeS_none (by simp [Store.viewS?, hn']), decodeS_none (by simp [Store.viewS?, hn])]
  · rw [Store.decodeB, Store.decodeB, viewB_of_bs hn, viewB_of_bs hn']

/-! ## The walk -/

end ConLecheX86.Model.Cap16
