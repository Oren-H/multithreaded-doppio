module

public import ConLecheX86.M5.Final
public import ConLeche.Frontend.Prelude

@[expose] public section

namespace ConLecheX86.Link.Parse

open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse

/-- **L-PRELUDE.** A successful model parse of con-leche's embedded prelude text leaves records that
decode to the records of con-leche's built-in prelude `builtinPreludeE`. -/
theorem prelude_link {rd : LineReader} (hrd : ReaderSound rd) {room : Room} {st st' : Store}
    {pre : Array DeclH} (hwf : st.WF)
    (h : parseStream rd room st Frontend.builtinPreludeText.toUTF8 = .ok (st', pre)) :
    st'.WF ∧ st ≤ st' ∧
      ∃ P, Frontend.builtinPreludeE = .ok P ∧ pre.toList.mapM st'.decD = some P.decls.toList := by
  obtain ⟨hwf', hle, r, hr, hd⟩ := parseStream_link_bytes hrd hwf h
  refine ⟨hwf', hle, ⟨r.decls⟩, ?_, hd⟩
  unfold Frontend.builtinPreludeE Frontend.parseExportD
  rw [hr]
  rfl

end ConLecheX86.Link.Parse
