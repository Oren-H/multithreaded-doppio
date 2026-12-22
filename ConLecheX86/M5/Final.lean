module

public import ConLecheX86.M5.ParseLink
public import ConLecheX86.M5.LinkEntries
public import ConLecheX86.M5.LinkInd

@[expose] public section

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

/-- The parts' links. -/
theorem partLinks : PartLinks :=
  ⟨relExt, startLink, nameLink, levelLink, exprLink, declLinkSimple, declLinkInd⟩

theorem parseStream_link {rd : LineReader} (hrd : ReaderSound rd) {room : Room} {st st' : Store}
    {b : ByteArray} {ds : Array DeclH} (hwf : st.WF) (h : parseStream rd room st b = .ok (st', ds)) :
    st'.WF ∧ st ≤ st' ∧
      ∃ r, Frontend.parseChunks [b] = .ok r ∧ ds.toList.mapM st'.decD = some r.decls.toList :=
  parseStream_link_of partLinks hrd hwf h

/-- The same for `parseBytes` (the built-in prelude: `parseExportD` is `parseBytes` of the UTF-8). -/
theorem parseStream_link_bytes {rd : LineReader} (hrd : ReaderSound rd) {room : Room}
    {st st' : Store} {b : ByteArray} {ds : Array DeclH} (hwf : st.WF)
    (h : parseStream rd room st b = .ok (st', ds)) :
    st'.WF ∧ st ≤ st' ∧
      ∃ r, Frontend.parseBytes b = .ok r ∧ ds.toList.mapM st'.decD = some r.decls.toList :=
  parseStream_link_bytes_of partLinks hrd hwf h

end ConLecheX86.Link.Parse
