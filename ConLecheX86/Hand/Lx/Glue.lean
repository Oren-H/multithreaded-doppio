import ConLecheX86.Hand.Lx.Contracts

open Kraken.X64

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Hand.Lx

/-- The table's words of a window made of a table and a pool. -/
theorem tblWs_append {tws pws : List (BitVec 64)} (h : tws.length = lxTblWordsN) : tblWs (tws ++ pws) = tws :=
  List.take_left' h

/-- The pool's words of a window made of a table and a pool. -/
theorem poolWs_append {tws pws : List (BitVec 64)} (h : tws.length = lxTblWordsN) : poolWs (tws ++ pws) = pws :=
  List.drop_left' h

/-- **LX's invariant from its parts**: the table's shape and meaning over the pool, the pool's invariant. -/
theorem LxOK.ofParts {st : Store} {lxb : BitVec 64} {tws pws : List (BitVec 64)}
    (hpl : pws.length = poolWordsN) (hsh : LxShape st (poolBase lxb) tws pws) (hp : PoolOK (poolBase lxb) pws)
    (hall : ∀ j e, lxImg (poolBase lxb) tws pws j = some e → EntOK st e) :
    LxOK st lxb (tws ++ pws) := by
  have ht : tws.length = lxTblWordsN := hsh.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_append, ht, hpl]
    rfl
  · rw [tblWs_append ht, poolWs_append ht]; exact hsh
  · rw [poolWs_append ht]; exact hp
  · rw [tblWs_append ht, poolWs_append ht]; exact hall

/-- **LX's invariant in parts**: the pool's length, the table's shape and meaning, the pool's invariant. -/
theorem LxOK.parts {st : Store} {lxb : BitVec 64} {ws : List (BitVec 64)} (h : LxOK st lxb ws) :
    (poolWs ws).length = poolWordsN ∧ LxShape st (poolBase lxb) (tblWs ws) (poolWs ws) ∧
      PoolOK (poolBase lxb) (poolWs ws) ∧
      ∀ j e, lxImg (poolBase lxb) (tblWs ws) (poolWs ws) j = some e → EntOK st e :=
  ⟨h.2.2.1.1, h.2.1, h.2.2.1, h.2.2.2⟩

end ConLecheX86.Hand.Lx
