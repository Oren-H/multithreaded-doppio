import ConLecheX86.Prove.F1.ObjKindTy
import ConLecheX86.Prove.F1.ObjKindCt
import ConLecheX86.Prove.F1.ObjKindRc
import ConLecheX86.Prove.F1.ObjKindRu
import ConLecheX86.Prove.F1.ObjKindInd

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

theorem final_all {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {c : Cells} {o : Nat} {kvs : List (String × Json)}
    {seen : UInt32} {st : (kindOf k).σ}
    (h : decodeMembers (kindOf k).fields kvs 0 (kindOf k).init = .ok (seen, st)) (hm : MembersAt k c o kvs)
    (hreq : seen &&& (kindOf k).req = (kindOf k).req) (hw0 : wn (areaOf k c).W o = seen.toNat) :
    BlockAt k c.LA c.IA c.RA o ((kindOf k).fin st) := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact final_ty h hm hreq hw0
  · exact final_ct h hm hreq hw0
  · exact final_rc h hm hreq hw0
  · exact final_ru h hm hreq hw0
  · exact final_ind h hm hreq hw0

theorem obj_ok {k : Nat} {kvs : List (String × Json)} {seen : UInt32} {st : (kindOf k).σ}
    (h : decodeMembers (kindOf k).fields kvs 0 (kindOf k).init = .ok (seen, st))
    (hreq : seen &&& (kindOf k).req = (kindOf k).req) :
    decodeK k (.obj kvs) = .ok ((kindOf k).fin st) := by
  rw [dec_kind]
  simp only [decodeObject, h]
  show (if (seen &&& (kindOf k).req) != (kindOf k).req then Except.error DecodeErr.missingKey
    else Except.ok ((kindOf k).fin st)) = _
  simp [hreq]

/-- The required mask of kind `k` is the descriptor's. -/
theorem req_tab {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) : (kindOf k).req.toNat = (Desc.tabOf k).req := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

end ConLecheX86.Prove.F1.Obj
