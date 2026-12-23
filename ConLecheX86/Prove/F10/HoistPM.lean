import ConLecheX86.Prove.F10.HoistSpec

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F10.Prep

namespace ConLecheX86.Prove.F10.Hoist

/-! ## `orderOf`'s keys and comparison -/

/-! ## The machine's merge: its keys, sortedness, members -/

/-! ## The records ORDER names -/

private theorem filterMap_getElem?_eq (all : Array DeclH) :
    ∀ (ol : List Nat), (∀ c ∈ ol, c < all.size) → ol.filterMap (all[·]?) = ol.map (all[·]!)
  | [], _ => rfl
  | c :: ol, h => by
    have hc := h c List.mem_cons_self
    rw [List.filterMap_cons, List.map_cons, getElem?_pos all c hc, getElem!_pos all c hc,
      filterMap_getElem?_eq all ol (fun c' h' => h c' (List.mem_cons_of_mem _ h'))]

private theorem ofOrder_eq (all : Array DeclH) (ol : List Nat) (hol : ∀ c ∈ ol, c < all.size) :
    ofOrder all ol = (ol.map (all[·]!)).toArray := by
  unfold ofOrder
  rw [filterMap_getElem?_eq all ol hol]

theorem ofOrder_size (all : Array DeclH) (ol : List Nat) (hol : ∀ c ∈ ol, c < all.size) :
    (ofOrder all ol).size = ol.length := by
  rw [ofOrder_eq all ol hol]
  simp

end ConLecheX86.Prove.F10.Hoist
