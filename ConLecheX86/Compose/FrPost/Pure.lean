import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.Prove.F10.FrMainPure

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F1.Decl (DeclImg DeclsOK DeclAcc RecAt)
open ConLecheX86.Prove.F9.Decl (DeclShape RecsV AccD)
open ConLecheX86.Prove.F10.Prep (ofOrder)

namespace ConLecheX86.Compose.FrPost

open ConLecheX86.Prove.F9.IfaceWhole

/-! ## `ofOrder`: the records an order names, when every entry is in range -/

/-- `ofOrder` as a list. -/
theorem ofOrder_toList (all : Array DeclH) (cs : List Nat) :
    (ofOrder all cs).toList = cs.filterMap (all[·]?) := by simp [ofOrder]

theorem ofOrder_cons {all : Array DeclH} {c : Nat} {cs : List Nat} (hc : c < all.size) :
    (ofOrder all (c :: cs)).toList = all[c] :: (ofOrder all cs).toList := by
  rw [ofOrder_toList, ofOrder_toList, List.filterMap_cons, Array.getElem?_eq_getElem hc]

/-- The order names as many records as it has entries. -/
theorem ofOrder_length {all : Array DeclH} :
    ∀ {cs : List Nat}, (∀ c ∈ cs, c < all.size) → (ofOrder all cs).toList.length = cs.length
  | [], _ => by simp [ofOrder_toList]
  | c :: cs, h => by
    rw [ofOrder_cons (h c (List.mem_cons_self ..)), List.length_cons, List.length_cons,
      ofOrder_length (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- Entry `i` of the order names record `cs.getD i 0` of `all`. -/
theorem ofOrder_getElem? {all : Array DeclH} :
    ∀ {cs : List Nat}, (∀ c ∈ cs, c < all.size) → ∀ {i : Nat}, i < cs.length →
      (ofOrder all cs).toList[i]? = all[cs.getD i 0]?
  | [], _, i, hi => by simp at hi
  | c :: cs, h, 0, _ => by
    rw [ofOrder_cons (h c (List.mem_cons_self ..)), List.getElem?_cons_zero, List.getD_cons_zero,
      Array.getElem?_eq_getElem (h c (List.mem_cons_self ..))]
  | c :: cs, h, i + 1, hi => by
    rw [ofOrder_cons (h c (List.mem_cons_self ..)), List.getElem?_cons_succ, List.getD_cons_succ]
    exact ofOrder_getElem? (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by simpa using hi)

/-- Every record the order names is one of `all`. -/
theorem mem_ofOrder {all : Array DeclH} :
    ∀ {cs : List Nat}, (∀ c ∈ cs, c < all.size) → ∀ {r : DeclH}, r ∈ (ofOrder all cs).toList →
      r ∈ all.toList
  | [], _, r, hr => by simp [ofOrder_toList] at hr
  | c :: cs, h, r, hr => by
    rw [ofOrder_cons (h c (List.mem_cons_self ..))] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · simpa using Array.getElem_mem (h c (List.mem_cons_self ..))
    · exact mem_ofOrder (fun c hc => h c (List.mem_cons_of_mem _ hc)) hr

/-! ## The records' handles are live -/

/-- A decoding expression handle is a node of the store. -/
theorem node_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) :
    ∃ v, st.node? h = some (.e v) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hd
  cases hnode : st.node? h with
  | none => rw [Store.decodeE, Store.viewE?, hnode] at he; cases he
  | some nd =>
    cases nd with
    | e v => exact ⟨v, rfl⟩
    | _ => rw [Store.decodeE, Store.viewE?, hnode] at he; cases he

/-- A decoding constant value decodes its name and its type. -/
theorem decCV_parts {st : Store} {cv : CValH} (h : (st.decCV cv).isSome) :
    (st.decodeN cv.name).isSome ∧ (st.decodeE cv.type).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  unfold Store.decCV at hv
  cases hn : st.decodeN cv.name with
  | none => rw [hn] at hv; simp at hv
  | some n =>
    cases hl : st.decNs cv.lps with
    | none => rw [hn, hl] at hv; simp at hv
    | some l =>
      cases he : st.decodeE cv.type with
      | none => rw [hn, hl, he] at hv; simp at hv
      | some t => exact ⟨rfl, rfl⟩

/-! ## DECL's shape -/

theorem declShape_of_declsOK {all : Array DeclH} {d : DeclImg} (h : DeclsOK all d)
    (hbb : d.bb.toNat + 8 * d.bw.length < 2 ^ 64)
    (hdb : d.db.toNat + 8 * d.dw.length < 2 ^ 64) : DeclShape d :=
  ⟨h.nle, h.dlen, h.cap58, h.blen ▸ h.bcap32, h.blen ▸ h.tle, hbb, hdb⟩

/-! ## The pure conjuncts of `FrontOut` -/

variable [XHost]

end ConLecheX86.Compose.FrPost
