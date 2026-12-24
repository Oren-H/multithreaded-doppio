-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F10.HoistPureC16

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F10.Prep

namespace ConLecheX86.Prove.F10.HoistC16

/-! ## `orderOf`'s keys and comparison -/

/-- `orderOf`'s key of position `k`. -/
private def keyO (target : Std.HashMap Nat Nat) (k : Nat) : Nat × Nat × Nat :=
  match target[k]? with
  | some t => (t, 0, k)
  | none => (k, 1, k)

/-- `orderOf`'s strict comparison. -/
private def ltO (target : Std.HashMap Nat Nat) (a b : Nat) : Bool :=
  let (ta, sa, ka) := keyO target a
  let (tb, sb, kb) := keyO target b
  ta < tb || (ta == tb && (sa < sb || (sa == sb && ka < kb)))

private theorem orderOf_def (n : Nat) (target : Std.HashMap Nat Nat) :
    orderOf n target = (List.range n).mergeSort (fun a b => !ltO target b a) := rfl

/-- The strict lexicographic order on triples. -/
private def LexLt (x y : Nat × Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

private theorem ltO_iff (target : Std.HashMap Nat Nat) (a b : Nat) :
    ltO target a b = true ↔ LexLt (keyO target a) (keyO target b) := by
  unfold ltO
  generalize keyO target a = x
  generalize keyO target b = y
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp [LexLt]

private theorem leO_iff (target : Std.HashMap Nat Nat) (a b : Nat) :
    (!ltO target b a) = true ↔ ¬ LexLt (keyO target b) (keyO target a) := by
  rw [← ltO_iff]
  cases ltO target b a <;> simp

private theorem keyO_third (target : Std.HashMap Nat Nat) (k : Nat) : (keyO target k).2.2 = k := by
  unfold keyO
  split <;> rfl

private theorem lexLt_irrefl (x : Nat × Nat × Nat) : ¬ LexLt x x := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [LexLt]
  omega

private theorem lexLt_asymm {x y : Nat × Nat × Nat} (h : LexLt x y) : ¬ LexLt y x := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [LexLt] at h ⊢
  omega

private theorem lexLe_trans {x y z : Nat × Nat × Nat} (h1 : ¬ LexLt y x) (h2 : ¬ LexLt z y) : ¬ LexLt z x := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := z
  simp only [LexLt] at h1 h2 ⊢
  omega

private theorem lexLe_total (x y : Nat × Nat × Nat) : ¬ LexLt y x ∨ ¬ LexLt x y := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [LexLt]
  omega

private theorem lexLe_antisymm {x y : Nat × Nat × Nat} (h1 : ¬ LexLt y x) (h2 : ¬ LexLt x y) : x.2.2 = y.2.2 := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [LexLt] at h1 h2 ⊢
  omega

/-! ## The machine's merge: its keys, sortedness, members -/

private theorem keyO_filter {n : Nat} {target : Std.HashMap Nat Nat} {p q : Nat}
    (hq : q ∈ (List.range' (p + 1) (n - (p + 1))).filter (fun q => target[q]? == some p)) :
    keyO target q = (p, 0, q) := by
  have ht : target[q]? = some p := by simpa using (List.mem_filter.1 hq).2
  simp [keyO, ht]

private theorem keyO_last {target : Std.HashMap Nat Nat} {p q : Nat}
    (hq : q ∈ (if target[p]? = none then [p] else [])) : keyO target q = (q, 1, q) ∧ q = p := by
  split at hq
  · rename_i hp
    obtain rfl := List.mem_singleton.1 hq
    simp [keyO, hp]
  · simp at hq

private theorem keyO_mergeAt {n : Nat} {target : Std.HashMap Nat Nat} {p q : Nat}
    (hq : q ∈ mergeAt n target p) : (keyO target q).1 = p := by
  unfold mergeAt at hq
  rcases List.mem_append.1 hq with hq | hq
  · rw [keyO_filter hq]
  · obtain ⟨h1, h2⟩ := keyO_last hq
    rw [h1, h2]

private theorem mergeAt_sorted (n : Nat) (target : Std.HashMap Nat Nat) (p : Nat) :
    (mergeAt n target p).Pairwise (fun a b => LexLt (keyO target a) (keyO target b)) := by
  unfold mergeAt
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine (List.Pairwise.filter _ (List.pairwise_lt_range' (s := p + 1) (n := n - (p + 1)))).imp_of_mem ?_
    intro a b ha hb hab
    rw [keyO_filter ha, keyO_filter hb]
    simp [LexLt, hab]
  · split <;> simp
  · intro a ha b hb
    rw [keyO_filter ha, (keyO_last hb).1, (keyO_last hb).2]
    simp [LexLt]

private theorem mergeList_sorted (n : Nat) (target : Std.HashMap Nat Nat) :
    (mergeList n target).Pairwise (fun a b => LexLt (keyO target a) (keyO target b)) := by
  unfold mergeList
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => mergeAt_sorted n target p, ?_⟩
  refine List.pairwise_lt_range.imp ?_
  intro p1 p2 hp x hx y hy
  have h1 := keyO_mergeAt hx
  have h2 := keyO_mergeAt hy
  simp only [LexLt]
  omega

private theorem mergeList_nodup (n : Nat) (target : Std.HashMap Nat Nat) : (mergeList n target).Nodup :=
  (mergeList_sorted n target).imp fun {a b} h heq => by
    subst heq
    exact lexLt_irrefl _ h

private theorem mem_mergeList {n : Nat} {target : Std.HashMap Nat Nat}
    (h : ∀ q t, target[q]? = some t → t < q ∧ q < n) (a : Nat) : a ∈ mergeList n target ↔ a < n := by
  unfold mergeList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, ha⟩
    have hp := List.mem_range.1 hp
    unfold mergeAt at ha
    rcases List.mem_append.1 ha with ha | ha
    · have := List.mem_range'_1.1 (List.mem_filter.1 ha).1
      omega
    · rw [(keyO_last ha).2]
      exact hp
  · intro ha
    cases ht : target[a]? with
    | some t =>
      obtain ⟨hta, han⟩ := h a t ht
      refine ⟨t, List.mem_range.2 (by omega), ?_⟩
      unfold mergeAt
      apply List.mem_append_left
      rw [List.mem_filter]
      exact ⟨List.mem_range'_1.2 ⟨by omega, by omega⟩, by simp [ht]⟩
    | none =>
      refine ⟨a, List.mem_range.2 ha, ?_⟩
      unfold mergeAt
      apply List.mem_append_right
      simp [ht]

private theorem mergeList_perm' (n : Nat) (target : Std.HashMap Nat Nat)
    (h : ∀ q t, target[q]? = some t → t < q ∧ q < n) : (mergeList n target).Perm (List.range n) :=
  (List.perm_ext_iff_of_nodup (mergeList_nodup n target) List.nodup_range).2 fun a => by
    rw [mem_mergeList h, List.mem_range]

theorem orderOf_eq_mergeList (n : Nat) (target : Std.HashMap Nat Nat)
    (h : ∀ q t, target[q]? = some t → t < q ∧ q < n) : orderOf n target = mergeList n target := by
  rw [orderOf_def]
  apply List.Perm.eq_of_pairwise (le := fun a b => (!ltO target b a) = true)
  · intro a b _ _ hab hba
    rw [leO_iff] at hab hba
    have := lexLe_antisymm hab hba
    rwa [keyO_third, keyO_third] at this
  · refine List.pairwise_mergeSort ?_ ?_ (List.range n)
    · intro a b c hab hbc
      rw [leO_iff] at hab hbc ⊢
      exact lexLe_trans hab hbc
    · intro a b
      rcases lexLe_total (keyO target a) (keyO target b) with h1 | h1
      · have : (!ltO target b a) = true := (leO_iff target a b).2 h1
        rw [this, Bool.true_or]
      · have : (!ltO target a b) = true := (leO_iff target b a).2 h1
        rw [this, Bool.or_true]
  · refine (mergeList_sorted n target).imp fun {a b} hab => ?_
    rw [leO_iff]
    exact lexLt_asymm hab
  · exact (List.mergeSort_perm _ _).trans (mergeList_perm' n target h).symm

theorem mergeList_perm (n : Nat) (target : Std.HashMap Nat Nat)
    (h : ∀ q t, target[q]? = some t → t < q ∧ q < n) : (mergeList n target).Perm (List.range n) :=
  mergeList_perm' n target h

theorem mergeList_empty (n : Nat) (target : Std.HashMap Nat Nat) (h : target.isEmpty = true) :
    mergeList n target = List.range n := by
  have hn : ∀ q, target[q]? = none := fun q => Std.HashMap.getElem?_of_isEmpty h
  have hm : mergeAt n target = fun p => [p] := by
    funext p
    unfold mergeAt
    simp [hn]
  unfold mergeList
  rw [hm, List.flatMap_singleton']

private theorem range_map_toArray (xs : Array DeclH) : ((List.range xs.size).map (xs[·]!)).toArray = xs := by
  apply Array.ext'
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp at h1
    rw [getElem!_pos xs i h1, Array.getElem_toList]

theorem hoistH_eq (st : Store) (xs : Array DeclH)
    (h : ∀ q t, (hoistTargetsH st xs)[q]? = some t → t < q ∧ q < xs.size) :
    hoistH st xs = ((mergeList xs.size (hoistTargetsH st xs)).map (xs[·]!)).toArray := by
  unfold hoistH
  dsimp only
  split
  · rename_i he
    rw [mergeList_empty _ _ he, range_map_toArray]
  · unfold applyHoistH
    rw [orderOf_eq_mergeList _ _ h]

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

theorem ofOrder_get (all : Array DeclH) (ol : List Nat) (hol : ∀ c ∈ ol, c < all.size) (p : Nat)
    (hp : p < ol.length) : (ofOrder all ol)[p]! = all[ol.getD p 0]! := by
  rw [ofOrder_eq all ol hol, getElem!_pos _ p (by simpa using hp)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

theorem ofOrder_map (all : Array DeclH) (ol : List Nat) (hol : ∀ c ∈ ol, c < all.size) (perm : List Nat)
    (hp : ∀ q ∈ perm, q < ol.length) :
    ofOrder all (perm.map (ol.getD · 0)) = (perm.map ((ofOrder all ol)[·]!)).toArray := by
  have hmem : ∀ c ∈ perm.map (ol.getD · 0), c < all.size := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    apply hol
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hp q hq), Option.getD_some]
    exact List.getElem_mem _
  rw [ofOrder_eq all _ hmem, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp]
  rw [ofOrder_get all ol hol q (hp q hq)]

end ConLecheX86.Prove.F10.HoistC16
