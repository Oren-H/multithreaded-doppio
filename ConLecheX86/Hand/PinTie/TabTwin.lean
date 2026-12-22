import ConLecheX86.M6.PinsScan

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model ConLecheX86.Model.Pins

inductive T where
  | leaf (v : Option PVal)
  | node (l r : T)

def T.empty : Nat → T
  | 0 => .leaf none
  | d + 1 => .node (T.empty d) (T.empty d)

def T.get : T → Nat → Option PVal
  | .leaf v, i => if i == 0 then v else none
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

def T.set : T → Nat → PVal → T
  | .leaf w, i, v => if i == 0 then .leaf (some v) else .leaf w
  | .node l r, i, v => if i % 2 == 0 then .node (l.set (i / 2) v) r else .node l (r.set (i / 2) v)

def getNF (look : Nat → Option PVal) : PRef → Option Name
  | .anon => some .anonymous
  | .idx i => match look i with | some (.n x) => some x | _ => none
  | .lzero => none

def getLF (look : Nat → Option PVal) : PRef → Option Level
  | .lzero => some .zero
  | .idx i => match look i with | some (.l x) => some x | _ => none
  | .anon => none

def getEF (look : Nat → Option PVal) : PRef → Option Expr
  | .idx i => match look i with | some (.e x) => some x | _ => none
  | _ => none

def entF (look : Nat → Option PVal) : PEnt → Option PVal
  | .ns p s => (getNF look p).map fun x => .n (.str x s)
  | .nn p i => (getNF look p).map fun x => .n (.num x i)
  | .ls u => (getLF look u).map fun x => .l (.succ x)
  | .lM u v => opt2 (fun x y => .l (.max x y)) (getLF look u) (getLF look v)
  | .lI u v => opt2 (fun x y => .l (.imax x y)) (getLF look u) (getLF look v)
  | .lp n => (getNF look n).map fun x => .l (.param x)
  | .b i => some (.e (.bvar i))
  | .f i ty => (getEF look ty).map fun x => .e (.fvar i x)
  | .s u => (getLF look u).map fun x => .e (.sort x)
  | .c n us => opt2 (fun x ys => .e (.const x ys)) (getNF look n) (us.mapM (getLF look))
  | .a f x => opt2 (fun y z => .e (.app y z)) (getEF look f) (getEF look x)
  | .lam ty b => opt2 (fun y z => .e (.lam y z)) (getEF look ty) (getEF look b)
  | .fa ty b => opt2 (fun y z => .e (.forallE y z)) (getEF look ty) (getEF look b)
  | .le ty v b => opt3 (fun y z w => .e (.letE y z w)) (getEF look ty) (getEF look v) (getEF look b)
  | .ln v => some (.e (.lit (.natVal v)))
  | .lstr s => some (.e (.lit (.strVal s)))
  | .p sn i e => opt2 (fun x y => .e (.proj x i y)) (getNF look sn) (getEF look e)

def tabT : Nat → T → List PEnt → Option T
  | _, t, [] => some t
  | j, t, en :: es =>
    match entF t.get en with
    | some v => tabT (j + 1) (t.set j v) es
    | none => none

def blobT (D : Nat) (bl : PBlob) : Option Expr := do getEF (← tabT 0 (T.empty D) bl.ents).get bl.root

/-- A trie of depth `d`: every path from the root has `d` nodes. -/
inductive T.Depth : Nat → T → Prop
  | leaf (v : Option PVal) : T.Depth 0 (.leaf v)
  | node {d : Nat} {l r : T} : T.Depth d l → T.Depth d r → T.Depth (d + 1) (.node l r)

theorem T.depth_empty : ∀ d, (T.empty d).Depth d
  | 0 => .leaf none
  | d + 1 => .node (T.depth_empty d) (T.depth_empty d)

theorem T.get_empty : ∀ d i, (T.empty d).get i = none
  | 0, i => by simp [T.empty, T.get]
  | d + 1, i => by
    simp only [T.empty, T.get]
    split <;> exact T.get_empty d _

theorem T.depth_set : ∀ {d : Nat} {t : T}, t.Depth d → ∀ i v, (t.set i v).Depth d
  | _, _, .leaf w, i, v => by
    simp only [T.set]; split
    · exact .leaf _
    · exact .leaf _
  | _, _, .node hl hr, i, v => by
    simp only [T.set]; split
    · exact .node (T.depth_set hl _ _) hr
    · exact .node hl (T.depth_set hr _ _)

theorem half_eq_iff {i j : Nat} (h : i % 2 = j % 2) : i / 2 = j / 2 ↔ i = j := by
  constructor
  · intro e; omega
  · intro e; rw [e]

theorem T.get_node (l r : T) (i : Nat) :
    (T.node l r).get i = if i % 2 = 0 then l.get (i / 2) else r.get (i / 2) := by
  simp only [T.get, beq_iff_eq]

theorem T.set_node (l r : T) (j : Nat) (v : PVal) :
    (T.node l r).set j v = if j % 2 = 0 then .node (l.set (j / 2) v) r else .node l (r.set (j / 2) v) := by
  simp only [T.set, beq_iff_eq]

theorem T.get_set : ∀ {d : Nat} {t : T}, t.Depth d → ∀ {j : Nat}, j < 2 ^ d → ∀ i v,
    (t.set j v).get i = if i = j then some v else t.get i
  | _, _, .leaf w, j, hj, i, v => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [T.set, T.get, beq_self_eq_true, ite_true]
    by_cases hi : i = 0 <;> simp [hi]
  | d + 1, _, .node hl hr, j, hj, i, v => by
    have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
    rw [T.set_node]
    by_cases hjp : j % 2 = 0
    · simp only [ite_eq_left hjp, T.get_node]
      by_cases hip : i % 2 = 0
      · simp only [ite_eq_left hip]
        rw [T.get_set hl hj2]
        by_cases hij : i = j
        · subst hij; simp
        · rw [ite_eq_right hij, ite_eq_right (fun h => hij ((half_eq_iff (by omega)).mp h))]
      · simp only [ite_eq_right hip]
        rw [ite_eq_right (show ¬ i = j by omega)]
    · simp only [ite_eq_right hjp, T.get_node]
      by_cases hip : i % 2 = 0
      · simp only [ite_eq_left hip]
        rw [ite_eq_right (show ¬ i = j by omega)]
      · simp only [ite_eq_right hip]
        rw [T.get_set hr hj2]
        by_cases hij : i = j
        · subst hij; simp
        · rw [ite_eq_right hij, ite_eq_right (fun h => hij ((half_eq_iff (by omega)).mp h))]

/-! ## The entry rule over the array is the entry rule over its reads -/

theorem getN_eq (tab : Array PVal) : getN tab = getNF (fun i => tab[i]?) := by
  funext p; cases p <;> rfl

theorem getL_eq (tab : Array PVal) : getL tab = getLF (fun i => tab[i]?) := by
  funext p; cases p <;> rfl

theorem getE_eq (tab : Array PVal) : getE tab = getEF (fun i => tab[i]?) := by
  funext p; cases p <;> rfl

theorem entE_eq (tab : Array PVal) (en : PEnt) : entE tab en = entF (fun i => tab[i]?) en := by
  cases en <;> simp only [entE, entF, getN_eq, getL_eq, getE_eq]

/-- Two lookups that agree everywhere give the same entry value. -/
theorem entF_congr {f g : Nat → Option PVal} (h : ∀ i, f i = g i) (en : PEnt) : entF f en = entF g en := by
  have : f = g := funext h
  rw [this]

/-! ## The table -/

/-- **The trie run and the array run agree**: where the trie reads as the array and there is room, both
fail together or both succeed with a trie that reads as the array. -/
theorem tabT_tabE {D : Nat} : ∀ (es : List PEnt) (tab : Array PVal) (t : T), t.Depth D →
    (∀ i, t.get i = tab[i]?) → tab.size + es.length ≤ 2 ^ D →
    (tabE tab es = none ∧ tabT tab.size t es = none) ∨
      ∃ tab' t', tabE tab es = some tab' ∧ tabT tab.size t es = some t' ∧ (∀ i, t'.get i = tab'[i]?)
  | [], tab, t, _, hr, _ => .inr ⟨tab, t, rfl, rfl, hr⟩
  | en :: es, tab, t, hd, hr, hroom => by
    have he : entF t.get en = entE tab en := by rw [entE_eq]; exact entF_congr hr en
    simp only [tabE, tabT, bind, Option.bind, he]
    cases hv : entE tab en with
    | none => exact .inl ⟨rfl, rfl⟩
    | some v =>
      simp only
      have hlt : tab.size < 2 ^ D := by simp at hroom; omega
      have hr' : ∀ i, (t.set tab.size v).get i = (tab.push v)[i]? := by
        intro i
        rw [T.get_set hd hlt, Array.getElem?_push, hr i]
      have := tabT_tabE es (tab.push v) (t.set tab.size v) (T.depth_set hd _ _) hr'
        (by simp at hroom ⊢; omega)
      simpa [Array.size_push] using this

/-- **The twin's value is the decoder's value**, for a blob of at most `2 ^ D` entries. -/
theorem blobT_eq (D : Nat) (bl : PBlob) (h : bl.ents.length ≤ 2 ^ D) : blobT D bl = blobE bl := by
  have := tabT_tabE bl.ents #[] (T.empty D) (T.depth_empty D) (fun i => by simp [T.get_empty]) (by simpa using h)
  unfold blobT blobE
  rcases this with ⟨h1, h2⟩ | ⟨tab', t', h1, h2, h3⟩
  · simp only [List.size_toArray, List.length_nil] at h2
    simp [bind, Option.bind, h1, show tabT 0 (T.empty D) bl.ents = none from h2]
  · have h2' : tabT 0 (T.empty D) bl.ents = some t' := h2
    simp only [bind, Option.bind, h1, h2', getE_eq]
    have : t'.get = fun i => tab'[i]? := funext h3
    rw [this]

end ConLecheX86.Hand.PinTie
