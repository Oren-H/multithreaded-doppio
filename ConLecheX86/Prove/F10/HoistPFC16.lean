import ConLecheX86.Prove.F10.HoistPureC16

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F10.Prep

namespace ConLecheX86.Prove.F10.HoistC16

section Copied

open ConLecheX86.Link

private theorem idxLoop_eq {κ : Type} [BEq κ] [Hashable κ] (N : Nat) (namesF : Nat → List κ) :
    idxLoop N namesF = (List.range N).foldl (fun s i => (namesF i).foldl
      (fun s n => if (!s.contains n) = true then s.insert n i else s) s) ∅ := by
  simp only [idxLoop, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have h1 : ∀ i, (fun (n : κ) (s : Std.HashMap κ Nat) => if (!s.contains n) = true then (pure (ForInStep.yield (s.insert n i)) : Id _)
      else pure (ForInStep.yield s)) = fun n s => pure (ForInStep.yield (if (!s.contains n) = true then s.insert n i else s)) := by
    intro i; funext n s; split <;> rfl
  simp only [h1, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, ← List.range_eq_range']
  rfl

private theorem inner_fold_get {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (i : Nat) (x : κ) :
    ∀ (l : List κ) (s : Std.HashMap κ Nat),
    (l.foldl (fun s n => if (!s.contains n) = true then s.insert n i else s) s)[x]? =
      s[x]?.or (if l.contains x then some i else none)
  | [], s => by simp
  | n :: l, s => by
    rw [List.foldl_cons, inner_fold_get i x l]
    by_cases hc : s.contains n
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, List.contains_cons]
      by_cases hx : x = n
      · subst hx
        obtain ⟨j, hj⟩ : ∃ j, s[x]? = some j := by
          rw [Std.HashMap.contains_eq_isSome_getElem?] at hc; exact Option.isSome_iff_exists.1 hc
        simp [hj]
      · simp [beq_iff_eq, hx]
    · simp only [hc, Bool.not_false, ite_true, List.contains_cons, Std.HashMap.getElem?_insert]
      by_cases hx : x = n
      · subst hx
        have : s[x]? = none := by
          rw [Std.HashMap.contains_eq_isSome_getElem?] at hc
          cases h : s[x]? with
          | none => rfl
          | some j => rw [h] at hc; exact absurd rfl hc
        simp [this]
      · have : (n == x) = false := by simpa [beq_iff_eq] using Ne.symm hx
        simp [this, beq_iff_eq, hx]

private theorem outer_fold_get {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (namesF : Nat → List κ) (x : κ) :
    ∀ (L : List Nat) (s : Std.HashMap κ Nat),
    (L.foldl (fun s i => (namesF i).foldl
      (fun s n => if (!s.contains n) = true then s.insert n i else s) s) s)[x]? =
      s[x]?.or (L.find? (fun i => (namesF i).contains x))
  | [], s => by simp
  | i :: L, s => by
    rw [List.foldl_cons, outer_fold_get namesF x L, inner_fold_get, List.find?_cons]
    cases s[x]? <;> by_cases hc : x ∈ namesF i <;> simp [hc]

private theorem idxLoop_get {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (N : Nat) (namesF : Nat → List κ) (x : κ) :
    (idxLoop N namesF)[x]? = (List.range N).find? (fun i => (namesF i).contains x) := by
  rw [idxLoop_eq, outer_fold_get]; simp

/-! ## The store's name lookup -/

private theorem findN?_sound {st : Store} (hwf : st.WF) :
    ∀ {n : Name} {h : Handle}, findN? st n = some h → st.decodeN h = some n
  | .anonymous, h, hf => by
    simp only [findN?] at hf
    have hn := (hwf.index _ _).1 hf
    have hv : st.viewN? h = some .anonymous := by simp [Store.viewN?, hn]
    exact decodeN_intro hv
  | .str p s, h, hf => by
    simp only [findN?] at hf
    cases hp : findN? st p with
    | none => rw [hp] at hf; cases hf
    | some hp' =>
      rw [hp] at hf
      cases hs : st.index[Node.s s]? with
      | none => rw [hs] at hf; cases hf
      | some hs' =>
        rw [hs] at hf
        have hn := (hwf.index _ _).1 hf
        have hv : st.viewN? h = some (.str hp' hs') := by simp [Store.viewN?, hn]
        have hsn := (hwf.index _ _).1 hs
        have hds : st.decodeS hs' = some s := by simp [Store.decodeS, Store.viewS?, hsn]
        have hdp := findN?_sound hwf hp
        obtain ⟨n', hn'⟩ : ∃ n', st.decodeN h = some n' :=
          Option.isSome_iff_exists.1 (decodeN_isSome_of_view hwf hv)
        have hi := decodeN_inv hn'
        cases n' with
        | anonymous => rw [hv] at hi; cases hi
        | str p' s' =>
          obtain ⟨ph, xh, hv', hlt1, hlt2, -, -⟩ := hi
          rw [hv] at hv'; cases hv'
          exact (decodeN_intro hv) hlt1 hlt2 hdp hds
        | num p' k' => obtain ⟨ph, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | .num p k, h, hf => by
    simp only [findN?] at hf
    cases hp : findN? st p with
    | none => rw [hp] at hf; cases hf
    | some hp' =>
      rw [hp] at hf
      have hn := (hwf.index _ _).1 hf
      have hv : st.viewN? h = some (.num hp' k) := by simp [Store.viewN?, hn]
      have hdp := findN?_sound hwf hp
      obtain ⟨n', hn'⟩ : ∃ n', st.decodeN h = some n' :=
        Option.isSome_iff_exists.1 (decodeN_isSome_of_view hwf hv)
      have hi := decodeN_inv hn'
      cases n' with
      | anonymous => rw [hv] at hi; cases hi
      | str p' s' => obtain ⟨ph, xh, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
      | num p' k' =>
        obtain ⟨ph, hv', hlt, -⟩ := hi
        rw [hv] at hv'; cases hv'
        exact (decodeN_intro hv) hlt hdp

private theorem findN?_complete {st : Store} (hwf : st.WF) :
    ∀ {n : Name} {h : Handle}, st.decodeN h = some n → findN? st n = some h
  | .anonymous, h, hd => by
    have hv := decodeN_inv hd
    simp only [findN?]
    exact (hwf.index _ _).2 (node?_of_viewN hv)
  | .str p s, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hdp, hdx⟩ := decodeN_inv hd
    have hxs : st.index[Node.s s]? = some xh := (hwf.index _ _).2 (node?_of_viewS hdx)
    simp only [findN?, findN?_complete hwf hdp, hxs]
    exact (hwf.index _ _).2 (node?_of_viewN hv)
  | .num p k, h, hd => by
    obtain ⟨ph, hv, -, hdp⟩ := decodeN_inv hd
    simp only [findN?, findN?_complete hwf hdp]
    exact (hwf.index _ _).2 (node?_of_viewN hv)

end Copied

/-! ## The fifteen operations and the table -/

private theorem opNames_rows_all :
    ∀ g, g < 15 → natOpDeps (opName g) = (depsRows.getD g []).map opName := by
  decide

private theorem depsRows_lt_all : ∀ g, g < 15 → ∀ x ∈ depsRows.getD g [], x < 15 := by
  decide

private theorem depsRows_len_all : ∀ g, g < 15 → (depsRows.getD g []).length ≤ 7 := by
  decide

private theorem depsBytes_count_all :
    ∀ g, g < 15 → (depsBytes.getD (8 * g) 0).toNat = (depsRows.getD g []).length := by
  decide

private theorem depsBytes_entry_all : ∀ g, g < 15 → ∀ j, j < (depsRows.getD g []).length →
    (depsBytes.getD (8 * g + 1 + j) 0).toNat = (depsRows.getD g []).getD j 0 := by
  decide

private theorem opNames_idxOf_all : ∀ g, g < 15 → opNames.idxOf (opName g) = g := by
  decide

private theorem opName_contains_all :
    ∀ g, g < 15 → (natDivModNames.contains (opName g) || natOpNames.contains (opName g)) = true := by
  decide

theorem opNames_length : opNames.length = 15 := by
  decide

theorem natOpDeps_rows (g : Nat) (hg : g < 15) : natOpDeps (opName g) = (depsRows.getD g []).map opName :=
  opNames_rows_all g hg

theorem depsRows_lt (g : Nat) (hg : g < 15) : ∀ x ∈ depsRows.getD g [], x < 15 :=
  depsRows_lt_all g hg

theorem depsRows_len (g : Nat) (hg : g < 15) : (depsRows.getD g []).length ≤ 7 :=
  depsRows_len_all g hg

/-- The table's bytes. -/
theorem depsBytes_length : depsBytes.length = 120 := by
  decide

theorem depsBytes_count (g : Nat) (hg : g < 15) :
    (depsBytes.getD (8 * g) 0).toNat = (depsRows.getD g []).length :=
  depsBytes_count_all g hg

theorem depsBytes_entry (g : Nat) (hg : g < 15) (j : Nat) (hj : j < (depsRows.getD g []).length) :
    (depsBytes.getD (8 * g + 1 + j) 0).toNat = (depsRows.getD g []).getD j 0 :=
  depsBytes_entry_all g hg j hj

/-! ## The op flags -/

theorem isNatOpH_def_flag {st : Store} (hwf : st.WF) {ws : List (BitVec 64)} {cv : CValH} {v : Handle}
    {hh : ReducibilityHint} (hf : OpFlag ws st cv.name) (hdec : (st.decodeN cv.name).isSome) {g : Nat}
    (hg : g < 15) (hfl : nflag ws cv.name = 8 + g) :
    isNatOpH st (.defnDecl cv v hh) = some (opName g) := by
  have _ := hdec
  have hfind : findN? st (opName g) = some cv.name := (hf.2 g hg).1 hfl
  have hd := findN?_sound hwf hfind
  simp only [isNatOpH, hd, opName_contains_all g hg, ite_true]

theorem isNatOpH_def_noflag {st : Store} (hwf : st.WF) {ws : List (BitVec 64)} {cv : CValH} {v : Handle}
    {hh : ReducibilityHint} (hf : OpFlag ws st cv.name) (hdec : (st.decodeN cv.name).isSome)
    (hfl : ∀ g, g < 15 → nflag ws cv.name ≠ 8 + g) : isNatOpH st (.defnDecl cv v hh) = none := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hdec
  simp only [isNatOpH, hc]
  split
  · rename_i hcon
    exfalso
    have hmem : c ∈ opNames := by
      simp only [opNames, List.mem_append]
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hcon
      rcases hcon with h | h
      · exact Or.inr h
      · exact Or.inl h
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hmem
    have hi15 : i < 15 := opNames_length ▸ hi
    have hon : opName i = c := by
      simp only [opName, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hci, Option.getD_some]
    have hfind := findN?_complete hwf hc
    rw [← hon] at hfind
    exact hfl i hi15 ((hf.2 i hi15).2 hfind)
  · rfl

theorem opkF_of {st : Store} {xs : Array DeclH} {i g : Nat} (h : isNatOpH st xs[i]! = some (opName g))
    (hg : g < 15) : opkF st xs i = g := by
  unfold opkF
  rw [h, Option.getD_some]
  exact opNames_idxOf_all g hg

/-! ## The index -/

theorem idx_get (xs : Array DeclH) (n : Handle) : (idxH xs)[n]? = ixF xs xs.size [] n := by
  rw [idxH, idxLoop_get]
  unfold ixF
  cases (List.range xs.size).find? (fun i => (namesH xs[i]!).contains n) <;> simp

theorem ixF_zero (xs : Array DeclH) (n : Handle) : ixF xs 0 [] n = none := by
  simp [ixF]

theorem ixF_succ (xs : Array DeclH) (p : Nat) (n : Handle) : ixF xs (p + 1) [] n = ixF xs p (namesH xs[p]!) n := by
  unfold ixF
  rw [List.range_succ, List.find?_append]
  cases (List.range p).find? (fun i => (namesH xs[i]!).contains n) with
  | some i => simp
  | none =>
    by_cases hc : n ∈ namesH xs[p]! <;> simp [hc]

theorem ixF_snoc (xs : Array DeclH) (p : Nat) (nm : List Handle) (a n : Handle) :
    ixF xs p (nm ++ [a]) n = match ixF xs p nm n with
      | some q => some q
      | none => if n = a then some p else none := by
  unfold ixF
  cases (List.range p).find? (fun i => (namesH xs[i]!).contains n) with
  | some i => simp
  | none =>
    by_cases h2 : n = a
    · subst h2
      by_cases h1 : n ∈ nm <;> simp [h1]
    · by_cases h1 : n ∈ nm <;> simp [h1, h2]

theorem ixF_le {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle} {q : Nat}
    (h : ixF xs p nm n = some q) : q ≤ p ∧ (nm = [] → q < p) := by
  unfold ixF at h
  split at h
  · rename_i i hi
    cases h
    have := List.mem_range.1 (List.mem_of_find?_eq_some hi)
    exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · split at h
    · rename_i hc
      cases h
      refine ⟨Nat.le_refl _, fun hnm => ?_⟩
      subst hnm
      simp at hc
    · cases h

theorem gnd_opName (st : Store) (xs : Array DeclH) (g : Nat) :
    gndFH st xs (opName g) = fpF st xs xs.size [] g := by
  show (findN? st (opName g)).bind ((idxH xs)[·]?) = (findN? st (opName g)).bind (ixF xs xs.size [])
  congr 1
  funext k
  exact idx_get xs k

/-! ## The op positions -/

theorem opsF_zero (st : Store) (xs : Array DeclH) : opsF st xs 0 = [] := by
  simp [opsF]

theorem opsF_succ (st : Store) (xs : Array DeclH) (p : Nat) :
    opsF st xs (p + 1) = opsF st xs p ++ (if (isNatOpH st xs[p]!).isSome then [p] else []) := by
  unfold opsF
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases hp : (isNatOpH st xs[p]!).isSome <;> simp [hp]

theorem opsF_lt {st : Store} {xs : Array DeclH} {p i : Nat} (h : i ∈ opsF st xs p) : i < p :=
  List.mem_range.1 (List.mem_filter.1 h).1

theorem opsF_sorted (st : Store) (xs : Array DeclH) (p : Nat) : (opsF st xs p).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

end ConLecheX86.Prove.F10.HoistC16
