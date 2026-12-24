-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M5.Prep
public import ConLecheX86.M1.LinkHC
public import ConLeche.Verify.Frontend.Prepare

@[expose] public section

namespace ConLecheX86.Link.Prep

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Link

/-! ## con-leche's hoist, its two loops apart (definitional) -/

/-- con-leche's `hoistTargets` is the model's two loops at name keys. -/
theorem hoistTargets_eq (used : Declaration → Array Name) (ds : Array Declaration) :
    hoistTargets used ds =
      let idx := idxLoop ds.size (fun i => ds[i]!.names)
      targetLoop ds.size (fun i => isNatOpRecord ds[i]!) (fun g => idx[g]?)
        (fun k => (used ds[k]!).map (idx[·]?)) := by
  simp only [hoistTargets, idxLoop, targetLoop, Array.forIn_map]
  rfl

/-- con-leche's `applyHoist`, its records: the model's order read through the array. -/
theorem applyHoist_fst (ds : Array Declaration) (target : Std.HashMap Nat Nat) :
    (applyHoist ds target).1 = ((orderOf ds.size target).map (ds[·]!)).toArray := rfl

/-! ## Option `mapM` helpers -/

theorem mapM_nil_some {α β : Type} {f : α → Option β} {L : List β} :
    ([] : List α).mapM f = some L ↔ L = [] := by
  simp [eq_comm]

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {L : List β} :
    (a :: l).mapM f = some L ↔ ∃ b L', f a = some b ∧ l.mapM f = some L' ∧ L = b :: L' := by
  rw [List.mapM_cons]
  cases ha : f a <;> cases hl : l.mapM f <;> simp [eq_comm]

theorem mapM_append_some {α β : Type} {f : α → Option β} {l₁ l₂ : List α} {L₁ L₂ : List β}
    (h₁ : l₁.mapM f = some L₁) (h₂ : l₂.mapM f = some L₂) : (l₁ ++ l₂).mapM f = some (L₁ ++ L₂) := by
  induction l₁ generalizing L₁ with
  | nil => rw [mapM_nil_some] at h₁; subst h₁; simpa using h₂
  | cons a l ih =>
    obtain ⟨b, L', hb, hl', rfl⟩ := mapM_cons_some.1 h₁
    rw [List.cons_append, mapM_cons_some]
    exact ⟨b, _, hb, ih hl', rfl⟩

theorem mapM_map_some {α β γ δ : Type} {f : α → Option β} {g : γ → Option δ} {h : α → γ} {k : β → δ}
    (H : ∀ a b, f a = some b → g (h a) = some (k b)) :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → (l.map h).mapM g = some (L.map k)
  | [], L, hl => by rw [mapM_nil_some] at hl; subst hl; rfl
  | a :: l, L, hl => by
    obtain ⟨b, L', hb, hl', rfl⟩ := mapM_cons_some.1 hl
    rw [List.map_cons, List.map_cons, mapM_cons_some]
    exact ⟨_, _, H a b hb, mapM_map_some H hl', rfl⟩

theorem mapM_map_eq {α β γ : Type} {f : α → Option β} {F : α → γ} {G : β → γ}
    (H : ∀ a b, f a = some b → F a = G b) :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.map F = L.map G
  | [], L, hl => by rw [mapM_nil_some] at hl; subst hl; rfl
  | a :: l, L, hl => by
    obtain ⟨b, L', hb, hl', rfl⟩ := mapM_cons_some.1 hl
    rw [List.map_cons, List.map_cons, H a b hb, mapM_map_eq H hl']

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.length = L.length
  | [], L, hl => by rw [mapM_nil_some] at hl; subst hl; rfl
  | a :: l, L, hl => by
    obtain ⟨b, L', hb, hl', rfl⟩ := mapM_cons_some.1 hl
    simp [mapM_length hl']

theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → ∀ (i : Nat), l[i]?.bind f = L[i]?
  | [], L, hl, i => by rw [mapM_nil_some] at hl; subst hl; rfl
  | a :: l, L, hl, i => by
    obtain ⟨b, L', hb, hl', rfl⟩ := mapM_cons_some.1 hl
    cases i with
    | zero => simp [hb]
    | succ i => simpa using mapM_getElem? hl' i

theorem mapM_getElem {α β : Type} {f : α → Option β} {l : List α} {L : List β}
    (hl : l.mapM f = some L) {i : Nat} (hi : i < l.length) :
    f l[i] = some (L[i]'(mapM_length hl ▸ hi)) := by
  have := mapM_getElem? hl i
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (mapM_length hl ▸ hi)] at this
  simpa using this

theorem mapM_map_mem {α β γ : Type} {f : α → Option β} {F : γ → α} {G : γ → β} :
    ∀ {idx : List γ}, (∀ i ∈ idx, f (F i) = some (G i)) → (idx.map F).mapM f = some (idx.map G)
  | [], _ => rfl
  | i :: idx, h => by
    rw [List.map_cons, List.map_cons, mapM_cons_some]
    exact ⟨_, _, h i List.mem_cons_self, mapM_map_mem (fun j hj => h j (List.mem_cons_of_mem _ hj)), rfl⟩

/-! ## Names on handles are names on the decoded records -/

theorem decCV_some {st : Store} {v : CValH} {c : ConstantVal} (h : st.decCV v = some c) :
    st.decodeN v.name = some c.name ∧ st.decodeE v.type = some c.type := by
  simp only [Store.decCV] at h
  cases h1 : st.decodeN v.name <;> cases h2 : st.decNs v.lps <;> cases h3 : st.decodeE v.type <;> simp_all
  all_goals (subst h; simp)

theorem decCI_some {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C) :
    st.decCV c.cv = some C.toConstantVal := by
  cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  all_goals (obtain ⟨v, hv, h⟩ := h)
  all_goals (try obtain ⟨w, hw, h⟩ := h)
  all_goals (subst_vars; exact hv)

/-- The shape of a decoded record (by kind). -/
theorem decD_some {st : Store} {d : DeclH} {D : Declaration} (hd : st.decD d = some D) :
    match d with
    | .axiomDecl v => ∃ c, st.decCV v = some c ∧ D = .axiomDecl c
    | .defnDecl v x hh => ∃ c e, st.decCV v = some c ∧ st.decodeE x = some e ∧ D = .defnDecl c e hh
    | .thmDecl v x => ∃ c e, st.decCV v = some c ∧ st.decodeE x = some e ∧ D = .thmDecl c e
    | .opaqueDecl v x => ∃ c e, st.decCV v = some c ∧ st.decodeE x = some e ∧ D = .opaqueDecl c e
    | .quotDecl k v => ∃ c, st.decCV v = some c ∧ D = .quotDecl k c
    | .indDecl b nP => ∃ B, b.mapM st.decCI = some B ∧ D = .indDecl B nP := by
  cases d <;> simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hd
  all_goals (obtain ⟨v, hv, hd⟩ := hd)
  all_goals (try obtain ⟨w, hw, hd⟩ := hd)
  all_goals (subst_vars; first | exact ⟨_, hv, rfl⟩ | exact ⟨_, _, hv, hw, rfl⟩)

theorem namesH_dec {st : Store} {d : DeclH} {D : Declaration} (hd : st.decD d = some D) :
    (namesH d).mapM st.decodeN = some D.names := by
  have h := decD_some hd
  cases d with
  | indDecl b nP =>
    obtain ⟨B, hB, rfl⟩ := h
    exact mapM_map_some (fun c C hc => (decCV_some (decCI_some hc)).1) hB
  | _ =>
    first
    | (obtain ⟨c, hc, rfl⟩ := h; simp [namesH, Declaration.names, (decCV_some hc).1])
    | (obtain ⟨c, e, hc, -, rfl⟩ := h; simp [namesH, Declaration.names, (decCV_some hc).1])

theorem contains_dec {st : Store} (hwf : st.WF) {k : Handle} {n : Name} (hk : st.decodeN k = some n) :
    ∀ {hs : List Handle} {ns : List Name}, hs.mapM st.decodeN = some ns → hs.contains k = ns.contains n
  | [], ns, h => by rw [mapM_nil_some] at h; subst h; rfl
  | a :: hs, ns, h => by
    obtain ⟨b, ns', hb, h', rfl⟩ := mapM_cons_some.1 h
    simp only [List.contains_cons, contains_dec hwf hk h', beq_decodeN hwf hk hb]

theorem declaresH_dec {st : Store} (hwf : st.WF) {k : Handle} {n : Name} (hk : st.decodeN k = some n)
    {d : DeclH} {D : Declaration} (hd : st.decD d = some D) : declaresH k d = declares n D :=
  contains_dec hwf hk (namesH_dec hd)

theorem keyH_dec {st : Store} {p : DeclH} {P : Declaration} (hp : st.decD p = some P) {k : Handle}
    (hk : keyH p = some k) : st.decodeN k = some (preludeKey P) := by
  have h := namesH_dec hp
  unfold keyH at hk
  unfold preludeKey
  cases hn : namesH p with
  | nil => rw [hn] at hk; cases hk
  | cons a l =>
    rw [hn] at hk h
    cases hk
    obtain ⟨b, L', hb, -, hL⟩ := mapM_cons_some.1 h
    rw [hL]; exact hb

theorem keysH_dec {st : Store} :
    ∀ {pre : List DeclH} {P : List Declaration} {keys : List Handle},
    pre.mapM st.decD = some P → keysH pre = .ok keys → keys.mapM st.decodeN = some (P.map preludeKey)
  | [], P, keys, hp, hk => by
    rw [mapM_nil_some] at hp; subst hp
    simp only [keysH, List.mapM_nil] at hk
    cases hk; rfl
  | p :: pre, P, keys, hp, hk => by
    obtain ⟨Pp, P', hPp, hP', rfl⟩ := mapM_cons_some.1 hp
    simp only [keysH, List.mapM_cons] at hk
    cases hkp : keyH p with
    | none => simp [hkp] at hk; cases hk
    | some k =>
      cases hks : keysH pre with
      | error e => simp [hkp, keysH] at hk hks; rw [hks] at hk; cases hk
      | ok ks =>
        simp only [keysH] at hks
        simp [hkp, hks] at hk
        cases hk
        rw [List.map_cons, mapM_cons_some]
        exact ⟨_, _, keyH_dec hPp hkp, keysH_dec hP' (by simp only [keysH]; exact hks), rfl⟩

theorem findIdx?_dec {st : Store} {p : DeclH → Bool} {q : Declaration → Bool}
    (H : ∀ d D, st.decD d = some D → p d = q D) :
    ∀ {ds : List DeclH} {D : List Declaration}, ds.mapM st.decD = some D → ds.findIdx? p = D.findIdx? q
  | [], D, h => by rw [mapM_nil_some] at h; subst h; rfl
  | d :: ds, D, h => by
    obtain ⟨b, D', hb, h', rfl⟩ := mapM_cons_some.1 h
    simp only [List.findIdx?_cons, H d b hb, findIdx?_dec H h']

theorem picksH_dec {st : Store} (hwf : st.WF) {keys : List Handle} {P : List Declaration}
    (hk : keys.mapM st.decodeN = some (P.map preludeKey)) {ds : List DeclH} {D : List Declaration}
    (hd : ds.mapM st.decD = some D) :
    picksH keys ds = P.map (fun p => D.findIdx? (declares (preludeKey p))) := by
  unfold picksH
  have := mapM_map_eq (F := fun k => ds.findIdx? (declaresH k)) (G := fun n => D.findIdx? (declares n))
    (fun k n hkn => findIdx?_dec (fun d Dd hdd => declaresH_dec hwf hkn hdd) hd) hk
  rw [this, List.map_map]; rfl

theorem frontList_dec {st : Store} {ds : List DeclH} {D : List Declaration}
    (hd : ds.mapM st.decD = some D) :
    ∀ {pre : List DeclH} {P : List Declaration} (ps : List (Option Nat)), pre.mapM st.decD = some P →
    (frontList ds pre ps).mapM st.decD = some (frontList D P ps)
  | [], P, ps, hp => by rw [mapM_nil_some] at hp; subst hp; cases ps <;> rfl
  | p :: pre, P, [], hp => by
    obtain ⟨Pp, P', hPp, hP', rfl⟩ := mapM_cons_some.1 hp; rfl
  | p :: pre, P, o :: ps, hp => by
    obtain ⟨Pp, P', hPp, hP', rfl⟩ := mapM_cons_some.1 hp
    simp only [frontList]
    rw [mapM_cons_some]
    refine ⟨_, _, ?_, frontList_dec hd ps hP', rfl⟩
    cases o with
    | none => simpa using hPp
    | some i =>
      simp only [Option.bind_some]
      by_cases hi : i < ds.length
      · have hi' : i < D.length := mapM_length hd ▸ hi
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
        exact mapM_getElem hd hi
      · have hi' : ¬ i < D.length := mapM_length hd ▸ hi
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        simpa using hPp

theorem dropIdx_dec {st : Store} (S : List Nat) :
    ∀ {ds : List DeclH} {D : List Declaration} (n : Nat), ds.mapM st.decD = some D →
    (dropIdx S ds n).mapM st.decD = some (dropIdx S D n)
  | [], D, n, h => by rw [mapM_nil_some] at h; subst h; rfl
  | d :: ds, D, n, h => by
    obtain ⟨b, D', hb, h', rfl⟩ := mapM_cons_some.1 h
    simp only [dropIdx]
    split
    · exact dropIdx_dec S n.succ h'
    · rw [mapM_cons_some]; exact ⟨_, _, hb, dropIdx_dec S n.succ h', rfl⟩

/-! ## The parallel front is con-leche's sequential `frontSpec` when no record is picked twice -/

theorem pickSpec_none {n : Name} :
    ∀ {l : List Declaration}, (∀ d ∈ l, declares n d = false) → pickSpec n l = (none, l)
  | [], _ => rfl
  | d :: l, h => by
    simp only [pickSpec, h d List.mem_cons_self, Bool.false_eq_true, ite_false,
      pickSpec_none (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mem_dropIdx {α : Type} {S : List Nat} :
    ∀ {l : List α} {n : Nat} {x : α}, x ∈ dropIdx S l n → x ∈ l
  | [], n, x, h => by simp [dropIdx] at h
  | d :: l, n, x, h => by
    simp only [dropIdx] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dropIdx h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dropIdx h)

theorem dropIdx_congr {α : Type} {S S' : List Nat} :
    ∀ {l : List α} {n : Nat}, (∀ m, n ≤ m → S.contains m = S'.contains m) →
    dropIdx S l n = dropIdx S' l n
  | [], n, _ => rfl
  | d :: l, n, h => by
    simp only [dropIdx, h n (Nat.le_refl n),
      dropIdx_congr (l := l) (n := n + 1) (fun m hm => h m (by omega))]

theorem dropIdx_nil {α : Type} : ∀ (l : List α) (n : Nat), dropIdx [] l n = l
  | [], _ => rfl
  | d :: l, n => by simp [dropIdx, dropIdx_nil l (n + 1)]

theorem pickSpec_dropIdx {k : Name} {S : List Nat} :
    ∀ {D : List Declaration} {n i : Nat} (hi : i < D.length), declares k D[i] = true →
    (∀ j (hj : j < i), declares k (D[j]'(by omega)) = false) → S.contains (n + i) = false →
    pickSpec k (dropIdx S D n) = (some D[i], dropIdx (S ++ [n + i]) D n)
  | [], n, i, hi, _, _, _ => by simp at hi
  | d :: D, n, 0, hi, hk, _, hS => by
    simp only [Nat.add_zero] at hS
    simp only [List.getElem_cons_zero] at hk ⊢
    simp only [dropIdx, hS, Bool.false_eq_true, ite_false, pickSpec, hk, ite_true, Nat.add_zero,
      List.contains_append, List.contains_cons, BEq.rfl, Bool.or_true, List.contains_nil, Bool.or_false]
    congr 1
    apply dropIdx_congr
    intro m hm
    have hmn : m ≠ n := by omega
    simp [hmn]
  | d :: D, n, i + 1, hi, hk, hj, hS => by
    have hd : declares k d = false := hj 0 (by omega)
    have ih := pickSpec_dropIdx (S := S) (D := D) (n := n + 1) (i := i) (by simpa using hi)
      (by simpa using hk) (fun j hj' => by simpa using hj (j + 1) (by omega))
      (by rw [show n + 1 + i = n + (i + 1) by omega]; exact hS)
    rw [show n + 1 + i = n + (i + 1) by omega] at ih
    simp only [List.getElem_cons_succ]
    by_cases hn : S.contains n = true
    · have hn' : (S ++ [n + (i + 1)]).contains n = true := by rw [List.contains_append, hn, Bool.true_or]
      simp only [dropIdx, hn, hn', ite_true]
      exact ih
    · have hn0 : S.contains n = false := by simpa using hn
      have hn' : (S ++ [n + (i + 1)]).contains n = false := by
        rw [List.contains_append, hn0, Bool.false_or]
        simp
      simp only [dropIdx, hn, hn', Bool.false_eq_true, ite_false, pickSpec, hd]
      rw [ih]

theorem frontSpec_par (D : List Declaration) :
    ∀ (P : List Declaration) (S : List Nat),
    (S ++ (P.map (fun p => D.findIdx? (declares (preludeKey p)))).filterMap id).Nodup →
    frontSpec P (dropIdx S D 0) =
      (frontList D P (P.map (fun p => D.findIdx? (declares (preludeKey p)))),
       dropIdx (S ++ (P.map (fun p => D.findIdx? (declares (preludeKey p)))).filterMap id) D 0)
  | [], S, _ => by simp [frontSpec, frontList]
  | p :: P, S, hnd => by
    cases hf : D.findIdx? (declares (preludeKey p)) with
    | none =>
      have hnone : ∀ x ∈ D, declares (preludeKey p) x = false := by
        intro x hx
        have := List.findIdx?_eq_none_iff.1 hf x hx
        simpa using this
      have hpk := pickSpec_none (l := dropIdx S D 0) (fun x hx => hnone x (mem_dropIdx hx))
      have hnd' : (S ++ (P.map (fun p => D.findIdx? (declares (preludeKey p)))).filterMap id).Nodup := by
        simpa [List.map_cons, hf] using hnd
      have ih := frontSpec_par D P S hnd'
      simp only [frontSpec, hpk, ih, List.map_cons, hf, frontList, Option.bind_none, Option.getD_none,
        List.filterMap_cons, id]
    | some i =>
      obtain ⟨hi, hk, hj⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      have hS : S.contains (0 + i) = false := by
        have := (List.nodup_append.1 (by simpa [List.map_cons, hf] using hnd)).2.2
        simp only [Nat.zero_add]
        cases hc : S.contains i with
        | false => rfl
        | true => exact absurd rfl (this i (by simpa using hc) i (by simp))
      have hpk := pickSpec_dropIdx (k := preludeKey p) (S := S) (n := 0) hi hk
        (fun j hj' => by simpa using hj j hj') hS
      simp only [Nat.zero_add] at hpk
      have hnd' : ((S ++ [i]) ++ (P.map (fun p => D.findIdx? (declares (preludeKey p)))).filterMap id).Nodup := by
        simpa [List.map_cons, hf] using hnd
      have ih := frontSpec_par D P (S ++ [i]) hnd'
      simp only [frontSpec, hpk, ih, List.map_cons, hf, frontList, Option.bind_some, List.filterMap_cons, id,
        List.getElem?_eq_getElem hi, Option.getD_some, List.append_assoc, List.singleton_append]

/-! ## The used-constant walk on handles is con-leche's on the decoded terms -/

/-- The seen sets agree on every decoding handle. -/
def SeenRel (st : Store) (sH : Std.HashSet Handle) (sE : Std.HashSet Expr) : Prop :=
  ∀ h e, st.decodeE h = some e → sH.contains h = sE.contains e

/-- The accumulated name handles decode to the accumulated names. -/
def AccRel (st : Store) (aH : Array Handle) (aE : Array Name) : Prop :=
  aH.toList.mapM st.decodeN = some aE.toList

theorem SeenRel.empty (st : Store) : SeenRel st ∅ ∅ := by
  intro h e _; simp

theorem SeenRel.insert {st : Store} (hwf : st.WF) {sH sE} (hr : SeenRel st sH sE) {h0 : Handle} {e0 : Expr}
    (h0d : st.decodeE h0 = some e0) : SeenRel st (sH.insert h0) (sE.insert e0) := by
  intro h e hd
  rw [Std.HashSet.contains_insert, Std.HashSet.contains_insert, hr h e hd, beq_decodeE hwf h0d hd]

theorem AccRel.push {st : Store} {aH : Array Handle} {aE : Array Name} (ha : AccRel st aH aE)
    {n : Handle} {N : Name} (hn : st.decodeN n = some N) : AccRel st (aH.push n) (aE.push N) := by
  unfold AccRel at *
  simp only [Array.toList_push]
  exact mapM_append_some ha (by rw [mapM_cons_some]; exact ⟨N, [], hn, rfl, rfl⟩)

theorem AccRel.empty (st : Store) : AccRel st #[] #[] := rfl

/-- What a walk step leaves: both relations. -/
def WalkRel (st : Store) (p : Std.HashSet Handle × Array Handle) (q : Std.HashSet Expr × Array Name) :
    Prop :=
  SeenRel st p.1 q.1 ∧ AccRel st p.2 q.2

theorem usedGo_dec {st : Store} (hwf : st.WF) (e : Expr) :
    ∀ {h : Handle} {sH : Std.HashSet Handle} {sE : Std.HashSet Expr} {aH : Array Handle}
      {aE : Array Name},
    st.decodeE h = some e → SeenRel st sH sE → AccRel st aH aE →
    WalkRel st (usedGoH st sH aH h) (usedConstsGo sE aE e) := by
  induction e with
  | bvar i =>
    intro h sH sE aH aE hd hr ha
    have hv := decodeE_bvar_inv hd
    rw [usedGoH, usedConstsGo] <;> try (intros; contradiction)
    by_cases hc : sE.contains (.bvar i) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv]
      exact ⟨hr.insert hwf hd, ha⟩
  | fvar idx ty ih =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨_, t, -, hv, ht, hdt⟩ := decodeE_fvar_inv hd
    rw [usedGoH, usedConstsGo]
    by_cases hc : sE.contains (.fvar idx ty) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv, ht, dite_true]
      exact ih hdt (hr.insert hwf hd) ha
  | sort u =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    rw [usedGoH, usedConstsGo] <;> try (intros; contradiction)
    by_cases hc : sE.contains (.sort u) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv]
      exact ⟨hr.insert hwf hd, ha⟩
  | const n us =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨nh, ush, hv, -, -, hdn, -⟩ := decodeE_const_inv hd
    rw [usedGoH, usedConstsGo]
    by_cases hc : sE.contains (.const n us) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv]
      exact ⟨hr.insert hwf hd, ha.push hdn⟩
  | app ef ea ihf iha =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨f, a, hv, hf, hfa, hdf, hda⟩ := decodeE_app_inv hd
    rw [usedGoH, usedConstsGo]
    by_cases hc : sE.contains (.app ef ea) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv, hf, hfa, dite_true]
      obtain ⟨r1, a1⟩ := ihf hdf (hr.insert hwf hd) ha
      generalize usedGoH st (sH.insert h) aH f = x at r1 a1 ⊢
      generalize usedConstsGo (sE.insert (.app ef ea)) aE ef = y at r1 a1 ⊢
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      exact iha hda r1 a1
  | lam et eb iht ihb =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨t, b, hv, ht, hb, hdt, hdb⟩ := decodeE_lam_inv hd
    rw [usedGoH, usedConstsGo]
    by_cases hc : sE.contains (.lam et eb) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv, ht, hb, dite_true]
      obtain ⟨r1, a1⟩ := iht hdt (hr.insert hwf hd) ha
      generalize usedGoH st (sH.insert h) aH t = x at r1 a1 ⊢
      generalize usedConstsGo (sE.insert (.lam et eb)) aE et = y at r1 a1 ⊢
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      exact ihb hdb r1 a1
  | forallE et eb iht ihb =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨t, b, hv, ht, hb, hdt, hdb⟩ := decodeE_forallE_inv hd
    rw [usedGoH, usedConstsGo]
    by_cases hc : sE.contains (.forallE et eb) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv, ht, hb, dite_true]
      obtain ⟨r1, a1⟩ := iht hdt (hr.insert hwf hd) ha
      generalize usedGoH st (sH.insert h) aH t = x at r1 a1 ⊢
      generalize usedConstsGo (sE.insert (.forallE et eb)) aE et = y at r1 a1 ⊢
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      exact ihb hdb r1 a1
  | letE et ev eb iht ihv ihb =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨t, v, b, hv, ht, hvl, hb, hdt, hdv, hdb⟩ := decodeE_letE_inv hd
    rw [usedGoH, usedConstsGo]
    by_cases hc : sE.contains (.letE et ev eb) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv, ht, hvl, hb, dite_true]
      obtain ⟨r1, a1⟩ := iht hdt (hr.insert hwf hd) ha
      generalize usedGoH st (sH.insert h) aH t = x at r1 a1 ⊢
      generalize usedConstsGo (sE.insert (.letE et ev eb)) aE et = y at r1 a1 ⊢
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      obtain ⟨r2, a2⟩ := ihv hdv r1 a1
      generalize usedGoH st x1 x2 v = x at r2 a2 ⊢
      generalize usedConstsGo y1 y2 ev = y at r2 a2 ⊢
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      exact ihb hdb r2 a2
  | lit l =>
    intro h sH sE aH aE hd hr ha
    have hv : ∃ v, st.viewE? h = some v ∧ (v matches .natLit _ ∨ v matches .strLit _) := by
      cases l with
      | natVal n => exact ⟨_, decodeE_natLit_inv hd, Or.inl rfl⟩
      | strVal s => obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd; exact ⟨_, hv, Or.inr rfl⟩
      | byteArrayVal b => obtain ⟨w, hv, -⟩ := decodeE_byteLit_inv hd; exact ⟨_, hv, Or.inr rfl⟩
    obtain ⟨v, hv, hk⟩ := hv
    rw [usedGoH, usedConstsGo] <;> try (intros; contradiction)
    by_cases hc : sE.contains (.lit l) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv]
      rcases v <;> simp at hk <;> exact ⟨hr.insert hwf hd, ha⟩
  | proj sn i x ih =>
    intro h sH sE aH aE hd hr ha
    obtain ⟨nh, xh, hv, -, hx, hdn, hdx⟩ := decodeE_proj_inv hd
    rw [usedGoH, usedConstsGo]
    by_cases hc : sE.contains (.proj sn i x) = true
    · simp only [(hr h _ hd).trans hc, hc, ite_true]; exact ⟨hr, ha⟩
    · have hc' : sH.contains h = false := by rw [hr h _ hd]; simpa using hc
      simp only [hc', hc, Bool.false_eq_true, ite_false, hv, hx, dite_true]
      exact ih hdx (hr.insert hwf hd) (ha.push hdn)

theorem decRule_rhs {st : Store} {r : RecRuleH} {R : RecRule} (h : st.decRule r = some R) :
    st.decodeE r.rhs = some R.rhs := by
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, -, b, -, c, hc, rfl⟩ := h
  exact hc

theorem rules_dec {st : Store} (hwf : st.WF) :
    ∀ {rs : List RecRuleH} {Rs : List RecRule} {p q}, rs.mapM st.decRule = some Rs → WalkRel st p q →
    WalkRel st (rs.foldl (fun (x : Std.HashSet Handle × Array Handle) r => usedGoH st x.1 x.2 r.rhs) p)
      (Rs.foldl (fun (x : Std.HashSet Expr × Array Name) r => usedConstsGo x.1 x.2 r.rhs) q)
  | [], Rs, p, q, h, hw => by rw [mapM_nil_some] at h; subst h; exact hw
  | r :: rs, Rs, p, q, h, hw => by
    obtain ⟨R, Rs', hR, h', rfl⟩ := mapM_cons_some.1 h
    simp only [List.foldl_cons]
    exact rules_dec hwf h' (usedGo_dec hwf _ (decRule_rhs hR) hw.1 hw.2)

theorem decCI_shape {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C) :
    match c with
    | .recInfo _ mI rP isK rs => ∃ cv Rs, C = .recInfo cv mI rP isK Rs ∧ rs.mapM st.decRule = some Rs
    | _ => ∀ cv mI rP isK Rs, C ≠ .recInfo cv mI rP isK Rs := by
  cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  all_goals (obtain ⟨v, hv, h⟩ := h)
  all_goals (try obtain ⟨w, hw, h⟩ := h)
  all_goals (subst_vars; first | exact ⟨_, _, rfl, hw⟩ | (intro _ _ _ _ _ hh; cases hh))

theorem block_dec {st : Store} (hwf : st.WF) :
    ∀ {b : List CInfoH} {B : List ConstantInfo} {p q}, b.mapM st.decCI = some B → WalkRel st p q →
    WalkRel st
      (b.foldl (fun (x : Std.HashSet Handle × Array Handle) ci =>
        match usedGoH st x.1 x.2 ci.cv.type with
        | (seen, acc) =>
          match ci with
          | .recInfo _ _ _ _ rules => rules.foldl (fun x r => usedGoH st x.1 x.2 r.rhs) (seen, acc)
          | _ => (seen, acc)) p)
      (B.foldl (fun (x : Std.HashSet Expr × Array Name) ci =>
        match usedConstsGo x.1 x.2 ci.toConstantVal.type with
        | (seen, acc) =>
          match ci with
          | .recInfo _ _ _ _ rules => rules.foldl (fun x r => usedConstsGo x.1 x.2 r.rhs) (seen, acc)
          | _ => (seen, acc)) q)
  | [], B, p, q, h, hw => by rw [mapM_nil_some] at h; subst h; exact hw
  | c :: b, B, p, q, h, hw => by
    obtain ⟨C, B', hC, h', rfl⟩ := mapM_cons_some.1 h
    simp only [List.foldl_cons]
    apply block_dec hwf h'
    have ht := (decCV_some (decCI_some hC)).2
    have hw1 := usedGo_dec hwf _ ht hw.1 hw.2
    have hs := decCI_shape hC
    generalize usedGoH st p.1 p.2 c.cv.type = x at hw1 ⊢
    generalize usedConstsGo q.1 q.2 C.toConstantVal.type = y at hw1 ⊢
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    cases c with
    | recInfo v mI rP isK rs =>
      obtain ⟨cv, Rs, rfl, hRs⟩ := hs
      exact rules_dec hwf hRs hw1
    | _ =>
      cases C with
      | recInfo cv mI rP isK Rs => exact absurd rfl (hs cv mI rP isK Rs)
      | _ => exact hw1

theorem usedH_dec {st : Store} (hwf : st.WF) {d : DeclH} {D : Declaration} (hd : st.decD d = some D) :
    (usedH st d).toList.mapM st.decodeN = some D.usedConsts.toList := by
  have h := decD_some hd
  cases d with
  | axiomDecl v =>
    obtain ⟨c, hc, rfl⟩ := h
    exact (usedGo_dec hwf _ (decCV_some hc).2 (SeenRel.empty st) (AccRel.empty st)).2
  | defnDecl v x hh =>
    obtain ⟨c, e, hc, he, rfl⟩ := h
    have hw1 := usedGo_dec hwf _ (decCV_some hc).2 (SeenRel.empty st) (AccRel.empty st)
    simp only [usedH, Declaration.usedConsts]
    exact (usedGo_dec hwf _ he hw1.1 hw1.2).2
  | thmDecl v x =>
    obtain ⟨c, e, hc, he, rfl⟩ := h
    have hw1 := usedGo_dec hwf _ (decCV_some hc).2 (SeenRel.empty st) (AccRel.empty st)
    simp only [usedH, Declaration.usedConsts]
    exact (usedGo_dec hwf _ he hw1.1 hw1.2).2
  | opaqueDecl v x =>
    obtain ⟨c, e, hc, he, rfl⟩ := h
    have hw1 := usedGo_dec hwf _ (decCV_some hc).2 (SeenRel.empty st) (AccRel.empty st)
    simp only [usedH, Declaration.usedConsts]
    exact (usedGo_dec hwf _ he hw1.1 hw1.2).2
  | quotDecl k v =>
    obtain ⟨c, hc, rfl⟩ := h
    rfl
  | indDecl b nP =>
    obtain ⟨B, hB, rfl⟩ := h
    simp only [usedH, Declaration.usedConsts]
    exact (block_dec hwf hB ⟨SeenRel.empty st, AccRel.empty st⟩).2

/-! ## The name index: con-leche's first loop computes the first position declaring a name -/

theorem idxLoop_eq {κ : Type} [BEq κ] [Hashable κ] (N : Nat) (namesF : Nat → List κ) :
    idxLoop N namesF = (List.range N).foldl (fun s i => (namesF i).foldl
      (fun s n => if (!s.contains n) = true then s.insert n i else s) s) ∅ := by
  simp only [idxLoop, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have h1 : ∀ i, (fun (n : κ) (s : Std.HashMap κ Nat) => if (!s.contains n) = true then (pure (ForInStep.yield (s.insert n i)) : Id _)
      else pure (ForInStep.yield s)) = fun n s => pure (ForInStep.yield (if (!s.contains n) = true then s.insert n i else s)) := by
    intro i; funext n s; split <;> rfl
  simp only [h1, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, ← List.range_eq_range']
  rfl

theorem inner_fold_get {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (i : Nat) (x : κ) :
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

theorem outer_fold_get {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (namesF : Nat → List κ) (x : κ) :
    ∀ (L : List Nat) (s : Std.HashMap κ Nat),
    (L.foldl (fun s i => (namesF i).foldl
      (fun s n => if (!s.contains n) = true then s.insert n i else s) s) s)[x]? =
      s[x]?.or (L.find? (fun i => (namesF i).contains x))
  | [], s => by simp
  | i :: L, s => by
    rw [List.foldl_cons, outer_fold_get namesF x L, inner_fold_get, List.find?_cons]
    cases s[x]? <;> by_cases hc : x ∈ namesF i <;> simp [hc]

theorem idxLoop_get {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (N : Nat) (namesF : Nat → List κ) (x : κ) :
    (idxLoop N namesF)[x]? = (List.range N).find? (fun i => (namesF i).contains x) := by
  rw [idxLoop_eq, outer_fold_get]; simp

/-! ## The store's name lookup -/

theorem findN?_sound {st : Store} (hwf : st.WF) :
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

theorem findN?_complete {st : Store} (hwf : st.WF) :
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

/-! ## The hoist on handles is con-leche's hoist -/

theorem size_dec {st : Store} {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) : xs.size = X.size := by
  simpa using mapM_length h

theorem getElem!_dec {st : Store} {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) {i : Nat} (hi : i < xs.size) :
    st.decD xs[i]! = some X[i]! := by
  rw [getElem!_pos xs i hi, getElem!_pos X i (size_dec h ▸ hi)]
  have := mapM_getElem h (i := i) (by simpa using hi)
  simpa using this

theorem isNatOp_dec {st : Store} {d : DeclH} {D : Declaration} (hd : st.decD d = some D) :
    isNatOpH st d = isNatOpRecord D := by
  have h := decD_some hd
  cases d with
  | defnDecl v x hh =>
    obtain ⟨c, e, hc, -, rfl⟩ := h
    simp [isNatOpH, isNatOpRecord, (decCV_some hc).1]
  | axiomDecl v => obtain ⟨c, -, rfl⟩ := h; rfl
  | thmDecl v x => obtain ⟨c, e, -, -, rfl⟩ := h; rfl
  | opaqueDecl v x => obtain ⟨c, e, -, -, rfl⟩ := h; rfl
  | quotDecl k v => obtain ⟨c, -, rfl⟩ := h; rfl
  | indDecl b nP => obtain ⟨B, -, rfl⟩ := h; rfl

theorem find?_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self,
      find?_congr_mem (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mapM_mem {st : Store} :
    ∀ {hs : List Handle} {ns : List Name} {n : Name}, hs.mapM st.decodeN = some ns → n ∈ ns →
    ∃ k ∈ hs, st.decodeN k = some n
  | [], ns, n, h, hn => by rw [mapM_nil_some] at h; subst h; cases hn
  | a :: hs, ns, n, h, hn => by
    obtain ⟨b, ns', hb, h', rfl⟩ := mapM_cons_some.1 h
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨k, hk, hkd⟩ := mapM_mem h' hn
      exact ⟨k, List.mem_cons_of_mem _ hk, hkd⟩

theorem idx_dec {st : Store} (hwf : st.WF) {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) {k : Handle} {n : Name} (hk : st.decodeN k = some n) :
    (idxLoop xs.size (fun i => namesH xs[i]!))[k]? = (idxLoop X.size (fun i => X[i]!.names))[n]? := by
  rw [idxLoop_get, idxLoop_get, size_dec h]
  apply find?_congr_mem
  intro i hi
  have hi' : i < xs.size := size_dec h ▸ List.mem_range.1 hi
  exact contains_dec hwf hk (namesH_dec (getElem!_dec h hi'))

theorem gnd_dec {st : Store} (hwf : st.WF) {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) (g : Name) :
    (findN? st g).bind ((idxLoop xs.size (fun i => namesH xs[i]!))[·]?) =
      (idxLoop X.size (fun i => X[i]!.names))[g]? := by
  cases hf : findN? st g with
  | some k => exact idx_dec hwf h (findN?_sound hwf hf)
  | none =>
    simp only [Option.bind_none]
    rw [idxLoop_get]
    symm
    rw [List.find?_eq_none]
    intro i hi hc
    have hi' : i < xs.size := size_dec h ▸ List.mem_range.1 hi
    have hm : g ∈ X[i]!.names := by simpa using hc
    obtain ⟨k, -, hkd⟩ := mapM_mem (namesH_dec (getElem!_dec h hi')) hm
    rw [findN?_complete hwf hkd] at hf
    cases hf

theorem viewE_zero {st : Store} (hwf : st.WF) : st.viewE? 0 = none := by
  unfold Store.viewE? Store.node?
  cases h0 : st.nodes[0]? with
  | none => rfl
  | some ent => exact absurd (hwf.span 0 ent h0).1 (by decide)

theorem usedH_default {st : Store} (hwf : st.WF) : usedH st default = #[] := by
  show (usedGoH st ∅ #[] 0).2 = #[]
  rw [usedGoH]
  simp [viewE_zero hwf]

/-- Proved by the equation lemmas, not by `rfl`: a `rfl` here makes the kernel unfold the
recursive `usedConstsGo` and the replay refuses with deep recursion. -/
theorem usedConsts_default : Declaration.usedConsts default = #[] := by
  rw [show (default : Declaration) = .axiomDecl default from rfl,
    Declaration.usedConsts.eq_1, usedConstsGo.eq_def]
  split <;> rfl

theorem edge_dec {st : Store} (hwf : st.WF) {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) (k : Nat) :
    (usedH st xs[k]!).map ((idxLoop xs.size (fun i => namesH xs[i]!))[·]?) =
      (Declaration.usedConsts X[k]!).map ((idxLoop X.size (fun i => X[i]!.names))[·]?) := by
  by_cases hk : k < xs.size
  · apply Array.toList_inj.1
    simp only [Array.toList_map]
    exact mapM_map_eq (fun a b hab => idx_dec hwf h hab) (usedH_dec hwf (getElem!_dec h hk))
  · have hk' : ¬ k < X.size := size_dec h ▸ hk
    rw [getElem!_neg xs k hk, getElem!_neg X k hk', usedH_default hwf, usedConsts_default]
    simp

theorem opF_dec {st : Store} {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) (i : Nat) :
    isNatOpH st xs[i]! = isNatOpRecord X[i]! := by
  by_cases hi : i < xs.size
  · exact isNatOp_dec (getElem!_dec h hi)
  · have hi' : ¬ i < X.size := size_dec h ▸ hi
    rw [getElem!_neg xs i hi, getElem!_neg X i hi']
    rfl

theorem hoistTargetsH_eq {st : Store} (hwf : st.WF) {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) :
    hoistTargetsH st xs = hoistTargets Declaration.usedConsts X := by
  rw [hoistTargets_eq]
  simp only [hoistTargetsH]
  have e1 : (fun i => isNatOpH st xs[i]!) = (fun i => isNatOpRecord X[i]!) := funext (opF_dec h)
  have e2 : (fun g => (findN? st g).bind ((idxLoop xs.size (fun i => namesH xs[i]!))[·]?)) =
      (fun g => (idxLoop X.size (fun i => X[i]!.names))[g]?) := funext (gnd_dec hwf h)
  have e3 : (fun k => (usedH st xs[k]!).map ((idxLoop xs.size (fun i => namesH xs[i]!))[·]?)) =
      (fun k => (Declaration.usedConsts X[k]!).map ((idxLoop X.size (fun i => X[i]!.names))[·]?)) :=
    funext (edge_dec hwf h)
  rw [e1, e2, e3, size_dec h]

theorem hoistH_dec {st : Store} (hwf : st.WF) {xs : Array DeclH} {X : Array Declaration}
    (h : xs.toList.mapM st.decD = some X.toList) :
    (hoistH st xs).toList.mapM st.decD = some (hoistNatOpGround Declaration.usedConsts X).1.toList := by
  unfold hoistH hoistNatOpGround
  rw [hoistTargetsH_eq hwf h]
  dsimp only
  split
  · exact h
  · rw [applyHoist_fst]
    simp only [applyHoistH, List.toList_toArray]
    rw [size_dec h]
    apply mapM_map_mem
    intro i hi
    have hi' : i < X.size := by
      unfold orderOf at hi
      exact List.mem_range.1 ((List.mergeSort_perm _ _).mem_iff.1 hi)
    exact getElem!_dec h (size_dec h ▸ hi')

/-! ## The theorem -/

theorem prepH_link {st : Store} (hwf : st.WF) {pre ds ds' : Array DeclH} {P D : List Declaration}
    (hp : pre.toList.mapM st.decD = some P) (hd : ds.toList.mapM st.decD = some D)
    (h : prepH st pre ds = .ok ds') :
    ds'.toList.mapM st.decD = some (Frontend.preparePrelude ⟨P.toArray⟩ D.toArray).toList := by
  simp only [prepH] at h
  cases hk : keysH pre.toList with
  | error e => rw [hk] at h; cases h
  | ok keys =>
    rw [hk] at h
    simp only [bind, Except.bind] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hcol
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hkeys := keysH_dec hp hk
      have hps := picksH_dec hwf hkeys hd
      have hnd : ((P.map (fun p => D.findIdx? (declares (preludeKey p)))).filterMap id).Nodup := by
        rw [← hps]; simpa [collides] using hcol
      have hpar := frontSpec_par D P [] (by simpa using hnd)
      rw [dropIdx_nil] at hpar
      have hfo := frontOf_toList P #[] D.toArray
      simp only [List.nil_append] at hfo
      have hpp : Frontend.preparePrelude ⟨P.toArray⟩ D.toArray =
          (hoistNatOpGround Declaration.usedConsts
            ((frontOf #[] P D.toArray).1 ++ (frontOf #[] P D.toArray).2)).1 := by
        simp only [preparePrelude, prepareD]
      rw [hpp]
      have hX : (frontOf #[] P D.toArray).1 ++ (frontOf #[] P D.toArray).2 =
          (frontList D P (P.map (fun p => D.findIdx? (declares (preludeKey p)))) ++
            dropIdx ((P.map (fun p => D.findIdx? (declares (preludeKey p)))).filterMap id) D 0).toArray := by
        apply Array.toList_inj.1
        rw [Array.toList_append, hfo.1, hfo.2, hpar, List.toList_toArray]
        simp
      rw [hX]
      apply hoistH_dec hwf
      rw [List.toList_toArray, List.toList_toArray, hps]
      exact mapM_append_some (frontList_dec hd _ hp) (dropIdx_dec _ 0 hd)

end ConLecheX86.Link.Prep
