import ConLecheX86.Prove.Env.BlockView
import ConLecheX86.Prove.Env.Base
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl isLit litByte natB strB dcl)

namespace ConLecheX86.Prove.Env.Block

/-! ## Lists and arrays -/

theorem br_arr_get_right {α : Type} (a : Array α) (L : List α) (i : Nat) :
    (a ++ L.toArray)[a.size + i]? = L[i]? := by
  rw [Array.getElem?_append_right (by omega)]; simp

theorem br_list_get_right {α : Type} (a L : List α) (i : Nat) : (a ++ L)[a.length + i]? = L[i]? := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem br_get_some_of_len {α β : Type} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length) {i : Nat}
    {a : α} (h : l₁[i]? = some a) : ∃ b, l₂[i]? = some b := by
  have hi : i < l₁.length := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨l₂[i]'(by rw [← hl]; exact hi), by simp⟩

theorem br_arr_some {α : Type} {A : Array α} {k : Nat} (h : k < A.size) : ∃ c, A[k]? = some c :=
  ⟨A[k], by simp [h]⟩

theorem br_filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      br_filterMap_congr (fun x hx => h x (by simp [hx]))]

theorem br_push_append {α : Type} (a : Array α) (c : α) (L : List α) :
    a.push c ++ L.toArray = a ++ (c :: L).toArray := by
  apply Array.ext'; simp

/-! ## The model fold: the table, the store's unchanged fields, the declaration words -/

theorem instStep_snd (wk : Wk) (p : Store × EnvT) (c : CInfoH) :
    (instStep wk p c).2 = { p.2 with consts := p.2.consts.push c } := rfl

theorem instStep_fst (wk : Wk) (p : Store × EnvT) (c : CInfoH) :
    ∃ (nr : Bool) (sr : Bool × Bool), (instStep wk p c).1 =
      { p.1 with decl := p.1.decl.insert c.cv.name (p.2.consts.size + 1), natRes := nr, strRes := sr } := by
  unfold instStep
  dsimp only
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨p.1.natRes, p.1.strRes, rfl⟩

theorem instAll_snd (wk : Wk) (L : List CInfoH) (p : Store × EnvT) :
    (instAll wk L p).2 = { p.2 with consts := p.2.consts ++ L.toArray } := by
  induction L generalizing p with
  | nil => simp [instAll]
  | cons c L ih =>
    show (instAll wk L (instStep wk p c)).2 = _
    rw [ih, instStep_snd, br_push_append]

theorem instAll_same (wk : Wk) (L : List CInfoH) (p : Store × EnvT) :
    ((instAll wk L p).1.nodes = p.1.nodes ∧ (instAll wk L p).1.index = p.1.index ∧
      (instAll wk L p).1.top = p.1.top ∧ (instAll wk L p).1.cap = p.1.cap ∧ (instAll wk L p).1.res = p.1.res) ∧
      (p.1.WF → (instAll wk L p).1.WF) := by
  induction L generalizing p with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, id⟩
  | cons c L ih =>
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hw⟩ := ih (instStep wk p c)
    obtain ⟨nr, sr, hs⟩ := instStep_fst wk p c
    show ((instAll wk L (instStep wk p c)).1.nodes = p.1.nodes ∧ (instAll wk L (instStep wk p c)).1.index = p.1.index ∧
      (instAll wk L (instStep wk p c)).1.top = p.1.top ∧ (instAll wk L (instStep wk p c)).1.cap = p.1.cap ∧
      (instAll wk L (instStep wk p c)).1.res = p.1.res) ∧ (p.1.WF → (instAll wk L (instStep wk p c)).1.WF)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun hwf => hw ?_⟩
    · rw [h1, hs]
    · rw [h2, hs]
    · rw [h3, hs]
    · rw [h4, hs]
    · rw [h5, hs]
    · rw [hs]
      exact ConLecheX86.Link.setLitRes_WF (ConLecheX86.Link.setDecl_WF hwf c.cv.name (p.2.consts.size + 1)) nr sr

/-- The installs leave what is open. -/
theorem instAll_ctx (wk : Wk) (L : List CInfoH) (p : Store × EnvT) : (instAll wk L p).1.ctx = p.1.ctx := by
  induction L generalizing p with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨nr, sr, hs⟩ := instStep_fst wk p c
    show (instAll wk L (instStep wk p c)).1.ctx = p.1.ctx
    rw [ih, hs]

theorem br_declOf_ins (st : Store) (n : Handle) (d : Nat) (nr : Bool) (sr : Bool × Bool) (h : Handle) :
    Store.declOf { st with decl := st.decl.insert n d, natRes := nr, strRes := sr } h =
      if h = n then d else st.declOf h := by
  by_cases hh : h = n
  · subst hh; simp [Store.declOf]
  · simp [Store.declOf, Std.HashMap.getD_insert, hh, Ne.symm hh]

theorem instAll_declOf_other (wk : Wk) (L : List CInfoH) (p : Store × EnvT) (h : Handle)
    (hn : ∀ c ∈ L, c.cv.name ≠ h) : (instAll wk L p).1.declOf h = p.1.declOf h := by
  induction L generalizing p with
  | nil => rfl
  | cons c L ih =>
    show (instAll wk L (instStep wk p c)).1.declOf h = _
    rw [ih _ (fun c' hc' => hn c' (by simp [hc']))]
    obtain ⟨nr, sr, hs⟩ := instStep_fst wk p c
    have hne : ¬ h = c.cv.name := fun e => hn c (by simp) e.symm
    rw [hs, br_declOf_ins]; simp [hne]

theorem instAll_declOf_mem (wk : Wk) (L : List CInfoH) (p : Store × EnvT) (hnd : (L.map (·.cv.name)).Nodup) :
    ∀ (i : Nat) (c : CInfoH), L[i]? = some c → (instAll wk L p).1.declOf c.cv.name = p.2.consts.size + i + 1 := by
  induction L generalizing p with
  | nil => intro i c h; simp at h
  | cons c0 L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    intro i c hc
    show (instAll wk L (instStep wk p c0)).1.declOf c.cv.name = _
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      rw [instAll_declOf_other wk L _ c0.cv.name (fun c' hc' e => hnd.1 (List.mem_map.mpr ⟨c', hc', e⟩))]
      obtain ⟨nr, sr, hs⟩ := instStep_fst wk p c0
      rw [hs, br_declOf_ins]; simp
    | succ i =>
      rw [List.getElem?_cons_succ] at hc
      rw [ih (instStep wk p c0) hnd.2 i c hc, instStep_snd]
      simp only [Array.size_push]
      omega

/-! ## The chain -/

theorem chainOffs_mem_ge (ews : List (BitVec 64)) : ∀ (m o p : Nat), p ∈ chainOffs ews o m → o ≤ p
  | 0, o, p, h => by simp [chainOffs] at h
  | m + 1, o, p, h => by
    rw [chainOffs_succ, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · have := chainOffs_mem_ge ews m _ p h; omega

theorem chainEnd_ge (ews : List (BitVec 64)) : ∀ (m o : Nat), o ≤ chainEnd ews o m
  | 0, o => Nat.le_refl o
  | m + 1, o => by
    have := chainEnd_ge ews m (o + crecSize ews o)
    show o ≤ chainEnd ews (o + crecSize ews o) m
    omega

theorem chainEnd_zero_size (ews : List (BitVec 64)) (o : Nat) (hz : crecSize ews o = 0) :
    ∀ m, chainEnd ews o m = o
  | 0 => rfl
  | m + 1 => by
    show chainEnd ews (o + crecSize ews o) m = o
    rw [hz, Nat.add_zero]; exact chainEnd_zero_size ews o hz m

theorem chain_tile (ews : List (BitVec 64)) : ∀ (m o i p : Nat), (chainOffs ews o m)[i]? = some p →
    p + crecSize ews p = ((chainOffs ews o m)[i + 1]?).getD (chainEnd ews o m)
  | 0, o, i, p, h => by simp [chainOffs] at h
  | m + 1, o, 0, p, h => by
    rw [chainOffs_succ] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases m with
    | zero => simp [chainOffs, chainEnd]
    | succ m => simp [chainOffs, chainEnd]
  | m + 1, o, i + 1, p, h => by
    rw [chainOffs_succ, List.getElem?_cons_succ] at h
    rw [chainOffs_succ, List.getElem?_cons_succ]
    exact chain_tile ews m _ i p h

theorem chain_head (ews : List (BitVec 64)) (o m : Nat) :
    ((chainOffs ews o m)[0]?).getD (chainEnd ews o m) = o := by
  cases m <;> rfl

theorem chain_pairwise (ews : List (BitVec 64)) : ∀ (m o : Nat),
    (∀ p ∈ chainOffs ews o m, p < chainEnd ews o m) → (chainOffs ews o m).Pairwise (· < ·)
  | 0, _, _ => List.Pairwise.nil
  | m + 1, o, h => by
    rw [chainOffs_succ] at h ⊢
    have hlt : o < chainEnd ews o (m + 1) := h o (by simp)
    have hsz : 0 < crecSize ews o := by
      rcases Nat.eq_zero_or_pos (crecSize ews o) with hz | hz
      · exfalso; have := chainEnd_zero_size ews o hz (m + 1); omega
      · exact hz
    refine List.pairwise_cons.mpr ⟨fun a ha => ?_, chain_pairwise ews m _ (fun p hp => ?_)⟩
    · have := chainOffs_mem_ge ews m _ a ha; omega
    · have := h p (by simp [hp])
      exact this

/-! ## The machine's name words -/

/-! ## The store's views under unchanged nodes -/

theorem br_listAt_mono {ws : List (BitVec 64)} {lim lim' p : Nat} {hs : List Nat} (hl : ListAt ws lim p hs)
    (hle : lim ≤ lim') : ListAt ws lim' p hs := ⟨by have := hl.1; omega, hl.2.1, hl.2.2⟩

theorem br_fireAt_mono {ws : List (BitVec 64)} {lim lim' f : Nat} {fi : RecRuleFireH} (hf : FireAt ws lim f fi)
    (hle : lim ≤ lim') : FireAt ws lim' f fi := by
  cases fi with
  | plain => exact hf
  | levels lvls => exact ⟨hf.1, by have := hf.2.1; omega, hf.2.2⟩
  | nested lvls pins =>
    obtain ⟨h0, hb, hk, hn, hl, hp⟩ := hf
    exact ⟨h0, by omega, hk, hn, hl, br_listAt_mono hp hle⟩

theorem br_ruleAt_mono {ws : List (BitVec 64)} {lim lim' r : Nat} {rl : RecRuleH} (hr : RuleAt ws lim r rl)
    (hle : lim ≤ lim') : RuleAt ws lim' r rl :=
  ⟨by have := hr.1; omega, hr.2.1, hr.2.2.1, hr.2.2.2.1, br_fireAt_mono hr.2.2.2.2 hle⟩

theorem br_kindAt_mono {ws : List (BitVec 64)} {lim lim' o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (hle : lim ≤ lim') : KindAt ws lim' o c := by
  cases c with
  | axiomInfo v => exact hk
  | thmInfo v => exact hk
  | defnInfo v x hint => exact hk
  | indInfo v caps =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hk
    exact ⟨a1, a2, a3, a4, a5, a6, br_listAt_mono a7 hle, br_listAt_mono a8 hle⟩
  | ctorInfo v np nf ind => exact hk
  | recInfo v mI rP isK rules =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hk
    exact ⟨a1, a2, a3, a4, a5, fun i hi => br_ruleAt_mono (a6 i hi) hle⟩

theorem br_crec_mono {ws : List (BitVec 64)} {lim lim' o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hle : lim ≤ lim') : CRecOK ws lim' o c :=
  ⟨by have := hc.1; omega, hc.2.1, br_listAt_mono hc.2.2.1 hle, hc.2.2.2.1, br_kindAt_mono hc.2.2.2.2 hle⟩

/-! ## The arena after the name words -/

/-! ## The theorem -/

end ConLecheX86.Prove.Env.Block
