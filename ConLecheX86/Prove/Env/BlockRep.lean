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

theorem br_getD_set_ne (ws : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) (h : i ≠ j) :
    (ws.set i v).getD j d = ws.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem br_getD_set_eq (ws : List (BitVec 64)) (i : Nat) (v : BitVec 64) (h : i < ws.length) :
    (ws.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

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

theorem nwFold_length (ews : List (BitVec 64)) : ∀ (offs : List Nat) (ws : List (BitVec 64)),
    (nwFold ews ws offs).length = ws.length
  | [], _ => rfl
  | o :: offs, ws => by
    show (nwFold ews (setNW ws (nameAt ews o) o) offs).length = _
    rw [nwFold_length ews offs, setNW_length]

theorem nwFold_other (ews : List (BitVec 64)) (j : Nat) : ∀ (offs : List Nat) (ws : List (BitVec 64)),
    (∀ o ∈ offs, nameAt ews o + 2 ≠ j) → (nwFold ews ws offs).getD j 0 = ws.getD j 0
  | [], _, _ => rfl
  | o :: offs, ws, h => by
    show (nwFold ews (setNW ws (nameAt ews o) o) offs).getD j 0 = _
    rw [nwFold_other ews j offs _ (fun o' ho' => h o' (by simp [ho']))]
    exact br_getD_set_ne _ _ _ _ _ (h o (by simp))

theorem nwFold_hit (ews : List (BitVec 64)) : ∀ (offs : List Nat) (ws : List (BitVec 64)) (o : Nat),
    (offs.map (nameAt ews)).Nodup → o ∈ offs → nameAt ews o + 2 < ws.length →
    (nwFold ews ws offs).getD (nameAt ews o + 2) 0 =
      putW (ws.getD (nameAt ews o + 2) 0#64) 0 .W32 (BitVec.ofNat 32 o)
  | [], _, _, _, h, _ => by simp at h
  | o0 :: offs, ws, o, hnd, ho, hlt => by
    show (nwFold ews (setNW ws (nameAt ews o0) o0) offs).getD _ 0 = _
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases e : o = o0
    · subst e
      rw [nwFold_other ews _ offs _ (fun o' ho' hh => hnd.1 (List.mem_map.mpr ⟨o', ho', by omega⟩))]
      unfold setNW
      exact br_getD_set_eq _ _ _ hlt
    · have ho' : o ∈ offs := by
        rcases List.mem_cons.mp ho with h | h
        · exact absurd h e
        · exact h
      have hne : nameAt ews o ≠ nameAt ews o0 := fun hh => hnd.1 (List.mem_map.mpr ⟨o, ho', hh⟩)
      rw [nwFold_hit ews offs _ o hnd.2 ho' (by rw [setNW_length]; exact hlt)]
      unfold setNW
      rw [br_getD_set_ne _ _ _ _ _ (by omega)]

theorem fld_putW32 (x : BitVec 64) (v : Nat) :
    ConLecheX86.Prove.Store.fld (putW x 0 .W32 (BitVec.ofNat 32 v)) 0 32 = v % 2 ^ 32 := by
  unfold ConLecheX86.Prove.Store.fld
  rw [toNat_putW x 0 .W32 _ (by decide)]
  simp [Width.bytes, Nat.add_mul_mod_self_right, Nat.mod_one]

/-! ## The store's views under unchanged nodes -/

theorem hotOK_congr {k : Node → Option (BitVec 64)} {st st' : Store} {t : HotImg}
    (hn : ∀ h, st'.node? h = st.node? h) (H : HotOK k st t) : HotOK k st' t where
  lg_pos := H.lg_pos
  lg_le := H.lg_le
  len := H.len
  count := H.count
  limit := H.limit
  limit_lt := H.limit_lt
  sound := fun i hi hs => by rw [hn]; exact H.sound i hi hs
  complete := fun h v kk hv hk => H.complete h v kk (by rw [← hn]; exact hv) hk

theorem br_words_ge2 (v : Node) : 2 ≤ v.words := by
  unfold Node.words; split <;> (try split) <;> omega

theorem fieldsOK_frame {ws ws' : List (BitVec 64)} {h : Nat} {v : Node} (hf : FieldsOK ws h v)
    (hag : ∀ j, h < j → j < h + v.words → (j ≠ h + 2 ∨ ∀ nv, v ≠ .n nv) → ws'.getD j 0 = ws.getD j 0) :
    FieldsOK ws' h v := by
  have r1 : ws'.getD (h + 1) 0 = ws.getD (h + 1) 0 :=
    hag (h + 1) (by omega) (by have := br_words_ge2 v; omega) (Or.inl (by omega))
  have r3 : h + 3 < h + v.words → ws'.getD (h + 3) 0 = ws.getD (h + 3) 0 := fun hl =>
    hag (h + 3) (by omega) hl (Or.inl (by omega))
  cases v with
  | e x =>
    cases x <;> simp only [FieldsOK] at hf ⊢
    case letE => exact ⟨by rw [r1]; exact hf.1, by rw [r3 (by simp [Node.words])]; exact hf.2⟩
    case proj => exact ⟨by rw [r1]; exact hf.1, by rw [r3 (by simp [Node.words])]; exact hf.2⟩
    case natLit => exact fun hv => by rw [r1]; exact hf hv
    all_goals (rw [r1]; exact hf)
  | l x =>
    cases x <;> simp only [FieldsOK] at hf ⊢
    all_goals (rw [r1]; exact hf)
  | ls us =>
    simp only [FieldsOK] at hf ⊢
    refine ⟨by rw [r1]; exact hf.1, fun i hi => ?_⟩
    rw [hag (h + 2 + i / 2) (by omega) (by simp only [Node.words]; omega) (Or.inr (by intro _ hh; cases hh))]
    exact hf.2 i hi
  | n x =>
    cases x <;> simp only [FieldsOK] at hf ⊢
    case str => rw [r1]; exact hf
    case num => exact ⟨by rw [r1]; exact hf.1, by rw [r3 (by simp [Node.words])]; exact hf.2⟩
  | s x =>
    simp only [FieldsOK] at hf ⊢
    refine ⟨by rw [r1]; exact hf.1, fun j hj => ?_⟩
    rw [hag (h + 2 + j) (by omega) (by simp only [Node.words]; omega) (Or.inr (by intro _ hh; cases hh))]
    exact hf.2 j hj
  | bs x =>
    simp only [FieldsOK] at hf ⊢
    refine ⟨by rw [r1]; exact hf.1, fun j hj => ?_⟩
    rw [hag (h + 2 + j) (by omega) (by simp only [Node.words]; omega) (Or.inr (by intro _ hh; cases hh))]
    exact hf.2 j hj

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

/-- The name word `b + 2` of a name node `b` is no word of another node, and of its own node only word 2. -/
theorem br_word_apart {st : Store} (hwf : st.WF) {h b : Nat} {ent : Entry} {vb : NodeN}
    (hent : st.nodes[h]? = some ent) (hb : st.node? b = some (.n vb)) {j : Nat}
    (hj1 : h ≤ j) (hj2 : j < h + ent.node.words) (hj3 : j ≠ h + 2 ∨ ∀ nv, ent.node ≠ .n nv) : b + 2 ≠ j := by
  unfold Store.node? at hb
  cases heb : st.nodes[b]? with
  | none => rw [heb] at hb; simp at hb
  | some eb =>
    rw [heb] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    have hw : 3 ≤ eb.node.words := by rw [hb]; cases vb <;> simp [Node.words]
    rcases Nat.lt_trichotomy b h with hlt | heq | hgt
    · have ha : b + eb.node.words ≤ h := hwf.apart b eb h ent heb hent hlt
      omega
    · subst heq
      rw [hent] at heb
      simp only [Option.some.injEq] at heb
      subst heb
      rcases hj3 with h3 | h3
      · omega
      · exact absurd hb (h3 vb)
    · have ha : h + ent.node.words ≤ b := hwf.apart h ent b eb hent heb hgt
      omega

/-- **The arena view after words that are no node's field**: only name words changed. -/
theorem br_arenaOK {st st' : Store} {ws ws' : List (BitVec 64)} (hA : ArenaOK st ws) (hwf : st.WF)
    (hnodes : st'.nodes = st.nodes) (hres : st'.res = st.res) (hcap : st'.cap = st.cap)
    (hlen : ws'.length = ws.length)
    (hag : ∀ j, (∀ b vb, st.node? b = some (.n vb) → b + 2 ≠ j) → ws'.getD j 0 = ws.getD j 0) :
    ArenaOK st' ws' where
  len := by rw [hlen, hcap]; exact hA.len
  node := fun (h : Nat) ent hent => by
    rw [hnodes] at hent
    obtain ⟨hh, hfo⟩ := hA.node h ent hent
    have key : ∀ j : Nat, h ≤ j → j < h + ent.node.words → (j ≠ h + 2 ∨ ∀ nv, ent.node ≠ .n nv) →
        ws'.getD j 0 = ws.getD j 0 := fun j h1 h2 h3 =>
      hag j (fun b vb hb => br_word_apart hwf hent hb h1 h2 h3)
    have hrb : st'.resBit h = st.resBit h := by simp only [Store.resBit, hres]
    refine ⟨?_, fieldsOK_frame hfo (fun j h1 h2 h3 => key j (by omega) h2 h3)⟩
    rw [key h (Nat.le_refl _) (by have := Node.words_pos ent.node; omega) (Or.inl (by omega)), hrb]
    exact hh

/-! ## The theorem -/

theorem blockRep {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg} {e : EnvImg} {L : List CInfoH} {j0 : Nat}
    (hok : StoreImgOK st img) (hR : EnvRep st (EnvV.ofT E wk) img { e with et := j0 })
    (het : e.et ≤ e.ews.length) (hB : BlockAt e.ews e.et j0 L) (hF : Fresh st L) :
    StoreImgOK (instAll wk L (st, E)).1 { img with ws := nwFold e.ews img.ws (chainOffs e.ews j0 L.length) } ∧
    EnvRep (instAll wk L (st, E)).1
      (EnvV.ofT (envAfter wk st E L (blockTabs e.ews (chainOffs e.ews j0 L.length) L)) wk)
      { img with ws := nwFold e.ews img.ws (chainOffs e.ews j0 L.length) }
      { e with off := e.off ++ chainOffs e.ews j0 L.length } := by
  have hV : EnvV.ofT (envAfter wk st E L (blockTabs e.ews (chainOffs e.ews j0 L.length) L)) wk =
      ⟨⟨E.consts ++ L.toArray, E.tables ++ (blockTabs e.ews (chainOffs e.ews j0 L.length) L).toArray⟩, [], wk⟩ := by
    simp only [EnvV.ofT, envAfter, instAll_snd]
  rw [hV]
  have hsame := instAll_same wk L (st, E)
  have hnodes : (instAll wk L (st, E)).1.nodes = st.nodes := hsame.1.1
  have htop : (instAll wk L (st, E)).1.top = st.top := hsame.1.2.2.1
  have hcap : (instAll wk L (st, E)).1.cap = st.cap := hsame.1.2.2.2.1
  have hres : (instAll wk L (st, E)).1.res = st.res := hsame.1.2.2.2.2
  have hwf' : (instAll wk L (st, E)).1.WF := hsame.2 hok.wf
  have hdA : ∀ (i : Nat) (c : CInfoH), L[i]? = some c → (instAll wk L (st, E)).1.declOf c.cv.name = E.consts.size + i + 1 :=
    instAll_declOf_mem wk L (st, E) hF.nodup
  have hdB : ∀ h, (∀ c ∈ L, c.cv.name ≠ h) → (instAll wk L (st, E)).1.declOf h = st.declOf h :=
    fun h hn => instAll_declOf_other wk L (st, E) h hn
  clear hsame
  generalize (instAll wk L (st, E)).1 = st' at hnodes htop hcap hres hwf' hdA hdB ⊢
  have hnode : ∀ h, st'.node? h = st.node? h := fun h => by simp only [Store.node?, hnodes]
  have hlast : chainEnd e.ews j0 L.length = e.et := hB.last
  have hlenO : (chainOffs e.ews j0 L.length).length = L.length := chainOffs_length _ _ _
  have hge : ∀ o ∈ chainOffs e.ews j0 L.length, j0 ≤ o := fun o ho => chainOffs_mem_ge _ _ _ _ ho
  have hj0 : j0 ≤ e.et := by rw [← hlast]; exact chainEnd_ge _ _ _
  have htile : ∀ i p, (chainOffs e.ews j0 L.length)[i]? = some p →
      p + crecSize e.ews p = ((chainOffs e.ews j0 L.length)[i + 1]?).getD e.et := by
    intro i p h; rw [← hlast]; exact chain_tile _ _ _ _ _ h
  have hhead : ((chainOffs e.ews j0 L.length)[0]?).getD e.et = j0 := by
    rw [← hlast]; exact chain_head _ _ _
  have hcrec := hB.crec
  have htin := hB.tables_in
  have hlaid := hB.laid
  have hthm := hB.thm0
  have hlt : ∀ o ∈ chainOffs e.ews j0 L.length, o + 6 ≤ e.et := by
    intro o ho
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    obtain ⟨c, hc⟩ := br_get_some_of_len hlenO hi
    exact (hcrec i c o hc hi).1
  have hmono : (chainOffs e.ews j0 L.length).Pairwise (· < ·) :=
    chain_pairwise _ _ _ (fun p hp => by have := hlt p hp; rw [hlast]; omega)
  generalize chainOffs e.ews j0 L.length = offs at hlenO hge htile hhead hcrec htin hlaid hthm hlt hmono ⊢
  have h1j0 : 1 ≤ j0 := hR.et_pos
  have hcap32 : e.ews.length < 2 ^ 32 := hR.ews_cap
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have hlen : e.off.length = E.consts.size := hR.off_len
  have hRcrec : ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o → CRecOK e.ews j0 o c := hR.crec
  have hRword : ∀ (h : Nat) (v : NodeN), st.node? h = some (.n v) → (st.declOf h = 0 ↔ nw img.ws h = 0) ∧
      ∀ k, st.declOf h = k + 1 → e.off[k]? = some (nw img.ws h) := hR.word
  have hRname : ∀ (h : Nat) (v : NodeN) (k : Nat) (c : CInfoH), st.node? h = some (.n v) → st.declOf h = k + 1 → E.consts[k]? = some c →
      c.cv.name = h := hR.name
  have hRtile : ∀ k o, e.off[k]? = some o → o + crecSize e.ews o = (e.off[k + 1]?).getD j0 := hR.tile
  have hRown : ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o → nw img.ws c.cv.name = o := hR.own
  have hRtables : E.tables.toList =
      (List.range E.consts.size).filterMap (tableOfK (EnvV.ofT E wk) e.ews e.off) := hR.tables
  have hRtin : ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o → kindOf e.ews o = 4 → c5Of e.ews o ≠ 0 →
      c5Of e.ews o + tableWords (ConLecheX86.Prove.Store.fld (e.ews.getD (c5Of e.ews o) 0) 32 32) ≤ j0 :=
    hR.tables_in
  have hn0 : e.n = 0 := by
    have h : ([] : List CInfoH).length = e.n := hR.ovl_len
    simp only [List.length_nil] at h; omega
  have hnm : ∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → offs[i]? = some o → nameAt e.ews o = c.cv.name :=
    fun i c o hc ho => (hcrec i c o hc ho).2.1
  have hoffB : ∀ o ∈ offs, ∃ c ∈ L, nameAt e.ews o = c.cv.name := by
    intro o ho
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    obtain ⟨c, hc⟩ := br_get_some_of_len hlenO hi
    exact ⟨c, List.mem_of_getElem? hc, hnm i c o hc hi⟩
  have hmapeq : offs.map (nameAt e.ews) = L.map (fun c : CInfoH => c.cv.name) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases hO : offs[i]? with
    | none =>
      cases hL : L[i]? with
      | none => rfl
      | some c =>
        obtain ⟨o, ho⟩ := br_get_some_of_len hlenO.symm hL
        rw [hO] at ho; cases ho
    | some o =>
      obtain ⟨c, hc⟩ := br_get_some_of_len hlenO hO
      rw [hc]; simp [hnm i c o hc hO]
  have hnd : (offs.map (nameAt e.ews)).Nodup := by rw [hmapeq]; exact hF.nodup
  have hlenW : (nwFold e.ews img.ws offs).length = img.ws.length := nwFold_length _ _ _
  have hagW : ∀ j, (∀ b vb, st.node? b = some (.n vb) → b + 2 ≠ j) →
      (nwFold e.ews img.ws offs).getD j 0 = img.ws.getD j 0 := by
    intro j hj
    apply nwFold_other
    intro o ho
    obtain ⟨c, hc, hnmc⟩ := hoffB o ho
    obtain ⟨vb, hvb⟩ := hF.names c hc
    rw [hnmc]; exact hj _ vb hvb
  have hnwB : ∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → offs[i]? = some o → nw (nwFold e.ews img.ws offs) c.cv.name = o := by
    intro i c o hc ho
    have hcm := List.mem_of_getElem? hc
    have hom := List.mem_of_getElem? ho
    obtain ⟨vb, hvb⟩ := hF.names c hcm
    have hw := name_word_lt hok hvb
    unfold nw
    rw [← hnm i c o hc ho] at hw ⊢
    rw [nwFold_hit _ _ _ _ hnd hom hw, fld_putW32]
    have := hlt o hom
    exact Nat.mod_eq_of_lt (by omega)
  have hnwO : ∀ h : Nat, (∀ c ∈ L, c.cv.name ≠ h) → nw (nwFold e.ews img.ws offs) h = nw img.ws h := by
    intro h hh
    unfold nw
    rw [nwFold_other]
    intro o ho
    obtain ⟨c, hc, hnmc⟩ := hoffB o ho
    rw [hnmc]
    exact fun heq => hh c hc (Nat.add_right_cancel heq)
  have hold : ∀ (k : Nat) (c : CInfoH), E.consts[k]? = some c → ∀ c' ∈ L, c'.cv.name ≠ c.cv.name := by
    intro k c hc c' hc' heq
    have hk : k < e.off.length := by rw [hlen]; exact (Array.getElem?_eq_some_iff.mp hc).1
    have ho : e.off[k]? = some e.off[k] := List.getElem?_eq_getElem hk
    have hown := hRown k c _ hc ho
    have hpos : 0 < e.off[k] := hR.off_pos k _ ho
    obtain ⟨vb, hvb⟩ := hF.names c' hc'
    have hw := (hRword c'.cv.name vb hvb).1.mp (hF.undecl c' hc')
    rw [heq] at hw
    omega
  refine ⟨⟨hwf', br_arenaOK hok.arena hok.wf hnodes hres hcap hlenW hagW, ?_, ?_,
    hotOK_congr hnode hok.tapp, hotOK_congr hnode hok.tlam, hotOK_congr hnode hok.tpi⟩, ?_⟩
  · show img.top = st'.top
    rw [htop]; exact hok.top
  · show img.limit = st'.cap
    rw [hcap]; exact hok.limit
  refine
    { et_pos := by show 1 ≤ e.et; omega
      et_le := het
      ews_cap := hcap32
      rt_le := hR.rt_le
      eb_geom := hR.eb_geom
      rb_geom := hR.rb_geom
      ob_geom := hR.ob_geom
      ows_len := hR.ows_len
      mws_len := hR.mws_len
      rws_len := hR.rws_len
      decl_name := by
        show ∀ (h : Nat), st'.declOf h ≠ 0 → ∃ v, st'.node? h = some (.n v)
        intro h hd
        rw [hnode]
        by_cases hb : ∃ c ∈ L, c.cv.name = h
        · obtain ⟨c, hcL, rfl⟩ := hb
          exact hF.names c hcL
        · have hb' : ∀ c ∈ L, c.cv.name ≠ h := fun c hc e => hb ⟨c, hc, e⟩
          rw [hdB h hb'] at hd
          exact hR.decl_name h hd
      own_decl := by
        show ∀ (k : Nat) (c : CInfoH), (E.consts ++ L.toArray)[k]? = some c → st'.declOf c.cv.name = k + 1
        intro k c hc
        rcases Nat.lt_or_ge k E.consts.size with h1 | h1
        · rw [Array.getElem?_append_left h1] at hc
          rw [hdB c.cv.name (hold k c hc)]
          exact hR.own_decl k c hc
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
          rw [br_arr_get_right] at hc
          rw [hdA i c hc]
      off_len := ?_
      off_pos := ?_
      off_mono := ?_
      crec := ?_
      word := ?_
      name := ?_
      tile := ?_
      own := ?_
      tables := ?_
      tables_in := ?_
      n_le := hR.n_le
      ovl_len := hR.ovl_len
      ovl := ?_
      map := ?_
      probe := ?_
      fresh := ?_
      laid := ?_
      w0 := hR.w0
      thm0 := ?_ }
  ·
    show (e.off ++ offs).length = (E.consts ++ L.toArray).size
    simp [hlen, hlenO]
  ·
    show ∀ k o, (e.off ++ offs)[k]? = some o → 0 < o
    intro k o hk
    rcases Nat.lt_or_ge k e.off.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk; exact hR.off_pos k o hk
    · rw [List.getElem?_append_right h1] at hk
      have := hge o (List.mem_of_getElem? hk); omega
  ·
    show (e.off ++ offs).Pairwise (· < ·)
    refine List.pairwise_append.mpr ⟨hR.off_mono, hmono, fun x hx y hy => ?_⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    have hkl : k < E.consts.size := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨c, hc⟩ := br_arr_some hkl
    have := (hRcrec k c x hc hk).1
    have := hge y hy
    omega
  ·
    show ∀ k c o, (E.consts ++ L.toArray)[k]? = some c → (e.off ++ offs)[k]? = some o → CRecOK e.ews e.et o c
    intro k c o hc ho
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · rw [Array.getElem?_append_left h1] at hc
      have h1' : k < e.off.length := by omega
      rw [List.getElem?_append_left h1'] at ho
      exact br_crec_mono (hRcrec k c o hc ho) hj0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_arr_get_right] at hc
      rw [← hlen, br_list_get_right] at ho
      exact hcrec i c o hc ho
  ·
    show ∀ h v, st'.node? h = some (.n v) → (st'.declOf h = 0 ↔ nw (nwFold e.ews img.ws offs) h = 0) ∧
        ∀ k, st'.declOf h = k + 1 → (e.off ++ offs)[k]? = some (nw (nwFold e.ews img.ws offs) h)
    intro h v hv
    rw [hnode] at hv
    by_cases hb : ∃ c ∈ L, c.cv.name = h
    · obtain ⟨c, hcL, rfl⟩ := hb
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcL
      obtain ⟨o, ho⟩ := br_get_some_of_len hlenO.symm hi
      rw [hdA i c hi, hnwB i c o hi ho]
      have := hge o (List.mem_of_getElem? ho)
      refine ⟨⟨fun hh => by omega, fun hh => by omega⟩, fun k hk => ?_⟩
      have hk' : k = E.consts.size + i := by omega
      subst hk'
      rw [← hlen, br_list_get_right]; exact ho
    · have hb' : ∀ c ∈ L, c.cv.name ≠ h := fun c hc e => hb ⟨c, hc, e⟩
      rw [hdB h hb', hnwO h hb']
      obtain ⟨w1, w2⟩ := hRword h v hv
      refine ⟨w1, fun k hk => ?_⟩
      have := w2 k hk
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
  ·
    show ∀ h v k c, st'.node? h = some (.n v) → st'.declOf h = k + 1 → (E.consts ++ L.toArray)[k]? = some c →
        c.cv.name = h
    intro h v k c hv hd hc
    rw [hnode] at hv
    by_cases hb : ∃ c ∈ L, c.cv.name = h
    · obtain ⟨c0, hcL, rfl⟩ := hb
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcL
      rw [hdA i c0 hi] at hd
      have hk' : k = E.consts.size + i := by omega
      subst hk'
      rw [br_arr_get_right, hi] at hc
      obtain rfl : c0 = c := Option.some.inj hc
      rfl
    · have hb' : ∀ c ∈ L, c.cv.name ≠ h := fun c hc e => hb ⟨c, hc, e⟩
      rw [hdB h hb'] at hd
      have hk := (List.getElem?_eq_some_iff.mp ((hRword h v hv).2 k hd)).1
      have hk' : k < E.consts.size := by omega
      rw [Array.getElem?_append_left hk'] at hc
      exact hRname h v k c hv hd hc
  ·
    show ∀ k o, (e.off ++ offs)[k]? = some o → o + crecSize e.ews o = ((e.off ++ offs)[k + 1]?).getD e.et
    intro k o hk
    rcases Nat.lt_or_ge k e.off.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk
      have ht := hRtile k o hk
      rcases Nat.lt_or_ge (k + 1) e.off.length with h2 | h2
      · rw [List.getElem?_append_left h2, ht]
        simp [List.getElem?_eq_getElem h2]
      · rw [List.getElem?_eq_none h2] at ht
        rw [List.getElem?_append_right h2, show k + 1 - e.off.length = 0 by omega, hhead]
        exact ht
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_list_get_right] at hk
      rw [show e.off.length + i + 1 = e.off.length + (i + 1) by omega, br_list_get_right]
      exact htile i o hk
  ·
    show ∀ (k : Nat) (c : CInfoH) (o : Nat), (E.consts ++ L.toArray)[k]? = some c → (e.off ++ offs)[k]? = some o →
        nw (nwFold e.ews img.ws offs) c.cv.name = o
    intro k c o hc ho
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · rw [Array.getElem?_append_left h1] at hc
      have h1' : k < e.off.length := by omega
      rw [List.getElem?_append_left h1'] at ho
      rw [hnwO c.cv.name (hold k c hc)]
      exact hRown k c o hc ho
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_arr_get_right] at hc
      rw [← hlen, br_list_get_right] at ho
      exact hnwB i c o hc ho
  ·
    show (E.tables ++ (blockTabs e.ews offs L).toArray).toList =
      (List.range (E.consts ++ L.toArray).size).filterMap
        (tableOfK ⟨⟨E.consts ++ L.toArray, E.tables ++ (blockTabs e.ews offs L).toArray⟩, [], wk⟩ e.ews (e.off ++ offs))
    simp only [Array.toList_append, Array.size_append, List.size_toArray]
    rw [List.range_add, List.filterMap_append, List.filterMap_map]
    congr 1
    · rw [hRtables]
      apply br_filterMap_congr
      intro x hx
      have hx' : x < E.consts.size := List.mem_range.mp hx
      have hx'' : x < e.off.length := by omega
      simp only [tableOfK, EnvV.ofT]
      rw [Array.getElem?_append_left hx', List.getElem?_append_left hx'']
    · unfold blockTabs
      apply br_filterMap_congr
      intro i _
      simp only [Function.comp_apply, tableOfK]
      rw [br_arr_get_right, ← hlen, br_list_get_right]
      cases L[i]? <;> cases offs[i]? <;> rfl
  ·
    intro k c o hc ho hk h5
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · have hc' : (E.consts ++ L.toArray)[k]? = some c := hc
      rw [Array.getElem?_append_left h1] at hc'
      have h1' : k < e.off.length := by omega
      have ho' : (e.off ++ offs)[k]? = some o := ho
      rw [List.getElem?_append_left h1'] at ho'
      exact Nat.le_trans (hRtin k c o hc' ho' hk h5) hj0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      have ho' : (e.off ++ offs)[E.consts.size + i]? = some o := ho
      rw [← hlen, br_list_get_right] at ho'
      exact htin i o ho' hk h5
  ·
    intro j c hc
    simp at hc
  ·
    show e.mws = mapAt { e with off := e.off ++ offs } e.n
    have hm : e.mws = mapAt { e with et := j0 } e.n := hR.map
    rw [hn0] at hm ⊢
    exact hm
  ·
    intro j hj
    exact absurd (show j < e.n from hj) (by omega)
  ·
    intro j hj
    exact absurd (show j < e.n from hj) (by omega)
  ·
    show ∀ k c o, (E.consts ++ L.toArray)[k]? = some c → (e.off ++ offs)[k]? = some o → Laid.LaidOut e.ews o c
    intro k c o hc ho
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · rw [Array.getElem?_append_left h1] at hc
      have h1' : k < e.off.length := by omega
      rw [List.getElem?_append_left h1'] at ho
      exact hR.laid k c o hc ho
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_arr_get_right] at hc
      rw [← hlen, br_list_get_right] at ho
      exact hlaid i c o hc ho
  ·
    show ∀ k o, (e.off ++ offs)[k]? = some o → kindOf e.ews o = 3 → ConLecheX86.Prove.Env.u32At e.ews (o + 2) 1 = 0
    intro k o ho hk3
    rcases Nat.lt_or_ge k e.off.length with h1 | h1
    · rw [List.getElem?_append_left h1] at ho
      exact hR.thm0 k o ho hk3
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_list_get_right] at ho
      exact hthm i o ho hk3

end ConLecheX86.Prove.Env.Block
