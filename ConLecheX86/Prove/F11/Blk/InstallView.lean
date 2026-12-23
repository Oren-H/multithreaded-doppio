import ConLecheX86.Prove.F11.Blk.InstallLemmas

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IPfx

/-- In a list of constants with distinct names, the first one of `c`'s name is `c`. -/
theorem find_name_self : ∀ {L : List CInfoH} {c : CInfoH}, (L.map (·.cv.name)).Nodup → c ∈ L →
    L.find? (fun c' => c'.cv.name == c.cv.name) = some c
  | [], _, _, h => absurd h List.not_mem_nil
  | c0 :: L, c, hnd, hc => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp
    · have hne : c0.cv.name ≠ c.cv.name := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨c, hc', rfl⟩)
      have hb : (c0.cv.name == c.cv.name) = false := by simpa using hne
      rw [List.find?_cons, hb]
      exact find_name_self hnd.2 hc'

theorem envAfter_consts (wk : Wk) (st : Store) (E : EnvT) (cs : List CInfoH) (Q : List ProjTableH) :
    (envAfter wk st E cs Q).consts = E.consts ++ cs.toArray := by
  unfold envAfter
  rw [instAll_snd]

theorem envAfter_tables (wk : Wk) (st : Store) (E : EnvT) (cs : List CInfoH) (Q : List ProjTableH) :
    (envAfter wk st E cs Q).tables = E.tables ++ Q.toArray := by
  unfold envAfter
  rw [instAll_snd]

/-- **The installs realise the overlay**: after them the table's view finds by every name what the view at the
call (the block on the overlay) found. -/
theorem findV_after {st : Store} {E : EnvT} {wk : Wk} {cs : List CInfoH} (Q : List ProjTableH)
    (hfr : Fresh st cs) (hlt : ∀ h k, st.declOf h = k + 1 → k < E.consts.size) (n : Handle) :
    (EnvV.ofT (envAfter wk st E cs Q) wk).findV (instAll wk cs (st, E)).1 n =
      (EnvV.pushAll cs (EnvV.ofT E wk)).findV st n := by
  obtain ⟨hb, -, ho⟩ := pushAll_fields cs (EnvV.ofT E wk)
  have hL : (EnvV.ofT (envAfter wk st E cs Q) wk).findV (instAll wk cs (st, E)).1 n =
      (envAfter wk st E cs Q).findH (instAll wk cs (st, E)).1 n := rfl
  have hR : (EnvV.pushAll cs (EnvV.ofT E wk)).findV st n =
      match cs.reverse.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => E.findH st n := by
    unfold EnvV.findV
    rw [ho, hb]
    simp only [EnvV.ofT, List.append_nil]
    rfl
  rw [hL, hR]
  have hnd : (cs.reverse.map (·.cv.name)).Nodup := by
    rw [List.map_reverse]; exact List.pairwise_reverse.mpr (hfr.nodup.imp Ne.symm)
  by_cases hn : ∃ c ∈ cs, c.cv.name = n
  · obtain ⟨c, hc, rfl⟩ := hn
    rw [find_name_self hnd (List.mem_reverse.mpr hc)]
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
    unfold EnvT.findH
    rw [instAll_declOf_mem wk cs (st, E) hfr.nodup i c (by rw [← hci]; exact List.getElem?_eq_getElem hi),
      envAfter_consts]
    dsimp only
    rw [Array.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_toArray]
    rw [List.getElem?_eq_getElem hi, hci]
  · have hn' : ∀ c ∈ cs, c.cv.name ≠ n := fun c hc e => hn ⟨c, hc, e⟩
    rw [List.find?_eq_none.mpr (fun x hx => by simpa using hn' x (List.mem_reverse.mp hx))]
    dsimp only
    unfold EnvT.findH
    rw [instAll_declOf_other wk cs (st, E) n hn', envAfter_consts]
    dsimp only
    cases hd : st.declOf n with
    | zero => rfl
    | succ k =>
      dsimp only
      rw [Array.getElem?_append_left (hlt n k hd)]

theorem FoundTypes.of_find {st st' : Store} {fe0 fe' : EnvV} (h : FoundTypes st fe0) (hx : st.Ext st')
    (hfv : ∀ n, fe'.findV st' n = fe0.findV st n) : FoundTypes st' fe' := by
  intro n c hf
  rw [hfv] at hf
  exact isSome_decodeE_of_ext hx (h n c hf)

theorem FoundLives.of_find {st st' : Store} {fe0 fe' : EnvV} (h : FoundLives st fe0) (hx : st.Ext st')
    (hfv : ∀ n, fe'.findV st' n = fe0.findV st n) : FoundLives st' fe' := by
  intro n c hf
  rw [hfv] at hf
  exact ConstLive.ext hx (h n c hf)

/-- A table the new view finds is one of the appended `Q`, or one the old view found. -/
theorem findTable_of_find {st st' : Store} {fe0 fe' : EnvV} {Q : List ProjTableH}
    (hfv : ∀ n, fe'.findV st' n = fe0.findV st n) (htab : fe'.base.tables = fe0.base.tables ++ Q.toArray)
    {T : Handle} {tb : ProjTableH} (h : fe'.findTableV st' T = some tb) :
    tb ∈ Q ∨ fe0.findTableV st T = some tb := by
  unfold EnvV.findTableV at h ⊢
  rw [hfv] at h
  split at h
  · rename_i hs
    rw [if_pos hs]
    rw [htab, Array.toList_append, List.reverse_append, List.find?_append] at h
    cases hq : (Q.toArray.toList.reverse.find? (·.structName == T)) with
    | none => rw [hq, Option.none_or] at h; exact Or.inr h
    | some tq =>
      rw [hq, Option.some_or] at h
      cases h
      left
      have := List.mem_of_find?_eq_some hq
      simpa using this
  · cases h

theorem TableCtors.of_find {st st' : Store} {fe0 fe' : EnvV} {Q : List ProjTableH} (h : TableCtors st fe0)
    (hq : ∀ tb ∈ Q, TabLive st tb) (hx : st.Ext st') (hfv : ∀ n, fe'.findV st' n = fe0.findV st n)
    (htab : fe'.base.tables = fe0.base.tables ++ Q.toArray) : TableCtors st' fe' := by
  intro T tb hf
  rcases findTable_of_find hfv htab hf with hm | ho
  · exact IsNameN.ext hx (hq tb hm).1
  · exact IsNameN.ext hx (h T tb ho)

theorem TableBodies.of_find {st st' : Store} {fe0 fe' : EnvV} {Q : List ProjTableH} (h : TableBodies st fe0)
    (hq : ∀ tb ∈ Q, TabLive st tb) (hx : st.Ext st') (hfv : ∀ n, fe'.findV st' n = fe0.findV st n)
    (htab : fe'.base.tables = fe0.base.tables ++ Q.toArray) : TableBodies st' fe' := by
  intro T tb hf b hb
  rcases findTable_of_find hfv htab hf with hm | ho
  · exact isSome_decodeE_of_ext hx ((hq tb hm).2 b hb)
  · exact isSome_decodeE_of_ext hx (h T tb ho b hb)

/-- **The four clauses after the install**: TYPES, TABLE CTORS, LIVES, TABLE BODIES of the view `ofT E' wk` over
the store `installH` leaves, from those of the call's view `(ofT E wk).pushAll cs` and the appended tables' own
facts. -/
theorem env4_after {st : Store} {E : EnvT} {wk : Wk} {cs : List CInfoH} {Q : List ProjTableH}
    (hfr : Fresh st cs) (hlt : ∀ h k, st.declOf h = k + 1 → k < E.consts.size)
    (hx : st.Ext (instAll wk cs (st, E)).1) (hq : ∀ tb ∈ Q, TabLive st tb)
    (hT : FoundTypes st (EnvV.pushAll cs (EnvV.ofT E wk))) (hC : TableCtors st (EnvV.pushAll cs (EnvV.ofT E wk)))
    (hL : FoundLives st (EnvV.pushAll cs (EnvV.ofT E wk))) (hB : TableBodies st (EnvV.pushAll cs (EnvV.ofT E wk))) :
    FoundTypes (instAll wk cs (st, E)).1 (EnvV.ofT (envAfter wk st E cs Q) wk) ∧
      TableCtors (instAll wk cs (st, E)).1 (EnvV.ofT (envAfter wk st E cs Q) wk) ∧
      FoundLives (instAll wk cs (st, E)).1 (EnvV.ofT (envAfter wk st E cs Q) wk) ∧
      TableBodies (instAll wk cs (st, E)).1 (EnvV.ofT (envAfter wk st E cs Q) wk) := by
  have hfv := findV_after (wk := wk) Q hfr hlt
  have htab : (EnvV.ofT (envAfter wk st E cs Q) wk).base.tables =
      (EnvV.pushAll cs (EnvV.ofT E wk)).base.tables ++ Q.toArray := by
    rw [(pushAll_fields cs (EnvV.ofT E wk)).1]
    exact envAfter_tables wk st E cs Q
  exact ⟨FoundTypes.of_find hT hx hfv, TableCtors.of_find hC hq hx hfv htab, FoundLives.of_find hL hx hfv,
    TableBodies.of_find hB hq hx hfv htab⟩

/-- `mapM` in `Option` succeeds exactly when it succeeds at every element. -/
theorem mapM_isSome_iff {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.mapM f).isSome = true ↔ ∀ a ∈ l, (f a).isSome = true
  | [] => by simp
  | a :: l => by
    have ih := mapM_isSome_iff f l
    simp only [List.mapM_cons, List.mem_cons, forall_eq_or_imp]
    cases h : f a <;> cases h2 : l.mapM f <;> simp_all

/-- A name node decodes (under `WF`). -/
theorem decodeN_of_name {st : Store} (hwf : st.WF) {h : Handle} (hn : IsNameN st h) :
    (st.decodeN h).isSome = true := by
  obtain ⟨v, hv⟩ := hn
  exact ConLecheX86.Link.decodeN_isSome_of_view hwf (ConLecheX86.Link.viewN_of_node hv)

theorem decFire_isSome {st : Store} {f : RecRuleFireH} (h : FireLive st f) : (st.decFire f).isSome = true := by
  cases f with
  | plain => rfl
  | nested lv ps =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decodeL lv).2 h1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decodeE ps).2 h2)
    simp [ConLecheX86.Model.Store.decFire, ConLecheX86.Model.Store.decLs, ConLecheX86.Model.Store.decEs, ha, hb]
  | levels lv =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decodeL lv).2 h)
    simp [ConLecheX86.Model.Store.decFire, ConLecheX86.Model.Store.decLs, ha]

/-- A constant decodes (`decCI`) from the view's clauses for it and its rules' right-hand sides. -/
theorem decCI_isSome {st : Store} (hwf : st.WF) {c : CInfoH} (hd : ConstDecs st c)
    (ht : (st.decodeE c.cv.type).isSome = true) (hN : CNames st c) (hL : ConstLive st c)
    (hR : ConLecheX86.Prove.F11.Blk.RhsLive st c) : (st.decCI c).isSome = true := by
  have hcv : (st.decCV c.cv).isSome = true := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.1
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decodeN c.cv.lps).2 hd.2.1)
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
    simp [ConLecheX86.Model.Store.decCV, ConLecheX86.Model.Store.decNs, hn, hls, hT]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcv
  cases c with
  | axiomInfo cv =>
    simp only [CInfoH.cv] at hv
    simp [ConLecheX86.Model.Store.decCI, hv]
  | defnInfo cv x hint =>
    simp only [CInfoH.cv] at hv
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hd.2.2.1 cv x hint rfl)
    simp [ConLecheX86.Model.Store.decCI, hv, he]
  | thmInfo cv =>
    simp only [CInfoH.cv] at hv
    simp [ConLecheX86.Model.Store.decCI, hv]
  | indInfo cv caps =>
    simp only [CInfoH.cv] at hv
    obtain ⟨hc, ha⟩ := hN
    obtain ⟨l1, h1⟩ := Option.isSome_iff_exists.mp
      ((mapM_isSome_iff st.decodeN caps.all).2 fun n hn => decodeN_of_name hwf (ha n hn))
    obtain ⟨l2, h2⟩ := Option.isSome_iff_exists.mp
      ((mapM_isSome_iff st.decodeN caps.ctors).2 fun n hn => decodeN_of_name hwf (hc n hn))
    simp [ConLecheX86.Model.Store.decCI, ConLecheX86.Model.Store.decCaps, ConLecheX86.Model.Store.decNs, hv, h1,
      h2]
  | ctorInfo cv nP nF T =>
    simp only [CInfoH.cv] at hv
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (decodeN_of_name hwf hN)
    simp [ConLecheX86.Model.Store.decCI, hv, hn]
  | recInfo cv mI rP isK rules =>
    simp only [CInfoH.cv] at hv
    have hr : ∀ rl ∈ rules, (st.decRule rl).isSome = true := by
      intro rl hrl
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (decodeN_of_name hwf (hN rl hrl))
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (decFire_isSome (hL.2.2 rl hrl))
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hR cv mI rP isK rules rfl rl hrl)
      simp [ConLecheX86.Model.Store.decRule, hn, hf, he]
    obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decRule rules).2 hr)
    simp [ConLecheX86.Model.Store.decCI, hv, hrs]

/-- A projection table decodes (`decPT`) from its names and bodies. -/
theorem decPT_isSome {st : Store} {t : ProjTableH} (hs : (st.decodeN t.structName).isSome = true)
    (hl : ∀ p ∈ t.levelParams, (st.decodeN p).isSome = true) (hc : (st.decodeN t.ctor).isSome = true)
    (hb : ∀ b ∈ t.bodies.toList, (st.decodeE b).isSome = true) : (st.decPT t).isSome = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decodeN t.levelParams).2 hl)
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decodeE t.bodies.toList).2 hb)
  simp [ConLecheX86.Model.Store.decPT, ConLecheX86.Model.Store.decNs, ha, hb', hc', hd]

theorem decode_isSome_of {st : Store} {E : EnvT} (hc : ∀ c ∈ E.consts.toList, (st.decCI c).isSome = true)
    (ht : ∀ t ∈ E.tables.toList, (st.decPT t).isSome = true) : (E.decode st).isSome = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decCI _).2 hc)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((mapM_isSome_iff st.decPT _).2 ht)
  simp [EnvT.decode, ha, hb]

theorem decode_parts {st : Store} {E : EnvT} (h : (E.decode st).isSome = true) :
    (∀ c ∈ E.consts.toList, (st.decCI c).isSome = true) ∧ ∀ t ∈ E.tables.toList, (st.decPT t).isSome = true := by
  unfold EnvT.decode at h
  cases ha : E.consts.toList.mapM st.decCI with
  | none => simp [ha] at h
  | some a =>
    cases hb : E.tables.toList.mapM st.decPT with
    | none => simp [ha, hb] at h
    | some b => exact ⟨(mapM_isSome_iff _ _).1 (by rw [ha]; rfl), (mapM_isSome_iff _ _).1 (by rw [hb]; rfl)⟩

/-- THE TABLE DECODES after the install: the base's, the block's constants', the appended tables'. -/
theorem envDec_after {st st' : Store} {E : EnvT} {wk : Wk} {cs : List CInfoH} {Q : List ProjTableH}
    (hx : st.Ext st') (hE : (E.decode st).isSome = true) (hcs : ∀ c ∈ cs, (st.decCI c).isSome = true)
    (hQ : ∀ t ∈ Q, (st.decPT t).isSome = true) : EnvDec st' (EnvV.ofT (envAfter wk st E cs Q) wk) := by
  have h : EnvDec st (EnvV.ofT (envAfter wk st E cs Q) wk) := by
    show ((envAfter wk st E cs Q).decode st).isSome = true
    obtain ⟨h1, h2⟩ := decode_parts hE
    apply decode_isSome_of
    · rw [envAfter_consts, Array.toList_append]
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact h1 c h
      · exact hcs c (by simpa using h)
    · rw [envAfter_tables, Array.toList_append]
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact h2 t h
      · exact hQ t (by simpa using h)
  exact h.of_step hx

/-- The call's view finds every constant of the block (on the overlay). -/
theorem findV_pushAll_mem {st : Store} {E : EnvT} {wk : Wk} {cs : List CInfoH} (hfr : Fresh st cs)
    {c : CInfoH} (hc : c ∈ cs) : (EnvV.pushAll cs (EnvV.ofT E wk)).findV st c.cv.name = some c := by
  obtain ⟨hb, -, ho⟩ := pushAll_fields cs (EnvV.ofT E wk)
  have hnd : (cs.reverse.map (·.cv.name)).Nodup := by
    rw [List.map_reverse]; exact List.pairwise_reverse.mpr (hfr.nodup.imp Ne.symm)
  have hR : (EnvV.pushAll cs (EnvV.ofT E wk)).findV st c.cv.name =
      match cs.reverse.find? (fun c' => c'.cv.name == c.cv.name) with
      | some c => some c
      | none => E.findH st c.cv.name := by
    unfold EnvV.findV
    rw [ho, hb]
    simp only [EnvV.ofT, List.append_nil]
    rfl
  rw [hR, find_name_self hnd (List.mem_reverse.mpr hc)]

end ConLecheX86.Prove.F11.Blk.IPfx
