module

public import ConLecheX86.M5.LinkSpec

@[expose] public section

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

/-- The parts' links, as one hypothesis. -/
structure PartLinks : Prop where
  ext : RelExt
  start : StartLink
  name : NameLink
  level : LevelLink
  expr : ExprLink
  simple : DeclLinkSimple
  ind : DeclLinkInd

/-! ## The reader -/

theorem rdScan_sound : ReaderSound rdScan := by
  intro b i r j h
  have hs := scanLineFwd_spec b i
  unfold rdScan at h
  cases hsc : scanLineFwd b i with
  | ok r' j' =>
    rw [hsc] at h hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hs
  | err e => rw [hsc] at h; cases h

/-! ## One line -/

theorem applyLineM_link_of (L : PartLinks) {room : Room} {p p' : PState} {s : StateD} {r : LineRec}
    {n : Nat} (hr : Rel p s) (h : applyLineM room p r n = .ok p') :
    ∃ s', applyOk s r n = some s' ∧ Rel p' s' ∧ p.st ≤ p'.st := by
  unfold applyLineM at h
  by_cases hpl : r.placed (n == 0) = true
  · rw [ite_eq_left hpl] at h
    cases r with
    | header =>
      cases h
      exact ⟨s, by simp [applyOk, applyLine, hpl, applyRecord, pure, Except.pure],
        hr, Store.Ext.refl _⟩
    | name i x =>
      obtain ⟨s', hs', hr', hle⟩ := L.name p p' s i x hr h
      exact ⟨s', by simp [applyOk, applyLine, hpl, applyRecord, hs', bind, Except.bind, pure,
        Except.pure], hr', hle⟩
    | level i x =>
      obtain ⟨s', hs', hr', hle⟩ := L.level p p' s i x hr h
      exact ⟨s', by simp [applyOk, applyLine, hpl, applyRecord, hs', bind, Except.bind, pure,
        Except.pure], hr', hle⟩
    | expr i x =>
      obtain ⟨s', hs', hr', hle⟩ := L.expr p p' s i x hr h
      exact ⟨s', by simp [applyOk, applyLine, hpl, applyRecord, hs', bind, Except.bind, pure,
        Except.pure], hr', hle⟩
    | decl d =>
      simp only [bind, Except.bind] at h
      cases hd : declOfH p d with
      | error e => rw [hd] at h; cases h
      | ok dh =>
        rw [hd] at h
        simp only at h
        by_cases hroom : room p.decls dh = true
        · rw [ite_eq_left hroom] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hlink : DeclLinkAt d := by
            by_cases hind : ∃ tys cts rcs, d = .ind tys cts rcs
            · obtain ⟨tys, cts, rcs, rfl⟩ := hind
              exact L.ind tys cts rcs
            · exact L.simple d (fun tys cts rcs he => hind ⟨tys, cts, rcs, he⟩)
          obtain ⟨x, hx, hdx⟩ := hlink p s dh hr hd
          refine ⟨pushDecl s x, ?_, ?_, Store.Ext.refl _⟩
          · simp [applyOk, applyLine, hpl, applyRecord, applyDeclD, processLineCoreD, declOf,
              StateD.lk, hx, bind, Except.bind, pure, Except.pure]
          · exact { wf := hr.wf, names := hr.names, namesDec := hr.namesDec, levels := hr.levels,
                    levelsDec := hr.levelsDec, exprs := hr.exprs, exprsDec := hr.exprsDec,
                    decls := by
                      simp only [pushDecl, Array.toList_push, List.mapM_append, hr.decls]
                      simp [hdx] }
        · rw [ite_eq_right hroom] at h
          cases h
  · rw [ite_eq_right hpl] at h
    cases h

/-! ## The loop -/

theorem loopM_link_of (L : PartLinks) {rd : LineReader} (hrd : ReaderSound rd) {room : Room}
    {p p' : PState} {s : StateD} {b : ByteArray} {i : USize} {n : Nat}
    (hr : Rel p s) (h : loopM rd room p b i n = .ok p') :
    ∃ s', parseLines s (tailAt b i) n = some s' ∧ Rel p' s' ∧ p.st ≤ p'.st := by
  induction p, i, n using loopM.induct (rd := rd) (room := room) (b := b) generalizing s with
  | case1 p i n hi hrdn =>
    rw [loopM, dite_eq_left hi, hrdn] at h; cases h
  | case2 p i n hi r j hrdj e happ =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ] at h; cases h
  | case3 p i n hi r j hrdj p₁ happ hj0 =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, ↓reduceIte] at h
    cases h
    obtain ⟨hrec, hjn⟩ := hrd b i r j hrdj
    obtain ⟨s₁, hs₁, hr₁, hle₁⟩ := applyLineM_link_of L hr happ
    have hz : nextLine b i = 0 := by rw [← hjn]; simpa using hj0
    exact ⟨s₁, by rw [parseLines_at s b i n hi, hrec]; simp [hs₁, hz], hr₁, hle₁⟩
  | case4 p i n hi r j hrdj p₁ happ hj0 hij ih =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, dite_eq_left hij] at h
    obtain ⟨hrec, hjn⟩ := hrd b i r j hrdj
    obtain ⟨s₁, hs₁, hr₁, hle₁⟩ := applyLineM_link_of L hr happ
    obtain ⟨s₂, hs₂, hr₂, hle₂⟩ := ih hr₁ h
    have hz : nextLine b i ≠ 0 := by rw [← hjn]; simpa using hj0
    refine ⟨s₂, ?_, hr₂, hle₁.trans hle₂⟩
    rw [hjn] at hs₂
    rw [parseLines_at s b i n hi, hrec]
    simp [hs₁, hz, hs₂]
  | case5 p i n hi r j hrdj p₁ happ hj0 hij =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, dite_eq_right hij] at h
    cases h
  | case6 p i n hi =>
    rw [loopM, dite_eq_right hi] at h
    cases h
    refine ⟨s, ?_, hr, Store.Ext.refl _⟩
    rw [tailAt_of_not_lt hi, parseLines]; rfl

/-! ## One stream -/

theorem parseStream_link_bytes_of (L : PartLinks) {rd : LineReader} (hrd : ReaderSound rd)
    {room : Room} {st st' : Store} {b : ByteArray} {ds : Array DeclH} (hwf : st.WF)
    (h : parseStream rd room st b = .ok (st', ds)) :
    st'.WF ∧ st ≤ st' ∧
      ∃ r, Frontend.parseBytes b = .ok r ∧ ds.toList.mapM st'.decD = some r.decls.toList := by
  unfold parseStream at h
  by_cases hsz : b.size < USize.size
  · rw [ite_eq_left hsz] at h
    simp only [bind, Except.bind] at h
    cases hs0 : startM st with
    | error e => rw [hs0] at h; cases h
    | ok p₀ =>
      rw [hs0] at h
      simp only at h
      cases hl : loopM rd room p₀ b 0 0 with
      | error e => rw [hl] at h; cases h
      | ok p =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hr₀, hle₀⟩ := L.start st p₀ hwf hs0
        obtain ⟨s', hs', hr', hle'⟩ := loopM_link_of L hrd hr₀ hl
        have ho := parseBytes_toOption b hsz
        have ht : tailAt b 0 = bytes b := by
          rw [tailAt_zero_of_size_lt hsz, bytes_eq_of_size_lt hsz]
        rw [ht] at hs'
        rw [hs'] at ho
        refine ⟨hr'.wf, hle₀.trans hle', ParseResultD.ofState s', ?_, hr'.decls⟩
        cases hp : parseBytes b with
        | error e => rw [hp] at ho; simp [Except.toOption] at ho
        | ok r => rw [hp] at ho; simp [Except.toOption] at ho; rw [ho]
  · rw [ite_eq_right hsz] at h
    cases h

theorem parseStream_link_of (L : PartLinks) {rd : LineReader} (hrd : ReaderSound rd) {room : Room}
    {st st' : Store} {b : ByteArray} {ds : Array DeclH} (hwf : st.WF)
    (h : parseStream rd room st b = .ok (st', ds)) :
    st'.WF ∧ st ≤ st' ∧
      ∃ r, Frontend.parseChunks [b] = .ok r ∧ ds.toList.mapM st'.decD = some r.decls.toList := by
  obtain ⟨hwf', hle, r, hb, hd⟩ := parseStream_link_bytes_of L hrd hwf h
  have hsz : b.size < USize.size := by
    unfold parseStream at h
    by_cases hsz : b.size < USize.size
    · exact hsz
    · rw [ite_eq_right hsz] at h; cases h
  have hcat : concatBytes [b] = b := by simp [concatBytes, ByteArray.append_empty]
  have ho := parseChunks_toOption_parseBytes [b] (by rw [hcat]; exact hsz)
  rw [hcat, hb] at ho
  refine ⟨hwf', hle, r, ?_, hd⟩
  cases hp : parseChunks [b] with
  | error e => rw [hp] at ho; simp [Except.toOption] at ho
  | ok r' => rw [hp] at ho; simp [Except.toOption] at ho; rw [ho]

end ConLecheX86.Link.Parse
