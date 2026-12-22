module

public import ConLecheX86.M5.RenumLink
public import ConLecheX86.M5.Final

@[expose] public section

namespace ConLecheX86.Link.Renum

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Parse

/-! ## The records a loop reads -/

/-- The records read from position `i` on, to the end of the buffer or to a line without a newline. -/
inductive Reads (rd : LineReader) (b : ByteArray) : USize → List LineRec → Prop
  | done {i : USize} (hi : ¬ i < b.usize) : Reads rd b i []
  | last {i j : USize} {r : LineRec} (hi : i < b.usize) (hr : rd b i = some (r, j)) (hj : (j == 0) = true) :
      Reads rd b i [r]
  | line {i j : USize} {r : LineRec} {rs : List LineRec} (hi : i < b.usize) (hr : rd b i = some (r, j))
      (hj : (j == 0) = false) (hij : i < j) (hs : Reads rd b j rs) : Reads rd b i (r :: rs)

/-- A record applied to the parse state, after `n` lines. -/
abbrev Applier := PState → LineRec → Nat → Except Exit PState

/-- The applier folded over a list of records, the first one after `n` lines. -/
def foldApp (app : Applier) : PState → List LineRec → Nat → Except Exit PState
  | p, [], _ => .ok p
  | p, r :: rs, n =>
    match app p r n with
    | .error e => .error e
    | .ok p' => foldApp app p' rs (n + 1)

/-- A successful loop reads records and folds the applier over them. -/
theorem reads_of_loopM {rd : LineReader} {room : Room} {p p' : PState} {b : ByteArray} {i : USize} {n : Nat}
    (h : loopM rd room p b i n = .ok p') :
    ∃ rs, Reads rd b i rs ∧ foldApp (applyLineM room) p rs n = .ok p' := by
  suffices H : ∀ k (i : USize) (p : PState) (n : Nat), b.size - i.toNat = k → loopM rd room p b i n = .ok p' →
      ∃ rs, Reads rd b i rs ∧ foldApp (applyLineM room) p rs n = .ok p' from H _ i p n rfl h
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i p n hk h
  rw [loopM] at h
  by_cases hi : i < b.usize
  · rw [dite_eq_left hi] at h
    cases hr : rd b i with
    | none => rw [hr] at h; cases h
    | some x =>
      obtain ⟨r, j⟩ := x
      rw [hr] at h
      dsimp only at h
      cases ha : applyLineM room p r n with
      | error e => rw [ha] at h; cases h
      | ok p1 =>
        rw [ha] at h
        dsimp only at h
        cases hj : (j == 0) with
        | true =>
          rw [hj, ite_eq_left rfl] at h
          exact ⟨[r], .last hi hr hj, by unfold foldApp foldApp; rw [ha]; exact h⟩
        | false =>
          rw [hj, ite_eq_right Bool.false_ne_true] at h
          by_cases hij : i < j
          · rw [dite_eq_left hij] at h
            obtain ⟨rs, h1, h2⟩ := ih (b.size - j.toNat)
              (by rw [← hk]; exact Nat.sub_lt_sub_left (usizeInBounds b i hi) (USize.lt_iff_toNat_lt.mp hij))
              j p1 (n + 1) rfl h
            exact ⟨r :: rs, .line hi hr hj hij h1, by unfold foldApp; rw [ha]; exact h2⟩
          · rw [dite_eq_right hij] at h; cases h
  · rw [dite_eq_right hi] at h
    exact ⟨[], .done hi, h⟩

/-- The records read, folded, are the loop's result. -/
theorem loopM_of_reads {rd : LineReader} {room : Room} {b : ByteArray} {i : USize} {rs : List LineRec}
    (h : Reads rd b i rs) : ∀ {p : PState} {n : Nat},
      loopM rd room p b i n = foldApp (applyLineM room) p rs n := by
  induction h with
  | done hi => intro p n; rw [loopM, dite_eq_right hi]; rfl
  | @last i j r hi hr hj =>
    intro p n
    rw [loopM, dite_eq_left hi, hr]
    unfold foldApp foldApp
    dsimp only
    cases ha : applyLineM room p r n with
    | error e => rfl
    | ok p1 => dsimp only; rw [hj, ite_eq_left rfl]
  | @line i j r rs hi hr hj hij hs ih =>
    intro p n
    rw [loopM, dite_eq_left hi, hr]
    unfold foldApp
    dsimp only
    cases ha : applyLineM room p r n with
    | error e => rfl
    | ok p1 => dsimp only; rw [hj, ite_eq_right Bool.false_ne_true, dite_eq_left hij]; exact ih

/-! ## con-leche's fold over the records read -/

/-- An applier follows con-leche: what it makes of a record, con-leche makes of it. -/
def AppLinks (app : Applier) : Prop :=
  ∀ (p p' : PState) (s : StateD) (r : LineRec) (n : Nat), Rel p s → app p r n = .ok p' →
    ∃ s', applyOk s r n = some s' ∧ Rel p' s' ∧ p.st ≤ p'.st

theorem applyLineM_links (room : Room) : AppLinks (applyLineM room) :=
  fun _ _ _ _ _ hr h => applyLineM_link_of partLinks hr h

theorem foldApp_link {app : Applier} (hA : AppLinks app) : ∀ {rs : List LineRec} {p p' : PState} {s : StateD} {n : Nat},
    Rel p s → foldApp app p rs n = .ok p' → ∃ s', applyRecs s rs n = some s' ∧ Rel p' s' ∧ p.st ≤ p'.st
  | [], p, p', s, n, hr, h => by
    cases h
    exact ⟨s, rfl, hr, Store.Ext.refl _⟩
  | r :: rs, p, p', s, n, hr, h => by
    unfold foldApp at h
    cases ha : app p r n with
    | error e => rw [ha] at h; cases h
    | ok p1 =>
      rw [ha] at h
      obtain ⟨s1, h1, hr1, hle1⟩ := hA p p1 s r n hr ha
      obtain ⟨s2, h2, hr2, hle2⟩ := foldApp_link hA hr1 h
      exact ⟨s2, by unfold applyRecs; rw [h1]; exact h2, hr2, hle1.trans hle2⟩

/-- **What the parser's link needs of a line reader**: con-leche's fold over the records that the reader returns gives
the declarations of con-leche's parse of the bytes. -/
def ReaderLinks (rd : LineReader) : Prop :=
  ∀ (b : ByteArray) (rs : List LineRec) (s' : StateD), b.size < USize.size → Reads rd b 0 rs →
    applyRecs .init rs 0 = some s' → ∃ s, parseLines .init (bytes b) 0 = some s ∧ s.decls = s'.decls

/-- The records of a sound reader are the records of con-leche's parse. -/
theorem parseLines_of_reads {rd : LineReader} (hrd : ReaderSound rd) {b : ByteArray} {i : USize} {rs : List LineRec}
    (h : Reads rd b i rs) : ∀ {s s' : StateD} {n : Nat}, applyRecs s rs n = some s' →
      parseLines s (tailAt b i) n = some s' := by
  induction h with
  | done hi =>
    intro s s' n hs
    cases hs
    rw [tailAt_of_not_lt hi, parseLines]; rfl
  | @last i j r hi hr hj =>
    intro s s' n hs
    obtain ⟨hrec, hjn⟩ := hrd b i r j hr
    have hz : nextLine b i = 0 := by rw [← hjn]; exact eq_of_beq hj
    rw [parseLines_at s b i n hi, hrec, Option.bind_some]
    unfold applyRecs applyRecs at hs
    cases ha : applyOk s r n with
    | none => rw [ha] at hs; cases hs
    | some s1 => rw [ha] at hs; rw [Option.bind_some, ite_eq_left hz]; exact hs
  | @line i j r rs hi hr hj hij _ ih =>
    intro s s' n hs
    obtain ⟨hrec, hjn⟩ := hrd b i r j hr
    have hz : nextLine b i ≠ 0 := by rw [← hjn]; exact fun h0 => by rw [h0] at hj; cases hj
    rw [parseLines_at s b i n hi, hrec, Option.bind_some]
    unfold applyRecs at hs
    cases ha : applyOk s r n with
    | none => rw [ha] at hs; cases hs
    | some s1 =>
      rw [ha] at hs
      rw [Option.bind_some, ite_eq_right hz, ← hjn]
      exact ih hs

/-- **A sound reader has the link's property.** -/
theorem readerLinks_of_sound {rd : LineReader} (hrd : ReaderSound rd) : ReaderLinks rd := by
  intro b rs s' hsz h hs
  have h1 := parseLines_of_reads hrd h hs
  rw [tailAt_zero_of_size_lt hsz, ← bytes_eq_of_size_lt hsz] at h1
  exact ⟨s', h1, rfl⟩

/-! ## The parser's link at such a reader -/

/-- **The parser's link**: if the working model parses the stream `b` onto a well-formed store with a reader that has
`ReaderLinks`, then con-leche parses `b`, the store stays well formed and only grows, and the records decode on the final
store to con-leche's declarations, in order. -/
theorem parseStream_link_bytes_recs {rd : LineReader} (hrd : ReaderLinks rd) {room : Room} {st st' : Store}
    {b : ByteArray} {ds : Array DeclH} (hwf : st.WF) (h : parseStream rd room st b = .ok (st', ds)) :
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
      dsimp only at h
      cases hl : loopM rd room p₀ b 0 0 with
      | error e => rw [hl] at h; cases h
      | ok p =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hr₀, hle₀⟩ := startLink st p₀ hwf hs0
        obtain ⟨rs, h1, h2⟩ := reads_of_loopM hl
        obtain ⟨s', hs', hr', hle'⟩ := foldApp_link (applyLineM_links room) hr₀ h2
        obtain ⟨s, hs, hd⟩ := hrd b rs s' hsz h1 hs'
        have ho := parseBytes_toOption b hsz
        rw [hs] at ho
        have hdecls := hr'.decls
        rw [← hd] at hdecls
        refine ⟨hr'.wf, hle₀.trans hle', ParseResultD.ofState s, ?_, hdecls⟩
        cases hp : parseBytes b with
        | error e => rw [hp] at ho; cases ho
        | ok r => rw [hp] at ho; exact congrArg Except.ok (Option.some.inj ho)
  · rw [ite_eq_right hsz] at h
    cases h

/-- The same for con-leche's parse of the stream as one chunk. -/
theorem parseStream_link_recs {rd : LineReader} (hrd : ReaderLinks rd) {room : Room} {st st' : Store}
    {b : ByteArray} {ds : Array DeclH} (hwf : st.WF) (h : parseStream rd room st b = .ok (st', ds)) :
    st'.WF ∧ st ≤ st' ∧
      ∃ r, Frontend.parseChunks [b] = .ok r ∧ ds.toList.mapM st'.decD = some r.decls.toList := by
  obtain ⟨hwf', hle, r, hb, hd⟩ := parseStream_link_bytes_recs hrd hwf h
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
  | error e => rw [hp] at ho; cases ho
  | ok r' => rw [hp] at ho; exact congrArg Except.ok (Option.some.inj ho)

/-! ## The renumbering reader -/

/-- The record of the line at a position by con-leche's specification, and where the next line starts. -/
def rdLine : LineReader := fun b i => (lineRecord (lineRest b i)).map (·, nextLine b i)

theorem rdLine_sound : ReaderSound rdLine := by
  intro b i r j h
  unfold rdLine at h
  cases hl : lineRecord (lineRest b i) with
  | none => rw [hl] at h; cases h
  | some r' => rw [hl] at h; cases h; exact ⟨rfl, rfl⟩

/-- The renumbering at the position `i`, from the renumbering `m` at the position `j`: every line between the two is
read and renumbered. At most `k` positions are visited. -/
def renTo (b : ByteArray) (i : USize) : Nat → USize → RenMap → Option RenMap
  | 0, _, _ => none
  | k + 1, j, m =>
    if j = i then some m
    else
      match rdLine b j with
      | none => none
      | some (r, j') =>
        match renLine m r with
        | none => none
        | some (_, m') => renTo b i k j' m'

def rdRen : LineReader := fun b i =>
  match renTo b i (b.size + 1) 0 .start with
  | none => none
  | some m =>
    match rdLine b i with
    | none => none
    | some (r, j) => (renLine m r).map fun x => (x.1, j)

/-- The walk from the buffer's start reaches the position `j` with the renumbering `m` after `k` lines. -/
def Reached (b : ByteArray) (k : Nat) (j : USize) (m : RenMap) : Prop :=
  k ≤ j.toNat ∧ ∀ (i : USize), j ≤ i → ∀ F, renTo b i (F + k) 0 .start = renTo b i F j m

theorem Reached.start (b : ByteArray) : Reached b 0 0 .start :=
  ⟨Nat.zero_le _, fun _ _ _ => rfl⟩

theorem Reached.at_self {b : ByteArray} {k : Nat} {j : USize} {m : RenMap} (h : Reached b k j m) (hj : j < b.usize) :
    renTo b j (b.size + 1) 0 .start = some m := by
  have h1 : k ≤ b.size := Nat.le_of_lt (Nat.lt_of_le_of_lt h.1 (usizeInBounds b j hj))
  have h2 := h.2 j (USize.le_refl j) (b.size - k + 1)
  rw [show b.size - k + 1 + k = b.size + 1 by omega] at h2
  rw [h2]
  unfold renTo
  rw [ite_eq_left rfl]

theorem rdRen_at {b : ByteArray} {k : Nat} {j : USize} {m : RenMap} (h : Reached b k j m) (hj : j < b.usize) :
    rdRen b j =
      match rdLine b j with
      | none => none
      | some (r, j') => (renLine m r).map fun x => (x.1, j') := by
  unfold rdRen
  rw [h.at_self hj]

theorem Reached.next {b : ByteArray} {k : Nat} {j j' : USize} {m m' : RenMap} {r r' : LineRec} (h : Reached b k j m)
    (hr : rdLine b j = some (r, j')) (hm : renLine m r = some (r', m')) (hjj : j < j') : Reached b (k + 1) j' m' := by
  have hlt := USize.lt_iff_toNat_lt.mp hjj
  refine ⟨by have := h.1; omega, fun i hi F => ?_⟩
  have hle := USize.le_iff_toNat_le.mp hi
  have hne : j ≠ i := fun e => by subst e; omega
  have h1 := h.2 i (USize.le_iff_toNat_le.mpr (by omega)) (F + 1)
  rw [show F + (k + 1) = F + 1 + k by omega, h1]
  conv => lhs; unfold renTo
  rw [ite_eq_right hne, hr]
  dsimp only
  rw [hm]

/-- **What the renumbering reader reads is the renumbered list of the stream's records.** -/
theorem reads_of_rdRen {b : ByteArray} {j : USize} {rs' : List LineRec} (h : Reads rdRen b j rs') :
    ∀ {k : Nat} {m : RenMap}, Reached b k j m →
      ∃ rs m', Reads rdLine b j rs ∧ renLines m rs = some (rs', m') := by
  induction h with
  | done hi => intro k m _; exact ⟨[], m, .done hi, rfl⟩
  | @last i j r hi hr hj =>
    intro k m hk
    rw [rdRen_at hk hi] at hr
    cases hl : rdLine b i with
    | none => rw [hl] at hr; cases hr
    | some x =>
      obtain ⟨r0, j0⟩ := x
      rw [hl] at hr
      dsimp only at hr
      cases hm : renLine m r0 with
      | none => rw [hm] at hr; cases hr
      | some y =>
        obtain ⟨r1, m1⟩ := y
        rw [hm] at hr
        cases hr
        exact ⟨[r0], m1, .last hi hl hj, by unfold renLines renLines; rw [hm]; rfl⟩
  | @line i j r rs hi hr hj hij _ ih =>
    intro k m hk
    rw [rdRen_at hk hi] at hr
    cases hl : rdLine b i with
    | none => rw [hl] at hr; cases hr
    | some x =>
      obtain ⟨r0, j0⟩ := x
      rw [hl] at hr
      dsimp only at hr
      cases hm : renLine m r0 with
      | none => rw [hm] at hr; cases hr
      | some y =>
        obtain ⟨r1, m1⟩ := y
        rw [hm] at hr
        cases hr
        obtain ⟨rs0, m2, h1, h2⟩ := ih (hk.next hl hm hij)
        exact ⟨r0 :: rs0, m2, .line hi hl hj hij h1, by unfold renLines; rw [hm]; dsimp only; rw [h2]; rfl⟩

/-- The converse: a renumbered list of the stream's records is what the renumbering reader reads. -/
theorem rdRen_reads {b : ByteArray} {j : USize} {rs : List LineRec} (h : Reads rdLine b j rs) :
    ∀ {k : Nat} {m m' : RenMap} {rs' : List LineRec}, Reached b k j m → renLines m rs = some (rs', m') →
      Reads rdRen b j rs' := by
  induction h with
  | done hi => intro k m m' rs' _ h; cases h; exact .done hi
  | @last i j r hi hr hj =>
    intro k m m' rs' hk h
    unfold renLines at h
    cases hm : renLine m r with
    | none => rw [hm] at h; cases h
    | some y =>
      obtain ⟨r1, m1⟩ := y
      rw [hm] at h
      cases h
      exact .last hi (by rw [rdRen_at hk hi, hr]; dsimp only; rw [hm]; rfl) hj
  | @line i j r rs hi hr hj hij _ ih =>
    intro k m m' rs' hk h
    unfold renLines at h
    cases hm : renLine m r with
    | none => rw [hm] at h; cases h
    | some y =>
      obtain ⟨r1, m1⟩ := y
      rw [hm] at h
      dsimp only at h
      cases h2 : renLines m1 rs with
      | none => rw [h2] at h; cases h
      | some z =>
        obtain ⟨rs1, m2⟩ := z
        rw [h2] at h
        cases h
        exact .line hi (by rw [rdRen_at hk hi, hr]; dsimp only; rw [hm]; rfl) hj hij (ih (hk.next hr hm hij) h2)

/-- **The renumbering reader has the link's property.** -/
theorem rdRen_links : ReaderLinks rdRen := by
  intro b rs' s' hsz h hs'
  obtain ⟨rs, m', h1, h2⟩ := reads_of_rdRen h (Reached.start b)
  obtain ⟨s, h3, h4⟩ := applyRecs_of_ren StRel.start h2 hs'
  obtain ⟨s1, h5, h6⟩ := readerLinks_of_sound rdLine_sound b rs s hsz h1 h3
  exact ⟨s1, h5, h6.trans h4.decls⟩

/-- **THE PARSER'S LINK AT THE RENUMBERING READER.** If the working model parses the stream `b` with its ids renumbered,
con-leche parses `b` itself, and the records decode to con-leche's declarations, in order. -/
theorem parseStream_link_ren {room : Room} {st st' : Store} {b : ByteArray} {ds : Array DeclH} (hwf : st.WF)
    (h : parseStream rdRen room st b = .ok (st', ds)) :
    st'.WF ∧ st ≤ st' ∧
      ∃ r, Frontend.parseChunks [b] = .ok r ∧ ds.toList.mapM st'.decD = some r.decls.toList :=
  parseStream_link_recs rdRen_links hwf h

end ConLecheX86.Link.Renum
