import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Flush.Interns2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.Model.Store

inductive InternsMkF2 : Store → Store → Prop
  | refl (st : Store) : InternsMkF2 st st
  | step {st st₁ st₂ : Store} {v : Node} {h : Handle} :
      st.intern2 v = some (h, st₁) → InternsMkF2 st₁ st₂ → InternsMkF2 st st₂
  | stepC {st st₁ st₂ : Store} {v : Node} {h : Handle} :
      st.internC2 v = some (h, st₁) → InternsMkF2 st₁ st₂ → InternsMkF2 st st₂

theorem InternsMkF2.one {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    InternsMkF2 st st' :=
  .step hi (.refl _)

theorem InternsMkF2.oneC {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    InternsMkF2 st st' :=
  .stepC hi (.refl _)

theorem InternsMkF2.trans {a b c : Store} (h₁ : InternsMkF2 a b) (h₂ : InternsMkF2 b c) : InternsMkF2 a c := by
  induction h₁ with
  | refl => exact h₂
  | step hi _ ih => exact .step hi (ih h₂)
  | stepC hi _ ih => exact .stepC hi (ih h₂)

/-- A property kept by every `intern2` and every `internC2` is kept along the chain. -/
theorem InternsMkF2.kept {I : Store → Prop}
    (hI : ∀ {st st' : Store} {v : Node} {h : Handle}, I st → st.intern2 v = some (h, st') → I st')
    (hC : ∀ {st st' : Store} {v : Node} {h : Handle}, I st → st.internC2 v = some (h, st') → I st')
    {a b : Store} (hab : InternsMkF2 a b) (ha : I a) : I b := by
  induction hab with
  | refl => exact ha
  | step hi _ ih => exact ih (hI ha hi)
  | stepC hi _ ih => exact ih (hC ha hi)

/-- `intern2` keeps the capacity. -/
theorem intern2_cap_eqMkF2 {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.cap = st.cap := by
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · rfl

/-- `internC2` keeps the capacity. -/
theorem internC2_cap_eqMkF2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.cap = st.cap := by
  rcases internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · rfl
  · rfl

/-- **The chain keeps the capacity.** -/
theorem InternsMkF2.cap_eq {a b : Store} (hab : InternsMkF2 a b) : b.cap = a.cap :=
  hab.kept (I := fun st => st.cap = a.cap) (fun hc hi => (intern2_cap_eqMkF2 hi).trans hc)
    (fun hc hi => (internC2_cap_eqMkF2 hi).trans hc) rfl

theorem InternsMkF2.tiled {st st' : Store} (hl : InternsMkF2 st st') (hb : st.NodesBelow2)
    (hT : st.TiledS2 st.top) : st'.TiledS2 st'.top ∧ st'.NodesBelow2 :=
  have h := InternsMkF2.kept (I := fun s => s.NodesBelow2 ∧ s.TiledS2 s.top)
    (fun hI hi => ⟨hI.1.intern2 hi, TiledS2.of_intern2_below hI.1 hi hI.2⟩)
    (fun hI hi => ⟨hI.1.internC2 hi, TiledS2.of_internC2_below hI.1 hi hI.2⟩) hl ⟨hb, hT⟩
  ⟨h.2, h.1⟩

/-- **From the empty store of the second form**: tiled to its top. -/
theorem InternsMkF2.tiled_of_empty2 {cap : Nat} {st' : Store} (hl : (Store.empty2 cap).InternsMkF2 st') :
    st'.TiledS2 st'.top :=
  (hl.tiled (nodesBelow2_empty2 cap) (tiledS2_empty2 cap)).1

end ConLecheX86.Model.Store

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Model.Arms

/-- One maker step: an `intern2` or an `internC2` (whichever the hypothesis is, up to the makers' unfolding). -/
syntax "mk1F2 " term : tactic
macro_rules
  | `(tactic| mk1F2 $h) =>
    `(tactic| first | exact Store.InternsMkF2.one $h | exact Store.InternsMkF2.oneC $h)

/-! ## The table run: every step is one maker step or leaves the store -/

theorem stepH_internsMkF2 {strs : List UInt8} {r r' : BiSt} {s : BiStep} (hm : stepHMkF2 strs r s = some r') :
    Store.InternsMkF2 r.st r'.st := by
  obtain ⟨op, dst, a, b⟩ := s
  unfold stepHMkF2 at hm
  dsimp only at hm
  split at hm
  · cases hm
  split at hm
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨x, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    by_cases hab : a + b ≤ cBIH
    · simp only [hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hm
      obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
      mk1F2 hmk
    · simp [hab] at hm
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
    obtain ⟨_, -, rfl⟩ := hm
    exact .refl _
  ·
    cases hm
    exact .refl _
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨_, -, hm⟩ := hm
    split at hm
    · cases hm
      exact .refl _
    · cases hm
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    mk1F2 hmk
  ·
    cases hm

theorem runSteps_internsMkF2 {strs : List UInt8} :
    ∀ {ws : List Nat} {r r' : BiSt}, runStepsF2 strs ws r = some r' → Store.InternsMkF2 r.st r'.st := by
  intro ws
  induction ws with
  | nil =>
    intro r r' hm
    have hm' : some r = some r' := hm
    cases hm'
    exact .refl _
  | cons w ws ih =>
    intro r r' hm
    have hr : runStepsF2 strs (w :: ws) r = (stepHMkF2 strs r (decStep w)) >>= runStepsF2 strs ws := rfl
    rw [hr] at hm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨r1, hm1, hm2⟩ := hm
    exact (stepH_internsMkF2 hm1).trans (ih hm2)

theorem biInitT_internsMkF2 {st st' : Store} {o : BiOut} (h : biInitTF2 st = some (o, st')) :
    Store.InternsMkF2 st st' := by
  unfold biInitTF2 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨r, hr, wk, -, -, rfl⟩ := h
  exact runSteps_internsMkF2 (r := ⟨st, emptyH, []⟩) hr

/-! ## The parse: every line is maker steps or leaves the store -/

namespace Parse

open ConLeche.Frontend ConLecheX86.Model.Parse Entries

theorem nameEntry_internsMkF2 {p p' : PState} {i : Nat} {r : NameRec} (he : nameEntryMkF2 p i r = .ok p') :
    Store.InternsMkF2 p.st p'.st := by
  cases r with
  | str pre x =>
    simp only [nameEntryMkF2, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, ⟨_, st₂⟩, h2, rfl⟩ := he
    apply Store.InternsMkF2.trans
    · mk1F2 h1
    · mk1F2 h2
  | num pre k =>
    simp only [nameEntryMkF2, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    mk1F2 h1

theorem levelEntry_internsMkF2 {p p' : PState} {i : Nat} {r : LevelRec} (he : levelEntryF2 p i r = .ok p') :
    Store.InternsMkF2 p.st p'.st := by
  cases r with
  | succ u =>
    simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    mk1F2 h1
  | max u v =>
    simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    mk1F2 h1
  | imax u v =>
    simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    mk1F2 h1
  | param n =>
    simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    mk1F2 h1

theorem exprNode_internsMkF2 {p : PState} {r : ExprRec} {h : Handle} {st₁ : Store}
    (he : exprNodeMkF2 p r = .ok (h, st₁)) : Store.InternsMkF2 p.st st₁ := by
  cases r with
  | bvar k =>
    simp only [exprNodeMkF2, liftO_eq_ok] at he
    mk1F2 he
  | sort u =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, h1⟩ := he
    mk1F2 h1
  | const n us =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁'⟩, h1, h2⟩ := he
    apply Store.InternsMkF2.trans
    · mk1F2 h1
    · mk1F2 h2
  | app f a =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    mk1F2 h1
  | lam nm bi ty bd =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    mk1F2 h1
  | forallE nm bi ty bd =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    mk1F2 h1
  | letE nm ty vl bd nd =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, _, _, h1⟩ := he
    mk1F2 h1
  | proj tn ix sx =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    mk1F2 h1
  | natVal n =>
    simp only [exprNodeMkF2, liftO_eq_ok] at he
    mk1F2 he
  | strVal x =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨_, st₁'⟩, h1, h2⟩ := he
    apply Store.InternsMkF2.trans
    · mk1F2 h1
    · mk1F2 h2
  | byteArrayVal b =>
    simp only [exprNodeMkF2, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨_, st₁'⟩, h1, h2⟩ := he
    apply Store.InternsMkF2.trans
    · mk1F2 h1
    · mk1F2 h2

theorem exprEntry_internsMkF2 {p p' : PState} {i : Nat} {r : ExprRec} (he : exprEntryF2 p i r = .ok p') :
    Store.InternsMkF2 p.st p'.st := by
  simp only [exprEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok] at he
  obtain ⟨_, _, ⟨_, st₁⟩, hn, rfl⟩ := he
  exact exprNode_internsMkF2 hn

theorem applyLineM_internsMkF2 {room : Room} {p p' : PState} {r : LineRec} {n : Nat}
    (h : applyLineMF2 room p r n = .ok p') : Store.InternsMkF2 p.st p'.st := by
  unfold applyLineMF2 at h
  by_cases hpl : r.placed (n == 0) = true
  · rw [ite_eq_left hpl] at h
    cases r with
    | header => cases h; exact .refl _
    | name i x => exact nameEntry_internsMkF2 h
    | level i x => exact levelEntry_internsMkF2 h
    | expr i x => exact exprEntry_internsMkF2 h
    | decl d =>
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · try simp only at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact .refl _
        · cases h
  · rw [ite_eq_right hpl] at h
    cases h

theorem loopM_internsMkF2_lt {rd : LineReader} {room : Room} {b : ByteArray} :
    ∀ (k : Nat) {p p' : PState} {i : USize} {n : Nat}, b.size - i.toNat < k →
      loopMF2 rd room p b i n = .ok p' → Store.InternsMkF2 p.st p'.st := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro p p' i n hk h
    rw [loopMF2] at h
    by_cases hi : i < b.usize
    · rw [dite_eq_left hi] at h
      cases hrd : rd b i with
      | none => rw [hrd] at h; cases h
      | some rj =>
        obtain ⟨r, j⟩ := rj
        rw [hrd] at h
        cases happ : applyLineMF2 room p r n with
        | error e => simp only [happ] at h; cases h
        | ok p₁ =>
          simp only [happ] at h
          by_cases hj0 : (j == 0) = true
          · simp only [hj0, ↓reduceIte] at h
            cases h
            exact applyLineM_internsMkF2 happ
          · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hij : i < j
            · rw [dite_eq_left hij] at h
              have hlt := usizeInBounds b i hi
              have hij' := USize.lt_iff_toNat_lt.mp hij
              exact (applyLineM_internsMkF2 happ).trans (ih (by omega) h)
            · rw [dite_eq_right hij] at h
              cases h
    · rw [dite_eq_right hi] at h
      cases h
      exact .refl _

theorem loopM_internsMkF2 {rd : LineReader} {room : Room} {p p' : PState} {b : ByteArray} {i : USize}
    {n : Nat} (h : loopMF2 rd room p b i n = .ok p') : Store.InternsMkF2 p.st p'.st :=
  loopM_internsMkF2_lt (b.size - i.toNat + 1) (Nat.lt_succ_self _) h

theorem startM_internsMkF2 {st : Store} {p : PState} (hs : startMF2 st = .ok p) : Store.InternsMkF2 st p.st := by
  simp only [startMF2, ebind_eq_ok, epure_eq_ok, liftO_eq_ok] at hs
  obtain ⟨⟨_, st₁⟩, h1, ⟨_, st₂⟩, h2, rfl⟩ := hs
  apply Store.InternsMkF2.trans
  · mk1F2 h1
  · mk1F2 h2

theorem parseStream_internsMkF2 {rd : LineReader} {room : Room} {st st' : Store} {b : ByteArray}
    {ds : Array DeclH} (h : parseStreamF2 rd room st b = .ok (st', ds)) : Store.InternsMkF2 st st' := by
  unfold parseStreamF2 at h
  by_cases hsz : b.size < USize.size
  · rw [ite_eq_left hsz] at h
    simp only [bind, Except.bind] at h
    cases hs0 : startMF2 st with
    | error e => rw [hs0] at h; cases h
    | ok p₀ =>
      rw [hs0] at h
      simp only at h
      cases hl : loopMF2 rd room p₀ b 0 0 with
      | error e => rw [hl] at h; cases h
      | ok p =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (startM_internsMkF2 hs0).trans (loopM_internsMkF2 hl)
  · rw [ite_eq_right hsz] at h
    cases h

end Parse

/-! ## The front -/

theorem frontH_internsMkF2 {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hInitS : ∀ n st, C.store (init n st) = st) {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ, ds)) :
    Store.InternsMkF2 (Store.empty2 cap) (C.store σ.core) := by
  unfold frontHF2 at h
  split at h
  · exact nomatch h
  next o st1 hb =>
  split at h
  · exact nomatch h
  next st2 pre hp1 =>
  split at h
  · exact nomatch h
  next st3 ds3 hp2 =>
  split at h
  · exact nomatch h
  next ds' hpr =>
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  show Store.InternsMkF2 (Store.empty2 cap) (C.store (init b.size st3))
  rw [hInitS]
  exact (biInitT_internsMkF2 hb).trans
    ((Parse.parseStream_internsMkF2 hp1).trans (Parse.parseStream_internsMkF2 hp2))

theorem frontH_tiledS2F2 {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hInitS : ∀ n st, C.store (init n st) = st) {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ, ds)) :
    (C.store σ.core).TiledS2 (C.store σ.core).top :=
  (frontH_internsMkF2 hInitS h).tiled_of_empty2

/-- **The front's store has the model's capacity** (the users' `front_cap` / `front_capAt`). -/
theorem frontH_capMkF2 {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hInitS : ∀ n st, C.store (init n st) = st) {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ, ds)) :
    (C.store σ.core).cap = cap :=
  (frontH_internsMkF2 hInitS h).cap_eq

end ConLecheX86.Link
