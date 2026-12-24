module

public import ConLecheX86.M4a.Front
public import ConLecheX86.M5.Grows
public import ConLecheX86.M2.FlushTiles

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Model.Arms

/-! ## Chains of interns -/

end ConLecheX86.Link

namespace ConLecheX86.Model.Store

/-- `b` is reached from `a` by a chain of `intern`s. -/
inductive Interns : Store → Store → Prop
  | refl (st : Store) : Interns st st
  | step {st st₁ st₂ : Store} {v : Node} {h : Handle} :
      st.intern v = some (h, st₁) → Interns st₁ st₂ → Interns st st₂

end ConLecheX86.Model.Store

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Model.Arms

theorem _root_.ConLecheX86.Model.Store.Interns.one {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    Store.Interns st st' :=
  .step hi (.refl _)

theorem _root_.ConLecheX86.Model.Store.Interns.trans {a b c : Store} (h₁ : Store.Interns a b) (h₂ : Store.Interns b c) :
    Store.Interns a c := by
  induction h₁ with
  | refl => exact h₂
  | step hi _ ih => exact .step hi (ih h₂)

/-- A property kept by every `intern` is kept along a chain of interns. -/
theorem _root_.ConLecheX86.Model.Store.Interns.kept {I : Store → Prop}
    (hI : ∀ {st st' : Store} {v : Node} {h : Handle}, I st → st.intern v = some (h, st') → I st')
    {a b : Store} (hab : Store.Interns a b) (ha : I a) : I b := by
  induction hab with
  | refl => exact ha
  | step hi _ ih => exact ih (hI ha hi)

/-! ## `Packed` along interns, without `WF` -/

/-- Every node of `st` sits below its top. -/
def _root_.ConLecheX86.Model.Store.NodesBelow (st : Store) : Prop :=
  ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → g < st.top

theorem _root_.ConLecheX86.Model.Store.WF.nodesBelow {st : Store} (hwf : st.WF) : st.NodesBelow :=
  fun _ _ he => hwf.lt_top he

theorem nodesBelow_empty (cap : Nat) : (Store.empty cap).NodesBelow := by
  intro g ent he
  simp [Store.empty] at he

/-- `intern` keeps the nodes below the top, with no premise. -/
theorem intern_nodesBelow {st st' : Store} {v : Node} {h : Handle} (hb : st.NodesBelow)
    (hi : st.intern v = some (h, st')) : st'.NodesBelow := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hb
  · intro g ent he
    have hw := Node.words_pos v
    show g < st.top + v.words
    rw [addNode_nodes] at he
    by_cases hg : st.top = g
    · homega
    · rw [ite_eq_right hg] at he
      have := hb g ent he
      homega

/-- `intern` keeps `Packed` when the nodes are below the top. -/
theorem intern_packed_below {st st' : Store} {v : Node} {h : Handle} (hb : st.NodesBelow) (hp : st.Packed)
    (hi : st.intern v = some (h, st')) : st'.Packed := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hp
  · have hx : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → (addNode st v).nodes[g]? = some ent := by
      intro g ent he
      rw [addNode_nodes, ite_eq_right (Nat.ne_of_gt (hb g ent he)), he]
    have h1 : (addNode st v).Tiles 1 st.top := tiles_mono hx hp
    have h2 : (addNode st v).nodes[st.top]? = some ⟨v, hdrOf st v⟩ := by
      rw [addNode_nodes, ite_eq_left rfl]
    exact tiles_snoc h1 h2

/-- **A chain of interns from a packed store whose nodes are below its top ends packed.** -/
theorem _root_.ConLecheX86.Model.Store.Interns.packed {a b : Store} (hab : Store.Interns a b) (hb : a.NodesBelow) (hp : a.Packed) :
    b.Packed :=
  (hab.kept (I := fun st => st.NodesBelow ∧ st.Packed)
    (fun ⟨hb, hp⟩ hi => ⟨intern_nodesBelow hb hi, intern_packed_below hb hp hi⟩) ⟨hb, hp⟩).2

/-! ## The table run: every step is one intern or leaves the store -/

/-- **One step of the table run** changes the store by at most one `intern`. -/
theorem stepH_interns {strs : List UInt8} {r r' : BiSt} {s : BiStep} (hm : stepH strs r s = some r') :
    Store.Interns r.st r'.st := by
  obtain ⟨op, dst, a, b⟩ := s
  unfold stepH at hm
  dsimp only at hm
  split at hm
  · cases hm
  split at hm
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨x, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    by_cases hab : a + b ≤ cBIH
    · simp only [hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hm
      obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
      exact Store.Interns.one hmk
    · simp [hab] at hm
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one (v := .e _) (mkFVar_ok hmk).2
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, _, -, ⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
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
    exact Store.Interns.one hmk
  ·
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    exact Store.Interns.one hmk
  ·
    cases hm

/-- **The table run** changes the store by interns only. -/
theorem runSteps_interns {strs : List UInt8} :
    ∀ {ws : List Nat} {r r' : BiSt}, runSteps strs ws r = some r' → Store.Interns r.st r'.st := by
  intro ws
  induction ws with
  | nil =>
    intro r r' hm
    simp only [runSteps, Option.some.injEq] at hm
    subst hm
    exact .refl _
  | cons w ws ih =>
    intro r r' hm
    simp only [runSteps, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨r1, hm1, hm2⟩ := hm
    exact (stepH_interns hm1).trans (ih hm2)

/-- **`bi_init`'s model** changes the store by interns only. -/
theorem biInitT_interns {st st' : Store} {o : BiOut} (h : biInitT st = some (o, st')) :
    Store.Interns st st' := by
  unfold biInitT at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨r, hr, wk, -, -, rfl⟩ := h
  exact runSteps_interns (r := ⟨st, emptyH, []⟩) hr

/-! ## The parse: every line is interns or leaves the store -/

namespace Parse

open ConLeche.Frontend ConLecheX86.Model.Parse Entries

theorem nameEntry_interns {p p' : PState} {i : Nat} {r : NameRec} (he : nameEntry p i r = .ok p') :
    Store.Interns p.st p'.st := by
  cases r with
  | str pre x =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, ⟨_, st₂⟩, h2, rfl⟩ := he
    exact (Store.Interns.one h1).trans (Store.Interns.one h2)
  | num pre k =>
    simp only [nameEntry, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    exact Store.Interns.one h1

theorem levelEntry_interns {p p' : PState} {i : Nat} {r : LevelRec} (he : levelEntry p i r = .ok p') :
    Store.Interns p.st p'.st := by
  cases r with
  | succ u =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    exact Store.Interns.one h1
  | max u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    exact Store.Interns.one h1
  | imax u v =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    exact Store.Interns.one h1
  | param n =>
    simp only [levelEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁⟩, h1, rfl⟩ := he
    exact Store.Interns.one h1

theorem exprNode_interns {p : PState} {r : ExprRec} {h : Handle} {st₁ : Store}
    (he : exprNode p r = .ok (h, st₁)) : Store.Interns p.st st₁ := by
  cases r with
  | bvar k =>
    simp only [exprNode, liftO_eq_ok] at he
    exact Store.Interns.one he
  | sort u =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, h1⟩ := he
    exact Store.Interns.one h1
  | const n us =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, ⟨_, st₁'⟩, h1, h2⟩ := he
    exact (Store.Interns.one h1).trans (Store.Interns.one h2)
  | app f a =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    exact Store.Interns.one h1
  | lam nm bi ty bd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    exact Store.Interns.one h1
  | forallE nm bi ty bd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    exact Store.Interns.one h1
  | letE nm ty vl bd nd =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, _, _, h1⟩ := he
    exact Store.Interns.one h1
  | proj tn ix sx =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨_, _, _, _, h1⟩ := he
    exact Store.Interns.one h1
  | natVal n =>
    simp only [exprNode, liftO_eq_ok] at he
    exact Store.Interns.one he
  | strVal x =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨_, st₁'⟩, h1, h2⟩ := he
    exact (Store.Interns.one h1).trans (Store.Interns.one h2)
  | byteArrayVal b =>
    simp only [exprNode, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨_, st₁'⟩, h1, h2⟩ := he
    exact (Store.Interns.one h1).trans (Store.Interns.one h2)

theorem exprEntry_interns {p p' : PState} {i : Nat} {r : ExprRec} (he : exprEntry p i r = .ok p') :
    Store.Interns p.st p'.st := by
  simp only [exprEntry, ebind_eq_ok, epure_eq_ok, nextId_eq_ok] at he
  obtain ⟨_, _, ⟨_, st₁⟩, hn, rfl⟩ := he
  exact exprNode_interns hn

theorem applyLineM_interns {room : Room} {p p' : PState} {r : LineRec} {n : Nat}
    (h : applyLineM room p r n = .ok p') : Store.Interns p.st p'.st := by
  unfold applyLineM at h
  by_cases hpl : r.placed (n == 0) = true
  · rw [ite_eq_left hpl] at h
    cases r with
    | header => cases h; exact .refl _
    | name i x => exact nameEntry_interns h
    | level i x => exact levelEntry_interns h
    | expr i x => exact exprEntry_interns h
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
          exact .refl _
        · rw [ite_eq_right hroom] at h
          cases h
  · rw [ite_eq_right hpl] at h
    cases h

theorem loopM_interns {rd : LineReader} {room : Room} {p p' : PState} {b : ByteArray} {i : USize}
    {n : Nat} (h : loopM rd room p b i n = .ok p') : Store.Interns p.st p'.st := by
  induction p, i, n using loopM.induct (rd := rd) (room := room) (b := b) with
  | case1 p i n hi hrdn =>
    rw [loopM, dite_eq_left hi, hrdn] at h; cases h
  | case2 p i n hi r j hrdj e happ =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ] at h; cases h
  | case3 p i n hi r j hrdj p₁ happ hj0 =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, ↓reduceIte] at h
    cases h
    exact applyLineM_interns happ
  | case4 p i n hi r j hrdj p₁ happ hj0 hij ih =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, dite_eq_left hij] at h
    exact (applyLineM_interns happ).trans (ih h)
  | case5 p i n hi r j hrdj p₁ happ hj0 hij =>
    rw [loopM, dite_eq_left hi, hrdj] at h; simp only [happ, hj0, dite_eq_right hij] at h
    cases h
  | case6 p i n hi =>
    rw [loopM, dite_eq_right hi] at h
    cases h
    exact .refl _

theorem startM_interns {st : Store} {p : PState} (hs : startM st = .ok p) : Store.Interns st p.st := by
  simp only [startM, ebind_eq_ok, epure_eq_ok, liftO_eq_ok] at hs
  obtain ⟨⟨_, st₁⟩, h1, ⟨_, st₂⟩, h2, rfl⟩ := hs
  exact (Store.Interns.one h1).trans (Store.Interns.one h2)

/-- **The parse of one stream** changes the store by interns only (no `WF`, no reader soundness needed). -/
theorem parseStream_interns {rd : LineReader} {room : Room} {st st' : Store} {b : ByteArray}
    {ds : Array DeclH} (h : parseStream rd room st b = .ok (st', ds)) : Store.Interns st st' := by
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
        exact (startM_interns hs0).trans (loopM_interns hl)
  · rw [ite_eq_right hsz] at h
    cases h

end Parse

/-! ## The front -/

/-- **Every store step of the front is an intern**: the store the front hands to the core is reached from the
empty store by interns only (the table run, the prelude's parse, the input's parse; the preparation reads the
store and does not change it). -/
theorem frontH_interns {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hInitS : ∀ n st, C.store (init n st) = st) {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontH C rd room cap preB prep init b pb = .ok (σ, ds)) :
    Store.Interns (Store.empty cap) (C.store σ.core) := by
  unfold frontH at h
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
  show Store.Interns (Store.empty cap) (C.store (init b.size st3))
  rw [hInitS]
  exact (biInitT_interns hb).trans
    ((Parse.parseStream_interns hp1).trans (Parse.parseStream_interns hp2))

/-- **THE STORE THE FRONT HANDS OVER IS PACKED**: its nodes lie end to end from handle 1 to its top. -/
theorem frontH_packed {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hInitS : ∀ n st, C.store (init n st) = st) {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontH C rd room cap preB prep init b pb = .ok (σ, ds)) :
    (C.store σ.core).Packed :=
  (frontH_interns hInitS h).packed (nodesBelow_empty cap) (empty_packed cap)

theorem frontH_tiledTo {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hInitS : ∀ n st, C.store (init n st) = st) {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontH C rd room cap preB prep init b pb = .ok (σ, ds)) :
    (C.store σ.core).TiledTo (C.store σ.core).top :=
  Kept.TiledTo.of_packed (frontH_packed hInitS h)

end ConLecheX86.Link
