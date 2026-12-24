module

public import ConLecheX86.F2.Models.Head.Safe
public import ConLecheX86.F2.Models.Head.AskOut
public import ConLecheX86.F2.Models.Head.Slots
public import ConLecheX86.F2.Models.Head.ForceLink
public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3a.RedLink
public import ConLecheX86.M4a.WalksLink
public import ConLecheX86.M1.Link
public import ConLecheX86.M3a.LevelInstLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- Under `WF` a node decodes. -/
theorem decodeE_isSome {st : Store} (hwf : st.WF) {t : Handle} (hv : (st.viewE? t).isSome) : (st.decodeE t).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  exact hwf.decodes_node (node?_of_viewE hv)

/-! ## Slots, one by one -/

section Slots

variable (fe : EnvV) (st : Store) (A : Area)

/-- The slot stands for something. -/
def Sl (lo bt hi i : Nat) : Prop := ∃ X, SlotR GdS (LvS fe) st A lo bt hi i X

/-- **A head**: the term `t`, its levels still to come from `L`, its variables' slots below the top `e`. -/
structure Hd (lo bt hi : Nat) (L t : Handle) (e : Nat) : Prop where
  dec : ∃ T T', st.decodeE t = some T ∧ LvS fe st L T T'
  sat : st.lbr t < satLbr
  top : st.lbr t = 0 ∨ lo + st.lbr t ≤ e
  sl : ∀ j, j < st.lbr t → Sl fe st A lo bt hi (e - 1 - j)

/-- **The arguments** from the slot `a` to the slot `sb`. -/
structure As (lo bt hi sb a : Nat) : Prop where
  le : a ≤ sb
  sl : ∀ i, a ≤ i → i < sb → Sl fe st A lo bt hi i

end Slots

section

variable {fe : EnvV} {st : Store} {A : Area} {lo bt hi : Nat}

theorem Sl.lt {i : Nat} (h : Sl fe st A lo bt hi i) : i < Area.nSlots := by
  obtain ⟨X, h⟩ := h
  cases h <;> assumption

theorem As.argsR : ∀ {n sb a : Nat}, sb - a = n → As fe st A lo bt hi sb a → ∃ X, ArgsR GdS (LvS fe) st A lo bt hi sb a X
  | 0, sb, a, hn, h => by
    have := h.le
    obtain rfl : a = sb := by omega
    exact ⟨[], .nil⟩
  | n + 1, sb, a, hn, h => by
    obtain ⟨X, hX⟩ := h.sl a (Nat.le_refl _) (by omega)
    obtain ⟨S, hS⟩ := As.argsR (n := n) (sb := sb) (a := a + 1) (by omega) ⟨by omega, fun i h1 h2 => h.sl i (by omega) h2⟩
    exact ⟨X :: S, .cons (by omega) hX hS⟩

theorem As.of_argsR {sb a : Nat} {X : List Expr} (h : ArgsR GdS (LvS fe) st A lo bt hi sb a X) : As fe st A lo bt hi sb a := by
  obtain ⟨h1, h2⟩ := h.slots
  refine ⟨by omega, fun i h3 h4 => ?_⟩
  have := h2 (i - a) (by omega)
  rw [show a + (i - a) = i by omega] at this
  exact ⟨_, this⟩

theorem env_of_slots : ∀ {n e : Nat}, n = 0 ∨ lo + n ≤ e → (∀ j, j < n → Sl fe st A lo bt hi (e - 1 - j)) →
    ∃ V : List Expr, V.length = n ∧ EnvR GdS (LvS fe) st A lo bt hi e V
  | 0, _, _, _ => ⟨[], rfl, .nil⟩
  | n + 1, e, ht, h => by
    obtain ⟨X, hX⟩ := h 0 (Nat.succ_pos _)
    obtain ⟨V, hl, hV⟩ := env_of_slots (n := n) (e := e - 1) (by omega) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show e - 1 - (j + 1) = e - 1 - 1 - j by omega] at this)
    exact ⟨X :: V, by rw [List.length_cons, hl], .cons (by omega) (by omega) (by simpa using hX) hV⟩

/-- The range is the bound of the variables. -/
theorem gdS_iff (hwf : st.WF) {t : Handle} {T : Expr} (hd : st.decodeE t = some T) (hs : st.lbr t < satLbr) {n : Nat} : GdS n T ↔ st.lbr t ≤ n := by
  unfold GdS
  rw [(lbr_spec hwf hd).2 hs, bounded_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, (noSat_iff hwf hd).mp hs⟩⟩

theorem gdS_lv {L : Handle} {T T' : Expr} (h : LvS fe st L T T') {n : Nat} : GdS n T' ↔ GdS n T := by
  unfold GdS
  rw [bounded_iff, bounded_iff, (relOK_safe fe).range h]
  rcases h with ⟨-, rfl⟩ | ⟨-, _, _, _, _, _, _, _, -, -, -, -, -, rfl⟩
  · rfl
  · rw [noSat_levels]

/-- A node of a closed term. -/
theorem Clo.ofDec (hwf : st.WF) {t : Handle} {T : Expr} (hd : st.decodeE t = some T) (hg : GdS 0 T) : Clo st t :=
  ⟨⟨T, hd, hg⟩, Nat.le_zero.mp ((gdS_iff hwf hd ((noSat_iff hwf hd).mpr hg.2)).mp hg)⟩

theorem Clo.ofRange (hwf : st.WF) {t : Handle} (hv : (st.viewE? t).isSome) (h0 : st.lbr t = 0) : Clo st t := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (decodeE_isSome hwf hv)
  have hs : st.lbr t < satLbr := by rw [h0]; decide
  exact ⟨⟨T, hT, (gdS_iff hwf hT hs).mpr (Nat.le_of_eq h0)⟩, h0⟩

/-- A closed head. -/
theorem Clo.hd {t : Handle} {e : Nat} (h : Clo st t) : Hd fe st A lo bt hi 0 t e := by
  obtain ⟨T, hT, -⟩ := h.dec
  exact ⟨⟨T, T, hT, .inl ⟨rfl, rfl⟩⟩, by rw [h.lbr]; decide, .inl h.lbr, fun j hj => by rw [h.lbr] at hj; exact absurd hj (Nat.not_lt_zero _)⟩

theorem Hd.headR (hwf : st.WF) {L : Handle} {s : MS} {lo : Nat} (h : Hd fe st s.A lo (placeLo s.mode) s.A.nx L s.t s.e)
    (ha : As fe st s.A lo (placeLo s.mode) s.A.nx s.sb s.a) : HeadR fe st lo L s := by
  obtain ⟨T, T', h1, h2⟩ := h.dec
  obtain ⟨V, hl, hV⟩ := env_of_slots h.top h.sl
  obtain ⟨X, hX⟩ := ha.argsR rfl
  exact ⟨T, T', V, X, h1, h.sat, h2, (gdS_lv h2).mpr ((gdS_iff hwf h1 h.sat).mpr (by omega)), hV, hX⟩

theorem HeadR.hd (hwf : st.WF) {L : Handle} {s : MS} {lo : Nat} (h : HeadR fe st lo L s) :
    Hd fe st s.A lo (placeLo s.mode) s.A.nx L s.t s.e ∧ As fe st s.A lo (placeLo s.mode) s.A.nx s.sb s.a := by
  obtain ⟨T, T', V, X, h1, hsat, h2, hg, hV, hX⟩ := h
  have hle : st.lbr s.t ≤ V.length := (gdS_iff hwf h1 hsat).mp ((gdS_lv h2).mp hg)
  refine ⟨⟨⟨T, T', h1, h2⟩, hsat, ?_, fun j hj => ?_⟩, .of_argsR hX⟩
  · by_cases h0 : V = []
    · subst h0; exact .inl (Nat.le_zero.mp hle)
    · have := hV.length_le h0; omega
  · exact ⟨_, (hV.get (List.getElem?_eq_getElem (show j < V.length by omega))).2.2⟩

/-! ## What does not move -/

/-- **A step that changes no reading at or above the slot `b`**, nor a word of the places below `bt`. -/
structure Moves (fe : EnvV) (bt b : Nat) (st : Store) (A : Area) (st' : Store) (A' : Area) : Prop where
  ext : st.Ext st'
  wf : A'.Wf
  nx : A.nx ≤ A'.nx
  slot : ∀ {lo bt' hi i : Nat} {X : Expr}, b ≤ lo → b ≤ i → SlotR GdS (LvS fe) st A lo bt' hi i X → SlotR GdS (LvS fe) st' A' lo bt' hi i X
  rcd : ∀ {lo bt' o : Nat} {X : Expr}, b ≤ lo → RecR GdS (LvS fe) st A lo bt' o X → RecR GdS (LvS fe) st' A' lo bt' o X
  low : ∀ o k, Area.recLo ≤ o → o % 16 = 0 → o < bt → k < 4 → A'.r o k = A.r o k

variable {st' st'' : Store} {A' A'' : Area} {b b' bt' : Nat}

theorem Moves.refl (hw : A.Wf) : Moves fe bt b st A st A := ⟨Store.Ext.refl _, hw, Nat.le_refl _, fun _ _ h => h, fun _ h => h, fun _ _ _ _ _ _ => rfl⟩

theorem Moves.trans (h1 : Moves fe bt b st A st' A') (h2 : Moves fe bt b st' A' st'' A'') : Moves fe bt b st A st'' A'' :=
  ⟨h1.ext.trans h2.ext, h2.wf, Nat.le_trans h1.nx h2.nx, fun g1 g2 h => h2.slot g1 g2 (h1.slot g1 g2 h), fun g1 h => h2.rcd g1 (h1.rcd g1 h),
    fun o k g1 g2 g3 g4 => (h2.low o k g1 g2 g3 g4).trans (h1.low o k g1 g2 g3 g4)⟩

theorem Moves.up (h : Moves fe bt b st A st' A') (hb : b ≤ b') : Moves fe bt b' st A st' A' :=
  ⟨h.ext, h.wf, h.nx, fun g1 g2 => h.slot (by omega) (by omega), fun g1 => h.rcd (by omega), h.low⟩

theorem Moves.ofKeep (hext : st.Ext st') (hw : A'.Wf) (hnx : A.nx ≤ A'.nx) (hk : ∀ lo, b ≤ lo → Keep GdS (LvS fe) st A lo (fun i => b ≤ i) st' A')
    (hl : ∀ o k, Area.recLo ≤ o → o % 16 = 0 → o < bt → k < 4 → A'.r o k = A.r o k) : Moves fe bt b st A st' A' :=
  ⟨hext, hw, hnx, fun g1 g2 h => h.keep (relOK_safe fe).inst (relOK_safe fe).ext (hk _ g1) (.inr g2),
    fun g1 h => h.keep (relOK_safe fe).inst (relOK_safe fe).ext (hk _ g1), hl⟩

/-- Only the store grows. -/
theorem Moves.grow (hw : A.Wf) (hx : st.Ext st') : Moves fe bt b st A st' A :=
  .ofKeep hx hw (Nat.le_refl _) (fun _ _ => Keep.ofExt hx _) (fun _ _ _ _ _ _ => rfl)

/-- Writes to slots below `b`. -/
theorem Moves.slots (hw : A'.Wf) (hrc : A'.rc = A.rc) (hnx : A'.nx = A.nx) (hs : ∀ i, i < Area.nSlots → b ≤ i → A'.h i = A.h i ∧ A'.p i = A.p i) :
    Moves fe bt b st A st A' :=
  .ofKeep (Store.Ext.refl _) hw (by rw [hnx]; exact Nat.le_refl _) (fun lo hl => Keep.slots hrc hnx fun i hi h => hs i hi (by rcases h with h | h <;> omega))
    (fun _ _ _ _ _ _ => by unfold Area.r; rw [hrc])

/-- A routine that builds slots. -/
theorem Moves.built {σ σ' : RState} (h : Built GdS (LvS fe) bt A σ A' σ') : Moves fe bt b σ.store A σ'.store A' :=
  ⟨(h.keep 0).ext, h.awf, by rw [h.nx]; exact Nat.le_refl _,
    fun {lo _ _ _ _} _ _ g => g.keep (relOK_safe fe).inst (relOK_safe fe).ext (h.keep lo) (.inr trivial),
    fun {lo _ _ _} _ g => g.keep (relOK_safe fe).inst (relOK_safe fe).ext (h.keep lo), h.low⟩

theorem Sl.moves (m : Moves fe bt' b st A st' A') {i : Nat} (h1 : b ≤ lo) (h2 : b ≤ i) (h : Sl fe st A lo bt hi i) : Sl fe st' A' lo bt hi i := by
  obtain ⟨X, h⟩ := h
  exact ⟨X, m.slot h1 h2 h⟩

theorem Sl.mono {lo' bt' hi' i : Nat} (h1 : lo' ≤ lo) (h2 : bt' ≤ bt) (h3 : hi ≤ hi') (h : Sl fe st A lo bt hi i) : Sl fe st A lo' bt' hi' i := by
  obtain ⟨X, h⟩ := h
  exact ⟨X, ((h.mono h1).monoBt h2).monoHi h3⟩

theorem As.moves (m : Moves fe bt' b st A st' A') {sb a : Nat} (h1 : b ≤ lo) (h2 : b ≤ a) (h : As fe st A lo bt hi sb a) : As fe st' A' lo bt hi sb a :=
  ⟨h.le, fun i h3 h4 => (h.sl i h3 h4).moves m h1 (by omega)⟩

theorem As.mono {lo' bt' hi' sb a : Nat} (h1 : lo' ≤ lo) (h2 : bt' ≤ bt) (h3 : hi ≤ hi') (h : As fe st A lo bt hi sb a) : As fe st A lo' bt' hi' sb a :=
  ⟨h.le, fun i h4 h5 => (h.sl i h4 h5).mono h1 h2 h3⟩

theorem Hd.mono {lo' bt' hi' e : Nat} {L t : Handle} (h1 : lo' ≤ lo) (h2 : bt' ≤ bt) (h3 : hi ≤ hi') (h : Hd fe st A lo bt hi L t e) : Hd fe st A lo' bt' hi' L t e :=
  ⟨h.dec, h.sat, by have := h.top; omega, fun j hj => (h.sl j hj).mono h1 h2 h3⟩

theorem lbr_grow (hx : st.Ext st') {t : Handle} {T : Expr} (h : st.decodeE t = some T) : st'.lbr t = st.lbr t := lbr_ext hx h

theorem Hd.moves (m : Moves fe bt' b st A st' A') {e : Nat} {L t : Handle} (h1 : b ≤ lo) (h : Hd fe st A lo bt hi L t e) : Hd fe st' A' lo bt hi L t e := by
  obtain ⟨T, T', h2, h3⟩ := h.dec
  have e1 := lbr_ext m.ext h2
  refine ⟨⟨T, T', decodeE_ext m.ext h2, (relOK_safe fe).ext _ _ _ _ _ m.ext h3⟩, by rw [e1]; exact h.sat, by rw [e1]; exact h.top, fun j hj => ?_⟩
  rw [e1] at hj
  exact (h.sl j hj).moves m h1 (by have := h.top; omega)

theorem Clo.grow (hx : st.Ext st') {t : Handle} (h : Clo st t) : Clo st' t := by
  obtain ⟨T, h1, h2⟩ := h.dec
  exact ⟨⟨T, decodeE_ext hx h1, h2⟩, by rw [lbr_ext hx h1]; exact h.lbr⟩

/-! ## The frames -/

theorem FrR.down {mode : Nat} (h : FrR fe st A b mode) (hb : b' ≤ b) : FrR fe st A b' mode := by
  cases h with
  | none h => exact .none h
  | frame h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact .frame h1 h2 h3 h4 h5 h6 (Nat.le_trans hb h7) h8 h9 h10 h11 h12 h13

theorem FrR.moves {mode : Nat} (h : FrR fe st A b mode) : ∀ {b₀ bt : Nat}, Moves fe bt b₀ st A st' A' → b₀ ≤ b → placeLo mode ≤ bt → FrR fe st' A' b mode := by
  induction h with
  | none h => intro _ _ _ _ _; exact .none h
  | @frame b o S i x af sbf V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih =>
    intro b₀ bt m hb hp
    have hp' : o + 16 ≤ bt := by unfold placeLo at hp; rw [ite_eq_right (by omega)] at hp; exact hp
    have ho : o < bt := by omega
    have hw : ∀ k, k < 4 → A'.r o k = A.r o k := fun k hk => m.low o k h2.lo h2.al ho hk
    have e1 : A'.fK o = A.fK o := hw 1 (by omega)
    have e0 : A'.fMode o = A.fMode o := hw 0 (by omega)
    obtain ⟨X, hX⟩ := ((As.of_argsR h10).moves m (by omega) (by omega)).argsR rfl
    refine .frame h1 ⟨h2.lo, Nat.le_trans h2.hi m.nx, h2.al⟩ (by rw [e1]; exact h3.grow m.ext) (by rw [e1]; exact viewE_grow m.ext h4)
      (by rw [hw 2 (by omega)]; exact h5) (by rw [hw 3 (by omega)]; exact h6) h7 h8 h9 (by rw [e0]; exact hX) (by rw [e0]; exact h11) (by rw [e0]; exact h12) ?_
    rw [e0]
    exact ih m (by omega) (by unfold placeLo; split <;> omega)

/-- The places below the last frame's end are made. -/
theorem FrR.place {mode : Nat} (h : FrR fe st A b mode) : placeLo mode ≤ A.nx := by
  cases h with
  | none h => unfold placeLo; rw [ite_eq_left h]; exact Nat.zero_le _
  | frame h1 h2 => unfold placeLo; split; · exact Nat.zero_le _
                   exact h2.hi

/-! ## What holds at every label alike -/

/-- `Safe` without what the label says of the head. -/
structure Base (P : WmP) (st : Store) (s : MS) : Prop where
  wf : s.A.Wf
  a : s.a ≤ s.sb
  sb : s.sb ≤ Area.nSlots
  e : Area.off s.e < 2 ^ 32
  c : s.c ≤ 4096
  u : s.u ≤ 4096
  want : s.mode = 1 → P.want = false
  fr : FrR P.fe st s.A s.sb s.mode
  run0 : s.e0 ≠ 0 → (st.viewE? s.e0).isSome

variable {P : WmP}

theorem run0_grow {st st' : Store} (hx : st.Ext st') {e : Handle} (h : e ≠ 0 → (st.viewE? e).isSome) : e ≠ 0 → (st'.viewE? e).isSome := fun h0 => by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h h0)
  rw [viewE_grow hx hv]; rfl

theorem Safe.base {l : Lab} {s : MS} (h : Safe P st l s) : Base P st s := ⟨h.wf, h.a, h.sb, h.e, h.c, h.u, h.want, h.fr, h.run0⟩

theorem Base.safe {l : Lab} {s : MS} (h : Base P st s) (h' : AtLab P.fe st l s) : Safe P st l s := ⟨h.wf, h.a, h.sb, h.e, h.c, h.u, h.want, h.fr, h.run0, h'⟩

theorem Base.step {s s' : MS} (h : Base P st s) (m : Moves P.fe (placeLo s.mode) b st s.A st' s'.A) (hb : b ≤ s.sb) (hm : s'.mode = s.mode)
    (ha : s'.a ≤ s'.sb) (hsb : s'.sb ≤ s.sb) (he : Area.off s'.e < 2 ^ 32) (hc : s'.c ≤ 4096) (hu : s'.u ≤ 4096)
    (h0 : s'.e0 = s.e0 := by rfl) : Base P st' s' :=
  ⟨m.wf, ha, Nat.le_trans hsb h.sb, he, hc, hu, by rw [hm]; exact h.want, by rw [hm]; exact (h.fr.moves m hb (Nat.le_refl _)).down hsb,
    by rw [h0]; exact run0_grow m.ext h.run0⟩

end

/-! ## The laws -/

/-- **What the machine's callees owe**, as model functions. -/
structure FnsOK (P : WmP) : Prop where
  /-- a slot built: its node, and every reading stays -/
  force : ∀ {A : Area} {i : Nat} {σ : RState} {v : Handle × Area} {σ' : RState}, P.C.force A i σ = .ok (v, σ') → ∀ {lo bt hi : Nat} {X : Expr},
    σ.store.WF → A.Wf → SlotR GdS (LvS P.fe) σ.store A lo bt hi i X →
    Built GdS (LvS P.fe) bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some X
  /-- a term built under its environment -/
  inst : ∀ {A : Area} {t : Handle} {e : Nat} {σ : RState} {v : Handle × Area} {σ' : RState}, P.C.inst A t e σ = .ok (v, σ') →
    ∀ {lo bt hi : Nat} {T : Expr} {V : List Expr}, σ.store.WF → A.Wf → σ.store.decodeE t = some T → σ.store.lbr t < satLbr →
    EnvR GdS (LvS P.fe) σ.store A lo bt hi e V → GdS V.length T →
    Built GdS (LvS P.fe) bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some (T.instantiateList V)
  /-- the levels put into a term; the declaration numbers stay -/
  lv : ∀ {t L : Handle} {σ : RState} {v : Handle} {σ' : RState}, P.C.lv t L σ = .ok (v, σ') → ∀ {T T' : Expr}, σ.store.WF → TabOK P.fe σ.store →
    σ.store.decodeE t = some T → σ.store.lbr t < satLbr → L ≠ 0 → LvS P.fe σ.store L T T' →
    σ'.store.WF ∧ σ.store.Ext σ'.store ∧ σ'.store.decl = σ.store.decl ∧ σ'.store.decodeE v = some T'
  /-- the table of the counts is no part of the store -/
  askRaw : ∀ {c : Handle} {σ : RState} {v : Bool} {σ' : RState}, P.C.askRaw c σ = .ok (v, σ') → σ'.store = σ.store
  /-- the store only grows where slots have been built before the call -/
  iota : ∀ {d : Nat} {c us : Handle} {ci : CInfoH} {x : Handle} {σ : RState} {v : IotaAns} {σ' : RState}, P.C.iota d c us ci x σ = .ok (v, σ') →
    σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF
  iotaRec : ∀ {d : Nat} {c us : Handle} {ci : CInfoH} {xs : List Handle} {σ : RState} {v : Option Handle} {σ' : RState}, P.C.iotaRec d c us ci xs σ = .ok (v, σ') →
    σ.store.WF → σ.store.Ext σ'.store
  core : ∀ {cheap : Bool} {d : Nat} {e : Handle} {σ : RState} {v : Handle} {σ' : RState}, P.k.whnfCore cheap d e σ = .ok (v, σ') →
    σ.store.WF → σ.store.Ext σ'.store
  /-- a head form made and kept: the store grows and is well formed -/
  head : ∀ {p : Handle} {d k : Nat} {σ : RState} {v : Option Handle} {σ' : RState}, P.C.head p d k σ = .ok (v, σ') → σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF
  apps : ∀ {f : Handle} {xs : List Handle} {σ : RState} {v : Handle} {σ' : RState}, P.C.apps f xs σ = .ok (v, σ') → σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF
  keepHead : ∀ {p q : Handle} {σ : RState} {v : Unit} {σ' : RState}, P.C.keepHead p q σ = .ok (v, σ') → σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF

/-- The store only grows under a number's operation, and under a put into a kept table. -/
def NatExt (P : WmP) : Prop := ∀ {d : Nat} {c a b : Handle} {σ : RState} {v : Option Handle} {σ' : RState}, natTwoH P.k P.fe d c a b σ = .ok (v, σ') →
  σ.store.WF → σ.store.Ext σ'.store

def PutExt (P : WmP) : Prop := ∀ {sl : Model.Slot} {k v : Handle} {σ σ' : RState}, putUM P.fe P.eager sl k v σ = .ok ((), σ') → σ.store.Ext σ'.store

/-! ## The reads -/

section Reads

variable {β : Type} {f : Nat → RM β} {σ : RState} {h : Handle} {fe : EnvV} {r : β × RState}

theorem bind_lbrM : (lbrM h >>= f) σ = f (σ.store.lbr h) σ := rfl
theorem bind_hasLPM {f : Bool → RM β} : (hasLPM h >>= f) σ = f (σ.store.hasLP h) σ := rfl
theorem bind_linkC {f : Option CInfoH → RM β} : (linkC fe h >>= f) σ = f (fe.base.findH σ.store h) σ := rfl
theorem bind_linkT {f : Option ProjTableH → RM β} : (linkT fe h >>= f) σ = f (fe.base.findTableH σ.store h) σ := rfl
theorem bind_keptVal {f : Option Handle → RM β} : (keptVal h >>= f) σ = f (σ.constVal.get? h) σ := rfl
theorem bind_get {f : RState → RM β} : ((get : RM RState) >>= f) σ = f σ σ := rfl

theorem bind_view {f : NodeE → RM β} (hr : (Red.view h >>= f) σ = .ok r) : ∃ v, σ.store.viewE? h = some v ∧ f v σ = .ok r := by
  obtain ⟨v, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨h1, h3⟩ := Red.view_ok.mp h1
  rw [h3] at h2; exact ⟨v, h1, h2⟩

theorem bind_lsLen (hr : (Red.lsLen h >>= f) σ = .ok r) : ∃ n, σ.store.lsLen? h = some n ∧ f n σ = .ok r := by
  obtain ⟨v, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨h1, h3⟩ := Red.lsLen_ok.mp h1
  rw [h3] at h2; exact ⟨v, h1, h2⟩

theorem bind_appFn {f : Handle → RM β} (hr : (Red.appFn h >>= f) σ = .ok r) : ∃ n, Red.appFnS σ.store h = some n ∧ f n σ = .ok r := by
  obtain ⟨v, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨h1, h3⟩ := Red.appFn_ok.mp h1
  rw [h3] at h2; exact ⟨v, h1, h2⟩

theorem bind_appArgs {f : List Handle → RM β} (hr : (Red.appArgs h >>= f) σ = .ok r) : ∃ n, Red.appArgsAccS σ.store h [] = some n ∧ f n σ = .ok r := by
  obtain ⟨v, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨h1, h3⟩ := Red.appArgs_ok.mp h1
  rw [h3] at h2; exact ⟨v, h1, h2⟩

/-- A way out: the label, the state and the model's state are what they are. -/
theorem out_ok {n : Next} {σ σ' : RState} {l' : Lab} {s' : MS} (hr : (pure n : RM Next) σ = .ok ((l', s'), σ')) : l' = n.1 ∧ s' = n.2 ∧ σ = σ' := by
  obtain ⟨h1, h2⟩ := RM.pure_ok.mp hr
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2.symm⟩

end Reads

/-! ## The arms' state -/

/-- **What an arm starts from**: the head with its levels still to come from `L`, the arguments. -/
structure StR (P : WmP) (st : Store) (L : Handle) (s : MS) : Prop where
  base : Base P st s
  hd : Hd P.fe st s.A s.sb (placeLo s.mode) s.A.nx L s.t s.e
  as : As P.fe st s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a

section

variable {P : WmP} {st st' : Store} {s : MS} {L : Handle}

theorem StR.ofHead (hwf : st.WF) (hb : Base P st s) (h : HeadR P.fe st s.sb L s) : StR P st L s := ⟨hb, (h.hd hwf).1, (h.hd hwf).2⟩

theorem StR.head (hwf : st.WF) (h : StR P st L s) : HeadR P.fe st s.sb L s := h.hd.headR hwf h.as

theorem StR.head0 (hwf : st.WF) (h : StR P st L s) : HeadR P.fe st 0 L s :=
  (h.hd.mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)).headR hwf (h.as.mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _))

theorem StR.disp (hwf : st.WF) (h : StR P st 0 s) : Safe P st .disp s := h.base.safe (h.head hwf)
theorem StR.hand (hwf : st.WF) (h : StR P st 0 s) : Safe P st .hand s := h.base.safe (h.head0 hwf)
theorem StR.stop (hwf : st.WF) (h : StR P st 0 s) : Safe P st .stop s := h.base.safe (h.head0 hwf)
/-- The head alone, no argument left: the arguments are given up. -/
theorem StR.stopT (hwf : st.WF) (h : StR P st 0 s) {w : Handle} (hw : (st.viewE? w).isSome) : Safe P st .stopT { s with t := w, a := s.sb } :=
  Base.safe ⟨h.base.wf, Nat.le_refl _, h.base.sb, h.base.e, h.base.c, h.base.u, h.base.want, h.base.fr, h.base.run0⟩ ⟨decodeE_isSome hwf hw, [], .nil⟩

theorem StR.ldisp (hwf : st.WF) (h : StR P st s.L s) (hL : s.L ≠ 0) : Safe P st .ldisp s := h.base.safe ⟨h.head hwf, hL⟩

theorem Base.grow (hx : st.Ext st') (h : Base P st s) : Base P st' s :=
  h.step (Moves.grow (b := s.sb) h.wf hx) (Nat.le_refl _) rfl h.a (Nat.le_refl _) h.e h.c h.u

theorem StR.grow (hx : st.Ext st') (h : StR P st L s) : StR P st' L s :=
  ⟨h.base.grow hx, h.hd.moves (Moves.grow (bt := 0) (b := 0) h.base.wf hx) (Nat.zero_le _),
    h.as.moves (Moves.grow (bt := 0) (b := 0) h.base.wf hx) (Nat.zero_le _) (Nat.zero_le _)⟩

theorem StR.le {L : Handle} (h : StR P st L s) : s.a ≤ s.sb ∧ s.sb ≤ Area.nSlots ∧ Area.off s.e < 2 ^ 32 := ⟨h.base.a, h.base.sb, h.base.e⟩

end

/-! ## Terms and their parts -/

section Parts

variable {fe : EnvV} {st : Store} {A : Area} {lo bt hi e : Nat} {L t : Handle}

theorem lvS_any {T T' : Expr} (h : LvS fe st L T T') (F : Expr) : ∃ F', LvS fe st L F F' := by
  rcases h with ⟨h0, -⟩ | ⟨h0, n, us, cv, x, hint, ks, ls, h1, h2, h3, h4, h5, -⟩
  · exact ⟨F, .inl ⟨h0, rfl⟩⟩
  · exact ⟨_, .inr ⟨h0, n, us, cv, x, hint, ks, ls, h1, h2, h3, h4, h5, rfl⟩⟩

theorem lvS_lt (hwf : st.WF) {T T' : Expr} (h : LvS fe st L T T') : L < 2 ^ 32 := by
  rcases h with ⟨rfl, -⟩ | ⟨-, n, us, cv, x, hint, ks, ls, h1, -⟩
  · decide
  · obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp (decodeE_isSome hwf (by rw [h1]; rfl))
    exact (dec_bounds hwf hX).2

/-- A part under the same environment. -/
theorem Hd.part (h : Hd fe st A lo bt hi L t e) {f : Handle} {F : Expr} (hd : st.decodeE f = some F) (hle : st.lbr f ≤ st.lbr t) : Hd fe st A lo bt hi L f e := by
  obtain ⟨T, T', -, h2⟩ := h.dec
  obtain ⟨F', hF⟩ := lvS_any h2 F
  exact ⟨⟨F, F', hd, hF⟩, Nat.lt_of_le_of_lt hle h.sat, by have := h.top; omega, fun j hj => h.sl j (by omega)⟩

/-- The same head without the levels. -/
theorem Hd.zero (h : Hd fe st A lo bt hi L t e) : Hd fe st A lo bt hi 0 t e := by
  obtain ⟨T, T', h1, -⟩ := h.dec
  exact ⟨⟨T, T, h1, .inl ⟨rfl, rfl⟩⟩, h.sat, h.top, h.sl⟩

theorem lbr_app (hwf : st.WF) {f x : Handle} (hv : st.viewE? t = some (.app f x)) : st.lbr t = max (st.lbr f) (st.lbr x) := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

theorem lbr_lam (hwf : st.WF) {f x : Handle} (hv : st.viewE? t = some (.lam f x)) : st.lbr t = max (st.lbr f) (lbrPred (st.lbr x)) := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

theorem lbr_let (hwf : st.WF) {f v x : Handle} (hv : st.viewE? t = some (.letE f v x)) :
    st.lbr t = max (max (st.lbr f) (st.lbr v)) (lbrPred (st.lbr x)) := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

theorem lbr_proj (hwf : st.WF) {S x : Handle} {i : Nat} (hv : st.viewE? t = some (.proj S i x)) : st.lbr t = st.lbr x := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

theorem lbr_const (hwf : st.WF) {n us : Handle} (hv : st.viewE? t = some (.const n us)) : st.lbr t = 0 := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

theorem lbr_bvar (hwf : st.WF) {j : Nat} (hv : st.viewE? t = some (.bvar j)) (hs : st.lbr t < satLbr) : st.lbr t = j + 1 := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrSucc] at hs ⊢; omega

theorem Hd.app (hwf : st.WF) (h : Hd fe st A lo bt hi L t e) {f x : Handle} (hv : st.viewE? t = some (.app f x)) :
    Hd fe st A lo bt hi L f e ∧ Hd fe st A lo bt hi L x e := by
  obtain ⟨T, T', h1, -⟩ := h.dec
  obtain ⟨-, -, F, X, hF, hX, -⟩ := dE_app hv h1
  have := lbr_app hwf hv
  exact ⟨h.part hF (by omega), h.part hX (by omega)⟩

theorem Hd.lt32 (hwf : st.WF) (h : Hd fe st A lo bt hi L t e) : t < 2 ^ 32 := by
  obtain ⟨T, T', h1, -⟩ := h.dec
  exact (dec_bounds hwf h1).2

theorem Hd.clo (hwf : st.WF) (h : Hd fe st A lo bt hi L t e) (h0 : st.lbr t = 0) : Clo st t := by
  obtain ⟨T, T', h1, -⟩ := h.dec
  exact ⟨⟨T, h1, (gdS_iff hwf h1 h.sat).mpr (Nat.le_of_eq h0)⟩, h0⟩

end Parts

/-! ## One slot written -/

section Write

variable {fe : EnvV} {st st' : Store} {A A' : Area} {lo bt bt' hi b i j : Nat} {v L : Handle}

theorem Sl.node (hwf : st.WF) (hw : A.Wf) (hi' : i < Area.nSlots) (h : Clo st v) : Sl fe st (A.setH i v) lo bt hi i := by
  obtain ⟨T, hT, hg⟩ := h.dec
  obtain ⟨h0, h1⟩ := dec_bounds hwf hT
  have e : (A.setH i v).h i = v := by rw [Area.h_setH hw hi' h1, ite_eq_left rfl]
  exact ⟨T, .node hi' (by rw [e]; exact h0) (by rw [e]; exact hT) hg⟩

theorem Sl.at (m : Moves fe bt' b st A st' A') (hl : b ≤ lo) (hi' : i < Area.nSlots) (e1 : A'.h i = A.h j) (e2 : A'.p i = A.p j)
    (h : Sl fe st A lo bt hi j) : Sl fe st' A' lo bt hi i := by
  obtain ⟨X, h⟩ := h
  refine ⟨X, ?_⟩
  cases h with
  | node _ h0 h1 hg => exact .node hi' (by rw [e1]; exact h0) (by rw [e1]; exact decodeE_ext m.ext h1) hg
  | rcd _ h0 hq hp hr => exact .rcd hi' (by rw [e1]; exact h0) (by rw [e2]; exact hq) (by rw [e2]; exact hp) (by rw [e2]; exact m.rcd hl hr)

theorem Moves.setH (hw : A.Wf) (hi' : i < Area.nSlots) (hb : i < b) (hv : v < 2 ^ 32) : Moves fe bt b st A st (A.setH i v) :=
  .slots (hw.setH _ _) rfl rfl fun k _ hk => ⟨by rw [Area.h_setH hw hi' hv, ite_eq_right (by omega)], Area.p_setH hi'⟩

theorem Moves.copy (hw : A.Wf) (hi' : i < Area.nSlots) (hb : i < b) : Moves fe bt b st A st (A.copy i j) :=
  .slots (Area.Wf.copy hw _ _) rfl rfl fun k hk hk' =>
    ⟨by rw [Area.h_copy hw hi' hk, ite_eq_right (by omega)], by rw [Area.p_copy hw hi', ite_eq_right (by omega)]⟩

theorem off_lt32 {e : Nat} (he : e ≤ Area.nSlots) : Area.off e < 2 ^ 32 := by simp only [Area.off, Area.nSlots] at he ⊢; omega

theorem Moves.pushRec (hw : A.Wf) (hr : A.room = true) {t L : Handle} {e : Nat} (hi' : i < Area.nSlots) (hb : i < b) (ht : t < 2 ^ 32) (he : Area.off e < 2 ^ 32)
    (hL : L < 2 ^ 32) (hbt : bt ≤ A.nx) : Moves fe bt b st A st ((A.newRec t e L).setRec i A.nx) := by
  have w1 := Area.Wf.newRec hw hr t e L
  have hnx : A.nx < 2 ^ 32 := by have := hw.hi; simp only [Area.recHi] at this; omega
  have m1 : Moves fe bt b st A st (A.newRec t e L) := by
    refine .ofKeep (Store.Ext.refl _) w1 (Nat.le_add_right _ _) (fun _ _ => Keep.newRec hw hr ht he hL _) (fun o k h1 h2 h3 h4 => ?_)
    have := hw.al
    exact Area.r_newRec hw hr ⟨h1, by omega, h2⟩ h4 ht he hL
  refine m1.trans (.slots ((w1.setH _ _).setP _ _) rfl rfl fun k hk hk' => ⟨?_, ?_⟩)
  · show (((A.newRec t e L).setH i 0).setP i A.nx).h k = _
    rw [Area.h_setP hk, Area.h_setH w1 hi' (by omega), ite_eq_right (by omega)]
  · show (((A.newRec t e L).setH i 0).setP i A.nx).p k = _
    rw [Area.p_setP (w1.setH _ _) hi' hnx, ite_eq_right (by omega), Area.p_setH hi']

/-- The slot that waits. -/
theorem Sl.pushRec (hwf : st.WF) (hw : A.Wf) (hr : A.room = true) {t L : Handle} {e : Nat} (hi' : i < Area.nSlots) (hb : i < lo) (he : Area.off e < 2 ^ 32)
    (hbt : bt ≤ A.nx) (h : Hd fe st A lo bt A.nx L t e) : Sl fe st ((A.newRec t e L).setRec i A.nx) lo bt (A.nx + 16) i := by
  have w1 := Area.Wf.newRec hw hr t e L
  have hnx : A.nx < 2 ^ 32 := by have := hw.hi; simp only [Area.recHi] at this; omega
  obtain ⟨T, T', h1, h2⟩ := h.dec
  obtain ⟨V, hl, hV⟩ := env_of_slots h.top h.sl
  have hL := lvS_lt hwf h2
  have hR := relOK_safe fe
  have hrec := RecR.new hR.inst hR.ext hw hr (h.lt32 hwf) he hL h1 h.sat h2 hV ((gdS_lv h2).mpr ((gdS_iff hwf h1 h.sat).mpr (by omega)))
  have k : Moves fe 0 (i + 1) st (A.newRec t e L) st ((A.newRec t e L).setRec i A.nx) := by
    refine .slots ((w1.setH _ _).setP _ _) rfl rfl fun k hk hk' => ⟨?_, ?_⟩
    · show (((A.newRec t e L).setH i 0).setP i A.nx).h k = _
      rw [Area.h_setP hk, Area.h_setH w1 hi' (by omega), ite_eq_right (by omega)]
    · show (((A.newRec t e L).setH i 0).setP i A.nx).p k = _
      rw [Area.p_setP (w1.setH _ _) hi' hnx, ite_eq_right (by omega), Area.p_setH hi']
  have e1 : ((A.newRec t e L).setRec i A.nx).h i = 0 := by
    show (((A.newRec t e L).setH i 0).setP i A.nx).h i = _
    rw [Area.h_setP hi', Area.h_setH w1 hi' (by omega), ite_eq_left rfl]
  have e2 : ((A.newRec t e L).setRec i A.nx).p i = A.nx := by
    show (((A.newRec t e L).setH i 0).setP i A.nx).p i = _
    rw [Area.p_setP (w1.setH _ _) hi' hnx, ite_eq_left rfl]
  exact ⟨_, .rcd hi' e1 (by rw [e2]; exact hbt) (by rw [e2]; omega) (by rw [e2]; exact k.rcd (by omega) hrec)⟩

end Write

/-! ## R2, R14: an argument pushed -/

section Arms

variable {P : WmP} {s s' : MS} {σ σ' : RState} {l' : Lab} {L : Handle}

theorem StR.push {st st' : Store} {A' : Area} {f : Handle} (h : StR P st L s) (m : Moves P.fe (placeLo s.mode) s.a st s.A st' A')
    (hs : Sl P.fe st' A' s.sb (placeLo s.mode) A'.nx (s.a - 1)) (hf : Hd P.fe st s.A s.sb (placeLo s.mode) s.A.nx L f s.e) :
    StR P st' L { s with A := A', a := s.a - 1, t := f } := by
  obtain ⟨g1, g2, g3⟩ := h.le
  refine ⟨h.base.step m g1 rfl (show s.a - 1 ≤ s.sb by omega) (Nat.le_refl _) g3 h.base.c h.base.u,
    (hf.moves m g1).mono (Nat.le_refl _) (Nat.le_refl _) m.nx, ⟨show s.a - 1 ≤ s.sb by omega, fun i h1 h2 => ?_⟩⟩
  by_cases hi : i = s.a - 1
  · subst hi; exact hs
  · have h1' : s.a - 1 ≤ i := h1
    exact ((h.as.sl i (by omega) h2).moves m g1 (by omega)).mono (Nat.le_refl _) (Nat.le_refl _) m.nx

/-- A term built under its environment. -/
theorem inst_head (hF : FnsOK P) {A : Area} {t : Handle} {e lo bt hi : Nat} {v : Handle × Area} (hr : P.C.inst A t e σ = .ok (v, σ')) (hwf : σ.store.WF)
    (hw : A.Wf) (h : Hd P.fe σ.store A lo bt hi 0 t e) : Built GdS (LvS P.fe) bt A σ v.2 σ' ∧ Clo σ'.store v.1 := by
  obtain ⟨T, T', h1, -⟩ := h.dec
  obtain ⟨V, hl, hV⟩ := env_of_slots h.top h.sl
  have hg : GdS V.length T := (gdS_iff hwf h1 h.sat).mpr (by omega)
  obtain ⟨hB, hd⟩ := hF.inst hr hwf hw h1 h.sat hV hg
  exact ⟨hB, .ofDec hB.wf hd ((relOK_safe P.fe).inst V T (hV.good (relOK_safe P.fe).inst) hg)⟩

/-- A slot built. -/
theorem force_slot (hF : FnsOK P) {A : Area} {i lo bt hi : Nat} {v : Handle × Area} (hr : P.C.force A i σ = .ok (v, σ')) (hwf : σ.store.WF)
    (hw : A.Wf) (h : Sl P.fe σ.store A lo bt hi i) : Built GdS (LvS P.fe) bt A σ v.2 σ' ∧ Clo σ'.store v.1 := by
  obtain ⟨X, h⟩ := h
  obtain ⟨hB, hd⟩ := hF.force hr hwf hw h
  exact ⟨hB, .ofDec hB.wf hd (h.good (relOK_safe P.fe).inst)⟩

theorem keep_app (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) {f x : Handle} (hv : σ.store.viewE? s.t = some (.app f x))
    (hr : rApp P s f x σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hf, hx⟩ := h.hd.app hwf hv
  have hp := h.base.fr.place
  unfold rApp at hr
  by_cases ha : s.a = 0
  · rw [ite_eq_left ha] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  rw [ite_eq_right ha] at hr
  have hin : s.a - 1 < Area.nSlots := by omega
  rw [bind_lbrM] at hr
  by_cases h0 : σ.store.lbr x = 0
  · rw [ite_eq_left h0] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact (h.push (.setH h.base.wf hin (by omega) (hx.lt32 hwf)) (.node hwf h.base.wf hin (hx.clo hwf h0)) hf).disp hwf
  rw [ite_eq_right h0] at hr
  obtain ⟨v, hvx, hr⟩ := bind_view hr
  split at hr
  · rename_i j
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    have hl := lbr_bvar hwf hvx hx.sat
    have m : Moves P.fe (placeLo s.mode) s.a σ.store s.A σ.store (s.A.copy (s.a - 1) (s.e - 1 - j)) := .copy h.base.wf hin (by omega)
    exact (h.push m (.at m g1 hin (by rw [Area.h_copy h.base.wf hin hin, ite_eq_left rfl]) (by rw [Area.p_copy h.base.wf hin, ite_eq_left rfl])
      (hx.sl j (by omega))) hf).disp hwf
  · by_cases hroom : s.A.room = true
    · rw [ite_eq_left hroom] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact (h.push (.pushRec h.base.wf hroom hin (by omega) (hx.lt32 hwf) g3 (by decide) hp) (.pushRec hwf h.base.wf hroom hin (by omega) g3 hp hx) hf).disp hwf
    · rw [ite_eq_right hroom] at hr
      obtain ⟨⟨v, A1⟩, σ1, h1, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      obtain ⟨hB, hc⟩ := inst_head hF h1 hwf h.base.wf hx
      have hv32 : v < 2 ^ 32 := by obtain ⟨T, hT, -⟩ := hc.dec; exact (dec_bounds hwf' hT).2
      exact (h.push (((Moves.built hB).up (Nat.zero_le _)).trans (.setH hB.awf hin (by omega) hv32)) (.node hwf' hB.awf hin hc) hf).disp hwf'

/-- The levels put into the head. -/
theorem lv_head (hF : FnsOK P) {A : Area} {t : Handle} {e lo bt hi : Nat} {v : Handle} (hr : P.C.lv t L σ = .ok (v, σ')) (hwf : σ.store.WF)
    (hT : TabOK P.fe σ.store) (hL : L ≠ 0) (hw : A.Wf) (h : Hd P.fe σ.store A lo bt hi L t e) :
    σ'.store.WF ∧ σ.store.Ext σ'.store ∧ σ'.store.decl = σ.store.decl ∧ Hd P.fe σ'.store A lo bt hi 0 v e ∧ σ'.store.lbr v = σ.store.lbr t := by
  obtain ⟨T, T', h1, h2⟩ := h.dec
  obtain ⟨w', hx, hd, hv⟩ := hF.lv hr hwf hT h1 h.sat hL h2
  have hg : GdS (σ.store.lbr t) T' := (gdS_lv h2).mpr ((gdS_iff hwf h1 h.sat).mpr (Nat.le_refl _))
  have hs : σ'.store.lbr v < satLbr := (noSat_iff w' hv).mpr hg.2
  have hl : σ'.store.lbr v = σ.store.lbr t := by rw [(lbr_spec w' hv).2 hs, (relOK_safe P.fe).range h2, (lbr_spec hwf h1).2 h.sat]
  refine ⟨w', hx, hd, ⟨⟨T', T', hv, .inl ⟨rfl, rfl⟩⟩, hs, by rw [hl]; exact h.top, fun j hj => ?_⟩, hl⟩
  rw [hl] at hj
  exact (h.sl j hj).moves (Moves.grow (bt := 0) (b := 0) hw hx) (Nat.zero_le _) (Nat.zero_le _)

/-- **R14: the levels go into the head.** -/
theorem keep_lconv (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store)
    (hr : rLconv P s σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  unfold rLconv at hr
  obtain ⟨v, σ1, h1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
  obtain ⟨w', hx, -, hv, -⟩ := lv_head hF h1 hwf hT hL h.base.wf h.hd
  have h' := h.grow hx
  exact StR.disp w' ⟨h'.base.step (.grow (b := s.sb) h'.base.wf (Store.Ext.refl _)) (Nat.le_refl _) rfl h.base.a (Nat.le_refl _) h.base.e h.base.c h.base.u, hv, h'.as⟩

theorem keep_lapp (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {f x : Handle}
    (hv : σ.store.viewE? s.t = some (.app f x)) (hr : rLapp P s f x σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hf, hx⟩ := h.hd.app hwf hv
  have hp := h.base.fr.place
  have hLt : s.L < 2 ^ 32 := by obtain ⟨T, T', -, h2⟩ := h.hd.dec; exact lvS_lt hwf h2
  unfold rLapp at hr
  by_cases ha : s.a = 0
  · rw [ite_eq_left ha] at hr
    exact keep_lconv hF h hL hwf hT hr
  rw [ite_eq_right ha] at hr
  have hin : s.a - 1 < Area.nSlots := by omega
  have wait : ∀ {M : Handle}, M < 2 ^ 32 → Hd P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx M x s.e →
      (if s.A.room then pure (.ldisp, { s with A := (s.A.newRec x s.e M).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }) else rLconv P s : RM Next) σ =
        .ok ((l', s'), σ') → Safe P σ'.store l' s' := by
    intro M hM hx hr
    by_cases hroom : s.A.room = true
    · rw [ite_eq_left hroom] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact (h.push (.pushRec h.base.wf hroom hin (by omega) (hx.lt32 hwf) g3 hM hp) (.pushRec hwf h.base.wf hroom hin (by omega) g3 hp hx) hf).ldisp hwf hL
    · rw [ite_eq_right hroom] at hr
      exact keep_lconv hF h hL hwf hT hr
  rw [bind_hasLPM] at hr
  by_cases hlp : σ.store.hasLP x = true
  · rw [ite_eq_left hlp] at hr
    exact wait hLt hx hr
  rw [ite_eq_right hlp, bind_lbrM] at hr
  by_cases h0 : σ.store.lbr x = 0
  · rw [ite_eq_left h0] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact (h.push (.setH h.base.wf hin (by omega) (hx.lt32 hwf)) (.node hwf h.base.wf hin (hx.clo hwf h0)) hf).ldisp hwf hL
  rw [ite_eq_right h0] at hr
  obtain ⟨v, hvx, hr⟩ := bind_view hr
  split at hr
  · rename_i j
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    have hl := lbr_bvar hwf hvx hx.sat
    have m : Moves P.fe (placeLo s.mode) s.a σ.store s.A σ.store (s.A.copy (s.a - 1) (s.e - 1 - j)) := .copy h.base.wf hin (by omega)
    exact (h.push m (.at m g1 hin (by rw [Area.h_copy h.base.wf hin hin, ite_eq_left rfl]) (by rw [Area.p_copy h.base.wf hin, ite_eq_left rfl])
      (hx.sl j (by omega))) hf).ldisp hwf hL
  · exact wait (by decide) hx.zero hr

/-! ## R3: a variable -/

theorem Base.headed {st : Store} (h : Base P st s) {t M : Handle} {e : Nat} (he : Area.off e < 2 ^ 32) {c u n : Nat} (hc : c ≤ 4096) (hu : u ≤ 4096) :
    Base P st { s with t := t, L := M, e := e, c := c, u := u, n := n } :=
  h.step (.grow (b := s.sb) h.wf (Store.Ext.refl _)) (Nat.le_refl _) rfl h.a (Nat.le_refl _) he hc hu

/-- Another head over the same words. -/
theorem StR.headed {st : Store} (h : StR P st L s) {t M N : Handle} {e : Nat} (he : Area.off e < 2 ^ 32) (hd : Hd P.fe st s.A s.sb (placeLo s.mode) s.A.nx N t e)
    {c u n : Nat} (hc : c ≤ 4096) (hu : u ≤ 4096) : StR P st N { s with t := t, L := M, e := e, c := c, u := u, n := n } :=
  ⟨h.base.step (.grow (b := s.sb) h.base.wf (Store.Ext.refl _)) (Nat.le_refl _) rfl h.base.a (Nat.le_refl _) he hc hu, hd, h.as⟩

theorem RecR.hd {fe : EnvV} {st : Store} {A : Area} {lo bt o : Nat} {X : Expr} (hwf : st.WF) (h : RecR GdS (LvS fe) st A lo bt o X) :
    Hd fe st A lo bt o (A.rl o) (A.rt o) (Area.ix (A.rtop o)) ∧ Area.off (Area.ix (A.rtop o)) < 2 ^ 32 := by
  obtain @⟨_, e, T, T', V, hm, h1, hsat, h2, h3, hV, hg, hb⟩ := h
  have hle : st.lbr (A.rt o) ≤ V.length := (gdS_iff hwf h1 hsat).mp ((gdS_lv h2).mp hg)
  rw [h3, Area.ix_off]
  refine ⟨⟨⟨T, T', h1, h2⟩, hsat, ?_, fun j hj => ⟨_, (hV.get (List.getElem?_eq_getElem (show j < V.length by omega))).2.2⟩⟩, ?_⟩
  · by_cases h0 : V = []
    · subst h0; exact .inl (Nat.le_zero.mp hle)
    · have := hV.length_le h0; omega
  · rw [← h3]; exact (A.rc.getD _ 0#32).isLt

theorem keep_bvar (h : StR P σ.store L s) (hwf : σ.store.WF) {j : Nat} (hv : σ.store.viewE? s.t = some (.bvar j))
    (hr : rBvar s j σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  have hl := lbr_bvar hwf hv h.hd.sat
  obtain ⟨X, hs⟩ := h.hd.sl j (by omega)
  unfold rBvar at hr
  cases hs with
  | node hi h0 h1 hg =>
    rw [ite_eq_left h0] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact (h.headed h.base.e (Clo.hd (.ofDec hwf h1 hg)) h.base.c h.base.u).disp hwf
  | rcd hi h0 hq hp hrec =>
    rw [ite_eq_right (by simpa using h0)] at hr
    have hgx := hrec.good (relOK_safe P.fe).inst
    obtain ⟨hh, he⟩ := hrec.hd hwf
    obtain @⟨_, e, T, T', V, hm, h1, hsat, h2, h3, hV, hg, hb⟩ := hrec
    have hh := hh.mono (lo' := s.sb) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hp)
    by_cases hrh : s.A.rh (s.A.p (s.e - 1 - j)) = 0
    · rw [ite_eq_right (by simpa using hrh)] at hr
      by_cases hrl : s.A.rl (s.A.p (s.e - 1 - j)) = 0
      · rw [ite_eq_left hrl] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        rw [hrl] at hh
        exact (h.headed he hh h.base.c h.base.u).disp hwf
      · rw [ite_eq_right hrl] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        exact (h.headed he hh h.base.c h.base.u).ldisp hwf hrl
    · rw [ite_eq_left hrh] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact (h.headed h.base.e (Clo.hd (.ofDec hwf (hb hrh) hgx)) h.base.c h.base.u).disp hwf

/-! ## R4, R5, R6: a constant -/

theorem isLitH_ok {v : Handle} {b : Bool} (h : M3c.isLitH v σ = .ok (b, σ')) : σ' = σ := by
  unfold M3c.isLitH at h
  obtain ⟨w, σ1, h1, h2⟩ := RM.bind_ok.mp h
  have h3 := (viewE_ok.mp h1).2
  rw [h3] at h2
  cases w <;> exact (RM.pure_ok.mp h2).2

theorem StR.built {st st' : Store} {A' : Area} (h : StR P st L s) (m : Moves P.fe (placeLo s.mode) 0 st s.A st' A') : StR P st' L { s with A := A' } :=
  ⟨h.base.step m (Nat.zero_le _) rfl h.base.a (Nat.le_refl _) h.base.e h.base.c h.base.u,
    (h.hd.moves m (Nat.zero_le _)).mono (Nat.le_refl _) (Nat.le_refl _) m.nx, (h.as.moves m (Nat.zero_le _) (Nat.zero_le _)).mono (Nat.le_refl _) (Nat.le_refl _) m.nx⟩

/-- Another number of steps or unfoldings left. -/
theorem StR.count {st : Store} (h : StR P st L s) {c u n : Nat} (hc : c ≤ 4096) (hu : u ≤ 4096) : StR P st L { s with c := c, u := u, n := n } :=
  h.headed h.base.e h.hd hc hu

theorem StR.clink {st : Store} (hwf : st.WF) (h : StR P st 0 s) {n us : Handle} (hv : st.viewE? s.t = some (.const n us)) : Safe P st .clink s :=
  h.base.safe ⟨h.head hwf, n, us, hv⟩

theorem StR.recr {st : Store} (hwf : st.WF) (h : StR P st 0 s) {n us : Handle} (hv : st.viewE? s.t = some (.const n us)) : Safe P st .recr s :=
  h.base.safe ⟨h.head hwf, n, us, hv⟩

theorem StR.lim {st : Store} (hwf : st.WF) (h : StR P st 0 s) {n us : Handle} (hv : st.viewE? s.t = some (.const n us)) (hu : s.u = 0) : Safe P st .lim s :=
  h.base.safe ⟨h.head hwf, hu, n, us, hv⟩

/-- A slot gets the node that its record has been built to: no reading changes. -/
theorem Moves.fillNode {fe : EnvV} {st : Store} {A : Area} {lo bt hi bt₀ i : Nat} (hwf : st.WF) (hw : A.Wf) (h : Sl fe st A lo bt hi i) (h0 : A.nodeOf i ≠ 0) :
    Moves fe bt₀ 0 st A st (A.fillNode i) := by
  unfold Area.fillNode
  by_cases hz : A.h i = 0
  · rw [ite_eq_left hz]
    unfold Area.nodeOf at h0
    rw [ite_eq_left hz] at h0
    obtain ⟨X, hX⟩ := h
    have hd : st.decodeE (A.rh (A.p i)) = some X := by
      cases hX with
      | node _ g _ _ => exact absurd hz g
      | rcd _ _ _ _ g => obtain @⟨_, _, _, _, _, _, _, _, _, _, _, _, g⟩ := g; exact g h0
    have hin : i < Area.nSlots := by cases hX <;> assumption
    exact .ofKeep (Store.Ext.refl _) (hw.setH _ _) (Nat.le_refl _)
      (fun _ _ => Keep.forceSlot hw hin (dec_bounds hwf hd).2 h0 hd (fun _ _ Y hY => hY.det (relOK_safe fe) hX) _) (fun _ _ _ _ _ _ => rfl)
  · rw [ite_eq_right hz]; exact .refl hw

/-- The slots that the hash of a state fills. -/
theorem askHash_moves {fe : EnvV} {st : Store} {lo bt hi bt₀ a : Nat} (hwf : st.WF) : ∀ (k : Nat) {A : Area} {x : BitVec 64}, A.Wf →
    (∀ i, a ≤ i → i < a + k → Sl fe st A lo bt hi i) → Moves fe bt₀ 0 st A st (askHash st A a k x).1
  | 0, A, x, hw, _ => by unfold askHash; exact .refl hw
  | k + 1, A, x, hw, h => by
    unfold askHash
    split
    · exact .refl hw
    · rename_i h0
      have m : Moves fe bt₀ 0 st A st (A.fillNode (a + k)) := .fillNode hwf hw (h (a + k) (Nat.le_add_right _ _) (by omega)) h0
      split
      · exact m.trans (askHash_moves hwf k m.wf fun i h1 h2 => (h i h1 (by omega)).moves m (Nat.zero_le _) (Nat.zero_le _))
      · exact m

theorem keep_cval (h : StR P σ.store 0 s) (hwf : σ.store.WF) {n us : Handle} (hv : σ.store.viewE? s.t = some (.const n us))
    (hr : rCval P s n σ = .ok ((l', s'), σ')) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rCval at hr
  rw [bind_keptVal] at hr
  cases ho : σ.constVal.get? s.t with
  | none => simp only [ho] at hr; obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.clink hwf hv
  | some v =>
  simp only [ho] at hr
  rw [bind_linkC] at hr
  by_cases h1 : (P.fe.base.findH σ.store n).isNone = true
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  rw [ite_eq_right h1, bind_lbrM] at hr
  by_cases h2 : σ.store.lbr v = 0
  · rw [ite_eq_right (by simpa using h2)] at hr
    have out : ∀ {A : Area}, Moves P.fe (placeLo s.mode) 0 σ.store s.A σ.store A → σ'.store = σ.store → AskOut s v A l' s' → Safe P σ'.store l' s' := fun {A} m e o => by
      rw [e] at hlive ⊢
      have h' := h.built m
      cases o with
      | lim h3 => exact h'.lim hwf hv h3
      | go _ => exact (h'.headed h.base.e (Clo.hd (.ofRange hwf hlive h2)) h.base.c (Nat.le_trans (Nat.sub_le _ _) h.base.u)).disp hwf
      | hit => exact h'.stopT hwf hlive
    split at hr
    · obtain ⟨m, rfl, o⟩ := rAsk_ok hr
      exact out (askHash_moves hwf (s.sb - s.a) h.base.wf fun i h3 h4 => h.as.sl i h3 (by have := h.base.a; omega)) rfl o
    · obtain ⟨rfl, o⟩ := AskOut.ofKept (s := s) (A := s.A) hr
      exact out (.refl h.base.wf) rfl o
  · rw [ite_eq_left h2] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf

/-- A slot that holds a closed node. -/
theorem Sl.holds {fe : EnvV} {st : Store} {A : Area} {lo bt hi i : Nat} {v : Handle} (hwf : st.WF) (hin : i < Area.nSlots) (he : A.h i = v) (hc : Clo st v) :
    Sl fe st A lo bt hi i := by
  obtain ⟨X, hX, hg⟩ := hc.dec
  exact ⟨X, .node hin (by rw [he]; exact (dec_bounds hwf hX).1) (by rw [he]; exact hX) hg⟩

/-- The two arguments, nodes, and nothing else of the area: outside every frame, at a closed head. -/
theorem StR.twoArgs {st st' : Store} {A : Area} {x y : Handle} (hwf : st'.WF) (h : Base P st s) (h0 : s.mode = 0) (h2 : s.sb = s.a + 2) (hn : s.a + 1 < Area.nSlots)
    (hA : A.Wf) (hx : Clo st' x) (hy : Clo st' y) (ht : Clo st' s.t) (hr : s.e0 ≠ 0 → (st'.viewE? s.e0).isSome) : StR P st' 0 { s with A := s.twoArgs A x y } := by
  obtain ⟨X, hX, -⟩ := hx.dec
  obtain ⟨Y, hY, -⟩ := hy.dec
  have w0 : ({ A with nx := Area.recLo } : Area).Wf := ⟨hA.hp, hA.rc, Nat.le_refl _, by show Area.recLo ≤ _; decide, by show Area.recLo % 16 = 0; decide⟩
  have e1 : (s.twoArgs A x y).h s.a = x := by
    unfold MS.twoArgs
    rw [Area.h_setH (w0.setH _ _) hn (dec_bounds hwf hY).2, ite_eq_right (by omega), Area.h_setH w0 (by omega) (dec_bounds hwf hX).2, ite_eq_left rfl]
  have e2 : (s.twoArgs A x y).h (s.a + 1) = y := by
    unfold MS.twoArgs
    rw [Area.h_setH (w0.setH _ _) hn (dec_bounds hwf hY).2, ite_eq_left rfl]
  refine ⟨⟨(w0.setH _ _).setH _ _, h.a, h.sb, h.e, h.c, h.u, h.want, .none (show s.mode ≤ 1 by omega), hr⟩, ht.hd, ⟨h.a, fun i h3 h4 => ?_⟩⟩
  have h3' : s.a ≤ i := h3
  have h4' : i < s.sb := h4
  rcases (show i = s.a ∨ i = s.a + 1 by omega) with rfl | rfl
  · exact .holds hwf (by omega) e1 hx
  · exact .holds hwf hn e2 hy

theorem keep_nat (hF : FnsOK P) (hN : NatExt P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) {n us : Handle} (hv : σ.store.viewE? s.t = some (.const n us)) {q : Nat}
    (hr : rNat P s q σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rNat at hr
  by_cases h1 : s.sb - s.a > 2
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.clink hwf hv
  rw [ite_eq_right h1] at hr
  by_cases h2 : s.sb - s.a < 2
  · rw [ite_eq_left h2] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  rw [ite_eq_right h2] at hr
  by_cases h3 : q > 22
  · rw [ite_eq_left h3] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  rw [ite_eq_right h3] at hr
  by_cases h4 : s.mode = 0
  · rw [ite_eq_right (by simpa using h4)] at hr
    obtain ⟨⟨x, A1⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨⟨y, A2⟩, σ2, f2, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hB1, hc1⟩ := force_slot hF f1 hwf h.base.wf (h.as.sl s.a (Nat.le_refl _) (by omega))
    have m1 := Moves.built hB1 (b := 0)
    have h' := h.built m1
    obtain ⟨hB2, hc2⟩ := force_slot hF f2 hB1.wf hB1.awf (h'.as.sl (s.a + 1) (Nat.le_succ _) (show s.a + 1 < s.sb by omega))
    have h'' := h'.built (Moves.built hB2)
    dsimp only at hr
    rw [giveM_bind] at hr
    obtain ⟨o, σ3, f3, hr⟩ := RM.bind_ok.mp hr
    rw [takeM_bind] at hr
    have hx := hN f3 (by rw [gvS_store]; exact hB2.wf)
    rw [gvS_store, ← tkS_store σ3] at hx
    have hvx : (tkS σ3).store.viewE? s.t = some (.const n us) := viewE_grow hx (viewE_grow (Moves.built hB2 (b := 0)).ext (viewE_grow m1.ext hv))
    split at hr
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      have g2' : s.sb = s.a + 2 := by omega
      have g3' := h.base.sb
      have hx1 := (hc1.grow (Moves.built hB2 (b := 0)).ext).grow hx
      have hx2 := hc2.grow hx
      exact (StR.twoArgs hwf' h.base h4 g2' (by omega) hB2.awf hx1 hx2 (.ofRange hwf' hlive (lbr_const hwf' hvx))
        (run0_grow hx (run0_grow (Moves.built hB2 (b := 0)).ext (run0_grow m1.ext h.base.run0)))).clink hwf' hvx
    · obtain ⟨b, σ4, f4, hr⟩ := RM.bind_ok.mp hr
      have := isLitH_ok f4
      subst this
      cases b
      · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        exact Base.safe ((h''.grow hx).base.headed h.base.e h.base.c h.base.u) ⟨decodeE_isSome hwf' hlive, h4⟩
      · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        exact Base.safe ((h''.grow hx).base.headed h.base.e h.base.c h.base.u) (decodeE_isSome hwf' hlive)
  · rw [ite_eq_left h4] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf

theorem keep_const (hF : FnsOK P) (hN : NatExt P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) {n us : Handle} (hv : σ.store.viewE? s.t = some (.const n us))
    (hr : rConst P s n σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rConst at hr
  by_cases h1 : P.C.num n ≤ 8
  · rw [ite_eq_left h1] at hr; exact keep_cval h hwf hv hr hlive
  rw [ite_eq_right h1] at hr
  by_cases h2 : P.C.num n > 24
  · rw [ite_eq_left h2] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.clink hwf hv
  · rw [ite_eq_right h2] at hr; exact keep_nat hF hN h hwf hv hr hwf' hlive

theorem keep_defnV (h : StR P σ.store 0 s) (hwf : σ.store.WF) {v : Handle}
    (hr : rDefnV s v σ = .ok ((l', s'), σ')) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rDefnV at hr
  rw [bind_lbrM] at hr
  by_cases h1 : σ.store.lbr v = 0
  · rw [ite_eq_right (by simpa using h1)] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact (h.headed h.base.e (Clo.hd (.ofRange hwf hlive h1)) h.base.c h.base.u).disp hwf
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf

theorem decNs_len {st : Store} : ∀ {hs : List Handle} {ks : List Name}, st.decNs hs = some ks → ks.length = hs.length
  | [], ks, h => by simp only [Store.decNs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: as, ks, h => by
    simp only [Store.decNs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨k, -, ks', h2, rfl⟩ := h
    rw [List.length_cons, List.length_cons, decNs_len (st := st) h2]

theorem decodeLs_len {st : Store} {us : Handle} {ls : List Level} {n : Nat} (h : st.decodeLs us = some ls) (h' : st.lsLen? us = some n) : ls.length = n := by
  unfold Store.decodeLs at h
  unfold Store.lsLen? at h'
  cases hv : st.viewLs? us with
  | none => rw [hv] at h; simp at h
  | some hs =>
    rw [hv] at h h'
    simp only [Option.map_some, Option.some.injEq] at h'
    subst h'
    simp only at h
    split at h
    · exact (decodeLList_length h).symm
    · cases h

/-- A definition's own value, its levels still to come from the constant. -/
theorem raw_head (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {n us x : Handle} {cv : CValH} {hint : ReducibilityHint} (hv : σ.store.viewE? s.t = some (.const n us))
    (hl : P.fe.base.findH σ.store n = some (.defnInfo cv x hint)) (hu : σ.store.lsLen? us = some cv.lps.length) (hlive : (σ.store.viewE? x).isSome)
    (h0 : σ.store.lbr x = 0) {A : Area} {lo bt hi e : Nat} : s.t ≠ 0 ∧ Hd P.fe σ.store A lo bt hi s.t x e := by
  obtain ⟨T, hT'⟩ := Option.isSome_iff_exists.mp (decodeE_isSome hwf (t := s.t) (by rw [hv]; rfl))
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp (decodeE_isSome hwf hlive)
  obtain ⟨N, Us, -, hUs, -⟩ := dE_const hv hT'
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (hT.names hl)
  have h1 := (dec_bounds hwf hT').1
  refine ⟨h1, ⟨⟨X, _, hX, .inr ⟨h1, n, us, cv, x, hint, ks, Us, hv, hT.find hl, hks, hUs, ?_, rfl⟩⟩, by rw [h0]; decide, .inl h0,
    fun j hj => by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)⟩⟩
  rw [decNs_len hks, decodeLs_len hUs hu]

theorem keep_defnX (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {n us x : Handle} {cv : CValH}
    {hint : ReducibilityHint} (hv : σ.store.viewE? s.t = some (.const n us)) (hl : P.fe.base.findH σ.store n = some (.defnInfo cv x hint))
    (hu : σ.store.lsLen? us = some cv.lps.length) (hr : rDefnX P s x σ = .ok ((l', s'), σ')) (hx : σ.store.Ext σ'.store) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  have copy : ∀ {τ : RState}, (M3c.constValH P.fe s.t >>= fun v => rDefnV s v) τ = .ok ((l', s'), σ') → Safe P σ'.store l' s' := by
    intro τ hr
    obtain ⟨v, σ1, -, hr⟩ := RM.bind_ok.mp hr
    have hs : σ1 = σ' := by
      unfold rDefnV at hr
      rw [bind_lbrM] at hr
      split at hr <;> exact (out_ok hr).2.2
    subst hs
    exact keep_defnV (h.grow hx) hwf' hr hlive
  unfold rDefnX at hr
  rw [bind_hasLPM, bind_lbrM] at hr
  by_cases h1 : σ.store.hasLP x = true ∧ σ.store.lbr x = 0
  · rw [ite_eq_left h1] at hr
    obtain ⟨b, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    have hs := hF.askRaw f1
    cases b
    · exact copy hr
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      rw [hs] at hlive ⊢
      obtain ⟨g1, g2⟩ := raw_head (s := s) hwf hT hv hl hu hlive h1.2 (A := s.A) (lo := s.sb) (bt := placeLo s.mode) (hi := s.A.nx) (e := s.e)
      exact (h.headed (M := s.t) h.base.e g2 h.base.c h.base.u).ldisp hwf g1
  · rw [ite_eq_right h1] at hr
    exact copy hr

theorem keep_defn (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {n us x : Handle} {cv : CValH}
    {hint : ReducibilityHint} (hv : σ.store.viewE? s.t = some (.const n us)) (hl : P.fe.base.findH σ.store n = some (.defnInfo cv x hint))
    (hr : rDefn P s us cv x σ = .ok ((l', s'), σ')) (hx : σ.store.Ext σ'.store) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rDefn at hr
  obtain ⟨m, hm, hr⟩ := bind_lsLen hr
  by_cases h1 : m = cv.lps.length
  · rw [ite_eq_right (by simpa using h1)] at hr
    subst h1
    by_cases h2 : s.u = 0
    · rw [ite_eq_left h2] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.lim hwf hv h2
    rw [ite_eq_right h2] at hr
    dsimp only at hr
    have h' := h.count (c := s.c) (u := s.u - 1) (n := s.n) h.base.c (Nat.le_trans (Nat.sub_le _ _) h.base.u)
    rw [bind_keptVal] at hr
    cases ho : σ.constVal.get? s.t with
    | some v =>
      simp only [ho] at hr
      have hs : σ = σ' := by
        unfold rDefnV at hr
        rw [bind_lbrM] at hr
        split at hr <;> exact (out_ok hr).2.2
      subst hs
      exact keep_defnV h' hwf hr hlive
    | none =>
      simp only [ho] at hr
      exact keep_defnX hF h' hwf hT hv hl hm hr hx hwf' hlive
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf

theorem keep_clink (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store)
    (hr : rClink P s σ = .ok ((l', s'), σ')) (hx : σ.store.Ext σ'.store) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rClink at hr
  obtain ⟨v, hv, hr⟩ := bind_view hr
  split at hr
  · rename_i n us
    rw [bind_linkC] at hr
    generalize hl : P.fe.base.findH σ.store n = o at hr
    split at hr
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
    · exact keep_defn hF h hwf hT hv hl hr hx hwf' hlive
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.recr hwf hv
    · split at hr
      · split at hr
        · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
        · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
      · split at hr
        · rename_i hm
          obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
          refine h.base.safe ⟨h.head hwf, fun h1 => ?_, n, us, hv⟩
          rcases hm with hm | hm
          · omega
          · rw [h.base.want h1] at hm; cases hm
        · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
  · cases hr

theorem keep_lim (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store)
    (hr : rLim P s σ = .ok ((l', s'), σ')) (hx : σ.store.Ext σ'.store) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rLim at hr
  obtain ⟨v, hv, hr⟩ := bind_view hr
  split at hr
  · rename_i n us
    by_cases h1 : s.mode = 1
    · rw [ite_eq_right (by simpa using h1)] at hr
      by_cases h2 : s.a = s.sb
      · rw [ite_eq_left h2] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
      rw [ite_eq_right h2] at hr
      by_cases h3 : 8 ≤ P.C.num n
      · rw [ite_eq_left h3] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
      rw [ite_eq_right h3, bind_linkC] at hr
      generalize hl : P.fe.base.findH σ.store n = o at hr
      split at hr
      · rename_i cv x hint
        by_cases h4 : rankOf hint ≤ P.rank
        · rw [ite_eq_left h4] at hr
          obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
        rw [ite_eq_right h4] at hr
        obtain ⟨m, hm, hr⟩ := bind_lsLen hr
        by_cases h5 : m = cv.lps.length
        · rw [ite_eq_right (by simpa using h5)] at hr
          subst h5
          by_cases h6 : s.c = 0
          · rw [ite_eq_left h6] at hr
            obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
          rw [ite_eq_right h6] at hr
          dsimp only at hr
          have h' := h.count (c := s.c - 1) (u := s.u) (n := s.n) (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
          rw [bind_keptVal] at hr
          cases ho : σ.constVal.get? s.t with
          | some v =>
            simp only [ho] at hr
            have hs : σ = σ' := by
              unfold rDefnV at hr
              rw [bind_lbrM] at hr
              split at hr <;> exact (out_ok hr).2.2
            subst hs
            exact keep_defnV h' hwf hr hlive
          | none =>
            simp only [ho] at hr
            exact keep_defnX hF h' hwf hT hv hl hm hr hx hwf' hlive
        · rw [ite_eq_left h5] at hr
          obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
      · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
    · rw [ite_eq_left h1] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  · cases hr

/-! ## Blocks of slots -/

theorem copied_dn {A : Area} (hw : A.Wf) {i j n i' j' : Nat} (hi : i' = i + n) (hj : j' = j + n) (h : n ≠ 0 → i + n ≤ Area.nSlots ∧ j + n ≤ Area.nSlots ∧ (j ≤ i ∨ i + n ≤ j)) :
    Area.Copied A (A.copyDown i' j' n) i j n := by
  subst hi; subst hj
  by_cases h0 : n = 0
  · subst h0; exact .refl hw i j
  · obtain ⟨h1, h2, h3⟩ := h h0
    exact Area.copied_down n hw h1 h2 h3

theorem Moves.copied {fe : EnvV} {st : Store} {A A' : Area} {bt b i j n : Nat} (c : Area.Copied A A' i j n) (hb : i + n ≤ b) : Moves fe bt b st A st A' :=
  .slots c.wf c.rc c.nx fun k hk hk' => ⟨c.hOut k hk (by omega), c.pOut k hk (by omega)⟩

theorem Sl.copied {fe : EnvV} {st : Store} {A A' : Area} {lo bt hi b i j n m k q : Nat} (c : Area.Copied A A' i j n) (hb : i + n ≤ b) (hl : b ≤ lo) (hm : m < n)
    (hk : k = i + m) (hq : q = j + m) (hn : k < Area.nSlots) (h : Sl fe st A lo bt hi q) : Sl fe st A' lo bt hi k := by
  subst hk; subst hq
  exact .at (Moves.copied (bt := 0) c hb) hl hn (c.h m hm) (c.p m hm) h

/-! ## R8: lambdas -/

theorem lam_body {st : Store} (hwf : st.WF) {t ty b : Handle} (hd : (st.decodeE t).isSome) (hv : st.viewE? t = some (.lam ty b)) (hs : st.lbr t < satLbr) :
    (st.decodeE b).isSome ∧ st.lbr b < satLbr ∧ st.lbr b ≤ st.lbr t + 1 := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨-, -, F, B, -, hB, -⟩ := dE_lam hv hT
  have h1 := lbr_lam hwf hv
  have h2 := (lbr_spec hwf hB).1
  unfold lbrPred at h1
  refine ⟨by rw [hB]; rfl, ?_, ?_⟩ <;> split at h1 <;> omega

theorem let_parts {st : Store} (hwf : st.WF) {t ty v b : Handle} (hd : (st.decodeE t).isSome) (hv : st.viewE? t = some (.letE ty v b)) (hs : st.lbr t < satLbr) :
    ((st.decodeE b).isSome ∧ st.lbr b < satLbr ∧ st.lbr b ≤ st.lbr t + 1) ∧ (st.decodeE v).isSome ∧ st.lbr v ≤ st.lbr t := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨-, -, -, F, X, B, -, hX, hB, -⟩ := dE_letE hv hT
  have h1 := lbr_let hwf hv
  have h2 := (lbr_spec hwf hB).1
  unfold lbrPred at h1
  refine ⟨⟨by rw [hB]; rfl, ?_, ?_⟩, by rw [hX]; rfl, ?_⟩ <;> split at h1 <;> omega

theorem peelTo_ok (hwf : σ.store.WF) : ∀ {n : Nat} {t : Handle} {e : Nat} {t' : Handle} {e' : Nat}, peelTo n t e σ = .ok ((t', e'), σ') →
    (σ.store.decodeE t).isSome → σ.store.lbr t < satLbr →
    σ = σ' ∧ e ≤ e' ∧ e' ≤ e + n ∧ (σ.store.decodeE t').isSome ∧ σ.store.lbr t' < satLbr ∧ σ.store.lbr t' ≤ σ.store.lbr t + (e' - e)
  | 0, t, e, t', e', hr, h1, h2 => by
    obtain ⟨h3, h4⟩ := RM.pure_ok.mp hr
    cases h3
    exact ⟨h4.symm, Nat.le_refl _, Nat.le_refl _, h1, h2, Nat.le_add_right _ _⟩
  | n + 1, t, e, t', e', hr, h1, h2 => by
    unfold peelTo at hr
    obtain ⟨v, hv, hr⟩ := bind_view hr
    split at hr
    · obtain ⟨g1, g2, g3⟩ := lam_body hwf h1 hv h2
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := peelTo_ok hwf hr g1 g2
      exact ⟨k1, by omega, by omega, k4, k5, by omega⟩
    · obtain ⟨h3, h4⟩ := RM.pure_ok.mp hr
      cases h3
      exact ⟨h4.symm, Nat.le_refl _, by omega, h1, h2, Nat.le_add_right _ _⟩

theorem Hd.some {fe : EnvV} {st : Store} {A : Area} {lo bt hi e : Nat} {t : Handle} (h : Hd fe st A lo bt hi L t e) : (st.decodeE t).isSome := by
  obtain ⟨T, T', h1, -⟩ := h.dec
  rw [h1]; rfl

/-- The environment's end. -/
theorem Hd.top_le {fe : EnvV} {st : Store} {A : Area} {lo bt hi e : Nat} {t : Handle} (h : Hd fe st A lo bt hi L t e) (h0 : st.lbr t ≠ 0) : e ≤ Area.nSlots := by
  have := (h.sl 0 (by omega)).lt
  omega

/-- A head from its slots. -/
theorem Hd.mk' {fe : EnvV} {st : Store} {A A' : Area} {lo bt hi e lo' bt' hi' e' : Nat} {t b : Handle} (h : Hd fe st A lo bt hi L t e) (hb : (st.decodeE b).isSome)
    (hs : st.lbr b < satLbr) (ht : st.lbr b = 0 ∨ lo' + st.lbr b ≤ e') (hl : ∀ j, j < st.lbr b → Sl fe st A' lo' bt' hi' (e' - 1 - j)) : Hd fe st A' lo' bt' hi' L b e' := by
  obtain ⟨T, T', -, h2⟩ := h.dec
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨B', hB'⟩ := lvS_any h2 B
  exact ⟨⟨B, B', hB, hB'⟩, hs, ht, hl⟩

theorem keep_lamStep {next : Lab} {no full : MS → RM Next} (h : StR P σ.store L s) (hwf : σ.store.WF)
    (hNext : ∀ {s2 : MS}, StR P σ.store L s2 → s2.L = s.L → Safe P σ.store next s2)
    (hNo : no s σ = .ok ((l', s'), σ') → Safe P σ'.store l' s')
    (hFull : ∀ {s2 : MS}, Base P σ.store s2 → Hd P.fe σ.store s2.A 0 (placeLo s2.mode) s2.A.nx L s2.t s2.e →
      As P.fe σ.store s2.A 0 (placeLo s2.mode) s2.A.nx s2.sb s2.a → s2.L = s.L → full s2 σ = .ok ((l', s'), σ') → Safe P σ'.store l' s')
    (hr : lamStep next s no full σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  unfold lamStep at hr
  rw [bind_lbrM] at hr
  generalize hn : σ.store.lbr s.t = n at hr
  have hsl := h.hd.sl
  have htop := h.hd.top
  rw [hn] at hsl htop
  by_cases h1 : n ≠ 0 ∧ s.a < n
  · rw [ite_eq_left h1] at hr; exact hNo hr
  rw [ite_eq_right h1] at hr
  obtain ⟨⟨t, e⟩, σ1, hp, hr⟩ := RM.bind_ok.mp hr
  dsimp only at hr
  obtain ⟨rfl, k1, k2, k3, k4, k5⟩ := peelTo_ok hwf hp h.hd.some h.hd.sat
  rw [hn] at k5
  have hna : n ≤ s.a := by omega
  have c1 : Area.Copied s.A (s.A.copyDown s.a s.e n) (s.a - n) (s.e - n) n := copied_dn h.base.wf (by omega) (by omega) fun h0 => by
    have := h.hd.top_le (by rw [hn]; exact h0)
    exact ⟨by omega, by omega, .inr (by omega)⟩
  have m1 : Moves P.fe (placeLo s.mode) s.a σ.store s.A σ.store (s.A.copyDown s.a s.e n) := .copied c1 (by omega)
  have nx1 : (s.A.copyDown s.a s.e n).nx = s.A.nx := c1.nx
  have hd1 : Hd P.fe σ.store (s.A.copyDown s.a s.e n) (s.a - n) (placeLo s.mode) (s.A.copyDown s.a s.e n).nx L t e := by
    refine h.hd.mk' k3 k4 (.inr (by omega)) fun j hj => ?_
    rw [nx1]
    by_cases hi : s.a ≤ e - 1 - j
    · exact ((h.as.sl _ hi (by omega)).moves m1 g1 hi).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
    · exact ((hsl (n - 1 - (e - 1 - j - (s.a - n))) (by omega)).copied c1 (b := s.a) (by omega) g1 (m := e - 1 - j - (s.a - n)) (by omega) (by omega) (by omega)
        (by omega)).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have he : Area.off e < 2 ^ 32 := off_lt32 (by omega)
  by_cases h2 : e = s.sb
  · rw [ite_eq_left h2] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact hNext ⟨h.base.step m1 g1 rfl (Nat.le_refl _) (show s.a - n ≤ s.sb by omega) he h.base.c h.base.u, hd1,
      ⟨Nat.le_refl _, fun i h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩⟩ rfl
  rw [ite_eq_right h2] at hr
  by_cases h3 : s.a - n < s.sb - e
  · rw [ite_eq_left h3] at hr
    refine hFull (s2 := { s with A := s.A.copyDown s.a s.e n, t := t, e := e, a := e }) (h.base.step m1 g1 rfl (show e ≤ s.sb by omega) (Nat.le_refl _) he h.base.c h.base.u) (hd1.mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _))
      ⟨show e ≤ s.sb by omega, fun i h1 h2 => ?_⟩ rfl hr
    have h1' : e ≤ i := h1
    show Sl P.fe σ.store (s.A.copyDown s.a s.e n) 0 (placeLo s.mode) (s.A.copyDown s.a s.e n).nx i
    rw [nx1]
    exact ((h.as.sl i (by omega) h2).moves m1 g1 (by omega)).mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)
  · rw [ite_eq_right h3] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    have c2 : Area.Copied (s.A.copyDown s.a s.e n) ((s.A.copyDown s.a s.e n).copyDown (s.a - n) s.sb (s.sb - e)) (s.a - n - (s.sb - e)) e (s.sb - e) :=
      copied_dn c1.wf (by omega) (by omega) fun _ => ⟨by omega, by omega, .inr (by omega)⟩
    have m2 : ∀ {bt : Nat}, Moves P.fe bt (s.a - n) σ.store (s.A.copyDown s.a s.e n) σ.store ((s.A.copyDown s.a s.e n).copyDown (s.a - n) s.sb (s.sb - e)) :=
      .copied c2 (by omega)
    refine hNext ⟨h.base.step (m1.trans (m2.up (by omega))) g1 rfl (show s.a - n - (s.sb - e) ≤ s.a - n by omega) (show s.a - n ≤ s.sb by omega) he h.base.c h.base.u,
      (hd1.moves (m2 (bt := 0)) (Nat.le_refl _)).mono (Nat.le_refl _) (Nat.le_refl _) (m2 (bt := 0)).nx, ⟨show s.a - n - (s.sb - e) ≤ s.a - n by omega, fun i h1 h2 => ?_⟩⟩ rfl
    have h1' : s.a - n - (s.sb - e) ≤ i := h1
    have h2' : i < s.a - n := h2
    have hs := (h.as.sl (e + (i - (s.a - n - (s.sb - e)))) (by omega) (by omega)).moves m1 g1 (by omega)
    show Sl P.fe σ.store ((s.A.copyDown s.a s.e n).copyDown (s.a - n) s.sb (s.sb - e)) (s.a - n) (placeLo s.mode)
      ((s.A.copyDown s.a s.e n).copyDown (s.a - n) s.sb (s.sb - e)).nx i
    rw [c2.nx, nx1]
    exact (hs.mono (lo' := s.a - n) (by omega) (Nat.le_refl _) (Nat.le_refl _)).copied c2 (b := s.a - n) (by omega) (Nat.le_refl _)
      (m := i - (s.a - n - (s.sb - e))) (by omega) (by omega) rfl (by omega)

theorem keep_lam (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hr : rLam s σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  unfold rLam at hr
  by_cases h1 : s.a = s.sb
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
  rw [ite_eq_right h1] at hr
  by_cases h2 : s.c = 0
  · rw [ite_eq_left h2] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  rw [ite_eq_right h2] at hr
  have h' := h.count (c := s.c - 1) (u := s.u) (n := s.n) (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
  refine keep_lamStep h' hwf (fun h2 _ => h2.disp hwf) (fun hr => ?_) (fun hb hh ha _ hr => ?_) hr
  · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h'.hand hwf
  · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact hb.safe (hh.headR hwf ha)

theorem keep_llam (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store)
    (hr : rLlam P s σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  unfold rLlam at hr
  by_cases h1 : s.a = s.sb
  · rw [ite_eq_left h1] at hr; exact keep_lconv hF h hL hwf hT hr
  rw [ite_eq_right h1] at hr
  by_cases h2 : s.c = 0
  · rw [ite_eq_left h2] at hr; exact keep_lconv hF h hL hwf hT hr
  rw [ite_eq_right h2] at hr
  have h' := h.count (c := s.c - 1) (u := s.u) (n := s.n) (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
  refine keep_lamStep h' hwf (fun {s2} h2 e => ?_) (fun hr => keep_lconv (s := { s with c := s.c - 1 }) hF h' hL hwf hT hr) (fun {s2} hb hh ha e hr => ?_) hr
  · have e' : s2.L = s.L := e
    exact StR.ldisp hwf (by rw [e']; exact h2) (by rw [e']; exact hL)
  · have e' : s2.L = s.L := e
    obtain ⟨v, σ1, h1, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    rw [e'] at h1
    obtain ⟨w', hx, -, hv, -⟩ := lv_head hF h1 hwf hT hL hb.wf hh
    have hb' := (hb.grow hx).headed (t := v) (M := s2.L) hb.e hb.c hb.u (n := s2.n)
    exact Base.safe hb' (Hd.headR w' hv (ha.moves (Moves.grow (bt := 0) (b := 0) hb.wf hx) (Nat.zero_le _) (Nat.zero_le _)))

/-! ## R9: a let -/

theorem keep_letStep {next : Lab} (h : StR P σ.store L s) {A0 : Area} {n : Nat} {b : Handle} (hn : σ.store.lbr s.t = n)
    (m0 : Moves P.fe (placeLo s.mode) s.a σ.store s.A σ.store A0) (hv : Sl P.fe σ.store A0 s.sb (placeLo s.mode) A0.nx (s.a - 1))
    (hroom : s.sb - s.a + 1 + n ≤ s.a) (hb1 : (σ.store.decodeE b).isSome) (hb2 : σ.store.lbr b < satLbr) (hb3 : σ.store.lbr b ≤ n + 1) :
    StR P σ.store L (letStep next s A0 n b).2 := by
  obtain ⟨g1, g2, g3⟩ := h.le
  have hsl := h.hd.sl
  have htop := h.hd.top
  rw [hn] at hsl htop
  have c1 : Area.Copied A0 (A0.copyDown (s.a - 1) s.e n) (s.a - 1 - n) (s.e - n) n := copied_dn m0.wf (by omega) (by omega) fun h0 => by
    have := h.hd.top_le (by rw [hn]; exact h0)
    exact ⟨by omega, by omega, .inr (by omega)⟩
  have m1 : ∀ {bt : Nat}, Moves P.fe bt (s.a - 1) σ.store A0 σ.store (A0.copyDown (s.a - 1) s.e n) := .copied c1 (by omega)
  have c2 : Area.Copied (A0.copyDown (s.a - 1) s.e n) ((A0.copyDown (s.a - 1) s.e n).copyDown (s.a - 1 - n) s.sb (s.sb - s.a)) (s.a - 1 - n - (s.sb - s.a)) s.a
      (s.sb - s.a) := copied_dn c1.wf (by omega) (by omega) fun _ => ⟨by omega, by omega, .inr (by omega)⟩
  have m2 : ∀ {bt : Nat}, Moves P.fe bt (s.a - 1 - n) σ.store (A0.copyDown (s.a - 1) s.e n) σ.store
      ((A0.copyDown (s.a - 1) s.e n).copyDown (s.a - 1 - n) s.sb (s.sb - s.a)) := .copied c2 (by omega)
  have hnx : ((A0.copyDown (s.a - 1) s.e n).copyDown (s.a - 1 - n) s.sb (s.sb - s.a)).nx = A0.nx := c2.nx.trans c1.nx
  refine ⟨h.base.step ((m0.trans (m1.up (by omega))).trans (m2.up (by omega))) g1 rfl (show s.a - 1 - n - (s.sb - s.a) ≤ s.a - 1 - n by omega)
    (show s.a - 1 - n ≤ s.sb by omega) (off_lt32 (show s.a ≤ Area.nSlots by omega)) h.base.c h.base.u, h.hd.mk' hb1 hb2 (.inr (show s.a - 1 - n + σ.store.lbr b ≤ s.a by omega)) fun j hj' => ?_,
    ⟨show s.a - 1 - n - (s.sb - s.a) ≤ s.a - 1 - n by omega, fun i h1 h2 => ?_⟩⟩
  · have hj : j < σ.store.lbr b := hj'
    show Sl P.fe σ.store ((A0.copyDown (s.a - 1) s.e n).copyDown (s.a - 1 - n) s.sb (s.sb - s.a)) (s.a - 1 - n) (placeLo s.mode)
      ((A0.copyDown (s.a - 1) s.e n).copyDown (s.a - 1 - n) s.sb (s.sb - s.a)).nx (s.a - 1 - j)
    rw [hnx]
    refine Sl.moves (m2 (bt := 0)) (Nat.le_refl _) (by omega) ?_
    by_cases hj0 : j = 0
    · subst hj0
      exact (hv.moves (m1 (bt := 0)) (by omega) (Nat.le_refl _)).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
    · exact (((hsl (j - 1) (by omega)).moves m0 g1 (by omega)).mono (Nat.le_refl _) (Nat.le_refl _) m0.nx |>.copied c1 (b := s.a - 1) (by omega) (by omega) (m := n - j) (by omega)
        (by omega) (by omega) (by omega)).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
  · have h1' : s.a - 1 - n - (s.sb - s.a) ≤ i := h1
    have h2' : i < s.a - 1 - n := h2
    show Sl P.fe σ.store ((A0.copyDown (s.a - 1) s.e n).copyDown (s.a - 1 - n) s.sb (s.sb - s.a)) (s.a - 1 - n) (placeLo s.mode)
      ((A0.copyDown (s.a - 1) s.e n).copyDown (s.a - 1 - n) s.sb (s.sb - s.a)).nx i
    rw [hnx]
    have hs := (((h.as.sl (s.a + (i - (s.a - 1 - n - (s.sb - s.a)))) (by omega) (by omega)).moves m0 g1 (by omega)).moves (m1 (bt := 0)) (by omega) (by omega)).mono
      (lo' := s.a - 1 - n) (by omega) (Nat.le_refl _) m0.nx
    exact hs.copied c2 (b := s.a - 1 - n) (by omega) (Nat.le_refl _) (m := i - (s.a - 1 - n - (s.sb - s.a))) (by omega) (by omega) rfl (by omega)

theorem keep_let (h : StR P σ.store 0 s) (hwf : σ.store.WF) {ty v b : Handle} (hv : σ.store.viewE? s.t = some (.letE ty v b))
    (hr : rLet s v b σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨⟨b1, b2, b3⟩, v1, v2⟩ := let_parts hwf h.hd.some hv h.hd.sat
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp v1
  have hvh := h.hd.part hX v2
  unfold rLet at hr
  rw [bind_lbrM] at hr
  by_cases h1 : (!letRoom s (σ.store.lbr s.t)) = true ∨ s.c = 0
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  rw [ite_eq_right h1, bind_lbrM] at hr
  obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
  have hrm : letRoom s (σ.store.lbr s.t) = true := by
    cases hq : letRoom s (σ.store.lbr s.t)
    · exact absurd (.inl (by rw [hq]; rfl)) h1
    · rfl
  simp only [letRoom, Bool.and_eq_true, decide_eq_true_eq] at hrm
  have hin : s.a - 1 < Area.nSlots := by omega
  have h' := h.count (c := s.c - 1) (u := s.u) (n := s.n) (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
  by_cases h0 : σ.store.lbr v = 0
  · rw [ite_eq_left h0]
    exact (keep_letStep h' rfl (.setH h.base.wf hin (show s.a - 1 < s.a by omega) (hvh.lt32 hwf)) (.node hwf h.base.wf hin (hvh.clo hwf h0)) hrm.1 b1 b2 b3).disp hwf
  · rw [ite_eq_right h0]
    exact (keep_letStep h' rfl (.pushRec h.base.wf hrm.2 hin (show s.a - 1 < s.a by omega) (hvh.lt32 hwf) g3 (by decide) h.base.fr.place)
      (.pushRec hwf h.base.wf hrm.2 hin (show s.a - 1 < s.sb by omega) g3 h.base.fr.place hvh) hrm.1 b1 b2 b3).disp hwf

theorem keep_llet (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {ty v b : Handle}
    (hv : σ.store.viewE? s.t = some (.letE ty v b)) (hr : rLlet P s v b σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨⟨b1, b2, b3⟩, v1, v2⟩ := let_parts hwf h.hd.some hv h.hd.sat
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp v1
  have hvh := h.hd.part hX v2
  have hLt : s.L < 2 ^ 32 := by obtain ⟨T, T', -, h2⟩ := h.hd.dec; exact lvS_lt hwf h2
  unfold rLlet at hr
  rw [bind_lbrM] at hr
  by_cases h1 : (!letRoom s (σ.store.lbr s.t)) = true ∨ s.c = 0
  · rw [ite_eq_left h1] at hr; exact keep_lconv hF h hL hwf hT hr
  rw [ite_eq_right h1, bind_hasLPM, bind_lbrM] at hr
  obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
  have hrm : letRoom s (σ.store.lbr s.t) = true := by
    cases hq : letRoom s (σ.store.lbr s.t)
    · exact absurd (.inl (by rw [hq]; rfl)) h1
    · rfl
  simp only [letRoom, Bool.and_eq_true, decide_eq_true_eq] at hrm
  have hin : s.a - 1 < Area.nSlots := by omega
  have h' := h.count (c := s.c - 1) (u := s.u) (n := s.n) (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
  by_cases h0 : (!σ.store.hasLP v) = true ∧ σ.store.lbr v = 0
  · rw [ite_eq_left h0]
    exact StR.ldisp hwf (keep_letStep h' rfl (.setH h.base.wf hin (show s.a - 1 < s.a by omega) (hvh.lt32 hwf)) (.node hwf h.base.wf hin (hvh.clo hwf h0.2)) hrm.1 b1 b2 b3) hL
  · rw [ite_eq_right h0]
    by_cases hlp : σ.store.hasLP v = true
    · rw [ite_eq_left hlp]
      exact StR.ldisp hwf (keep_letStep h' rfl (.pushRec h.base.wf hrm.2 hin (show s.a - 1 < s.a by omega) (hvh.lt32 hwf) g3 hLt h.base.fr.place)
        (.pushRec hwf h.base.wf hrm.2 hin (show s.a - 1 < s.sb by omega) g3 h.base.fr.place hvh) hrm.1 b1 b2 b3) hL
    · rw [ite_eq_right hlp]
      exact StR.ldisp hwf (keep_letStep h' rfl (.pushRec h.base.wf hrm.2 hin (show s.a - 1 < s.a by omega) (hvh.lt32 hwf) g3 (by decide) h.base.fr.place)
        (.pushRec hwf h.base.wf hrm.2 hin (show s.a - 1 < s.sb by omega) g3 h.base.fr.place hvh.zero) hrm.1 b1 b2 b3) hL

/-! ## R7: a recursor -/

theorem Sl.ofClo {fe : EnvV} {st : Store} {A : Area} {lo bt hi i : Nat} (hwf : st.WF) (hi' : i < Area.nSlots) (h : Clo st (A.h i)) : Sl fe st A lo bt hi i := by
  obtain ⟨T, hT, hg⟩ := h.dec
  exact ⟨T, .node hi' (dec_bounds hwf hT).1 hT hg⟩

theorem clo_app {st : Store} (hwf : st.WF) {m f x : Handle} (hv : st.viewE? m = some (.app f x)) (h0 : st.lbr m = 0) : Clo st f ∧ Clo st x := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (decodeE_isSome hwf (t := m) (by rw [hv]; rfl))
  obtain ⟨-, -, F, X, hF, hX, -⟩ := dE_app hv hT
  have h1 := lbr_app hwf hv
  obtain ⟨v1, g1⟩ := dE_view hF
  obtain ⟨v2, g2⟩ := dE_view hX
  exact ⟨.ofRange hwf (by rw [g1]; rfl) (by omega), .ofRange hwf (by rw [g2]; rfl) (by omega)⟩

theorem putFields_ok (hwf : σ.store.WF) : ∀ {n : Nat} {A : Area} {i : Nat} {m : Handle} {A' : Area}, putFields A i m n σ = .ok (A', σ') → A.Wf → n ≤ i →
    i ≤ Area.nSlots → σ.store.lbr m = 0 →
    σ = σ' ∧ A'.Wf ∧ A'.rc = A.rc ∧ A'.nx = A.nx ∧ (∀ k, k < Area.nSlots → k < i - n ∨ i ≤ k → A'.h k = A.h k ∧ A'.p k = A.p k) ∧
      ∀ k, i - n ≤ k → k < i → Clo σ.store (A'.h k)
  | 0, A, i, m, A', hr, hw, _, _, _ => by
    obtain ⟨rfl, h2⟩ := RM.pure_ok.mp hr
    exact ⟨h2.symm, hw, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun k h1 h2 => by omega⟩
  | n + 1, A, i, m, A', hr, hw, h1, h2, h0 => by
    unfold putFields at hr
    obtain ⟨v, hv, hr⟩ := bind_view hr
    split at hr
    · rename_i f x
      obtain ⟨hf, hx⟩ := clo_app hwf hv h0
      have hx32 : x < 2 ^ 32 := by obtain ⟨T, hT, -⟩ := hx.dec; exact (dec_bounds hwf hT).2
      have hin : i - 1 < Area.nSlots := by omega
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := putFields_ok hwf hr (hw.setH _ _) (by omega) (by omega) hf.lbr
      refine ⟨g1, g2, g3, g4, fun k hk hk' => ?_, fun k k1 k2 => ?_⟩
      · obtain ⟨e1, e2⟩ := g5 k hk (by omega)
        rw [e1, e2, Area.h_setH hw hin hx32, ite_eq_right (by omega), Area.p_setH hin]
        exact ⟨rfl, rfl⟩
      · by_cases hk : k = i - 1
        · subst hk
          rw [(g5 (i - 1) hin (.inr (Nat.le_refl _))).1, Area.h_setH hw hin hx32, ite_eq_left rfl]
          exact hx
        · exact g6 k (by omega) (by omega)
    · cases hr

/-- A closed head goes on, any other one is handed over. -/
theorem keep_enter (hwf : σ.store.WF) (hb : Base P σ.store s) (ha : As P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a)
    (hr : rEnter s σ = .ok ((l', s'), σ')) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rEnter at hr
  rw [bind_lbrM] at hr
  by_cases h0 : σ.store.lbr s.t = 0
  · rw [ite_eq_left h0] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact StR.disp hwf ⟨hb, Clo.hd (.ofRange hwf hlive h0), ha⟩
  · rw [ite_eq_right h0] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact hb.safe ⟨decodeE_isSome hwf hlive, (ha.mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)).argsR rfl⟩

theorem enter_store (hr : rEnter s σ = .ok ((l', s'), σ')) : σ = σ' := by
  unfold rEnter at hr
  rw [bind_lbrM] at hr
  split at hr <;> exact (out_ok hr).2.2

theorem keep_fire (h : StR P σ.store 0 s) (hwf : σ.store.WF) {m p nf : Nat} {body major : Handle} (hm : m ≤ s.sb - s.a) (hp : p ≤ m)
    (h0 : σ.store.lbr major = 0) (hr : rFire s m p body major nf σ = .ok ((l', s'), σ')) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  unfold rFire at hr
  rw [bind_lbrM] at hr
  by_cases h1 : p + nf < σ.store.lbr body ∨ min s.sb (s.a + (p + nf)) < p + nf + (s.sb - (s.a + m)) ∨ s.c = 0
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
  rw [ite_eq_right h1] at hr
  obtain ⟨A3, σ1, hf, hr⟩ := RM.bind_ok.mp hr
  generalize hb : min (s.sb - (p + nf)) s.a = b at hf hr
  generalize hrest : s.sb - (s.a + m) = rest at h1 hf hr
  have c1 : Area.Copied s.A (s.A.copyDown b s.sb rest) (b - rest) (s.a + m) rest := copied_dn h.base.wf (by omega) (by omega) fun _ => ⟨by omega, by omega, .inr (by omega)⟩
  generalize s.A.copyDown b s.sb rest = A1 at c1 hf
  have c2 : Area.Copied A1 (if b = s.a then A1 else A1.copyUp b s.a p) b s.a p := by
    split
    · rename_i hbe; subst hbe; exact .same c1.wf _ _
    · exact Area.copied_up p c1.wf (by omega) (by omega) (.inl (by omega))
  generalize (if b = s.a then A1 else A1.copyUp b s.a p) = A2 at c2 hf
  obtain ⟨rfl, w3, rc3, nx3, k3, f3⟩ := putFields_ok hwf hf c2.wf (by omega) (by omega) h0
  obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
  have m1 : ∀ {bt : Nat}, Moves P.fe bt s.sb σ.store s.A σ.store A1 := .copied c1 (by omega)
  have m1' : ∀ {bt : Nat}, Moves P.fe bt b σ.store s.A σ.store A1 := .copied c1 (by omega)
  have m2 : ∀ {bt : Nat}, Moves P.fe bt s.sb σ.store A1 σ.store A2 := .copied c2 (by omega)
  have m3 : ∀ {bt : Nat}, Moves P.fe bt s.sb σ.store A2 σ.store A3 := .slots w3 rc3 nx3 fun k hk hk' => k3 k hk (by omega)
  have hnx : A3.nx = s.A.nx := nx3.trans (c2.nx.trans c1.nx)
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp (decodeE_isSome hwf hlive)
  refine StR.disp hwf ⟨h.base.step ((m1.trans m2).trans m3) (Nat.le_refl _) rfl (show b - rest ≤ b by omega) (show b ≤ s.sb by omega)
    (off_lt32 (show b + (p + nf) ≤ Area.nSlots by omega)) (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u,
    ⟨⟨B, B, hB, .inl ⟨rfl, rfl⟩⟩, show σ.store.lbr body < satLbr by simp only [Area.nSlots] at g2; unfold satLbr; omega,
      .inr (show b + σ.store.lbr body ≤ b + (p + nf) by omega), fun j hj' => ?_⟩, ⟨show b - rest ≤ b by omega, fun i i1' i2' => ?_⟩⟩
  · have hj : j < σ.store.lbr body := hj'
    show Sl P.fe σ.store A3 b (placeLo s.mode) A3.nx (b + (p + nf) - 1 - j)
    by_cases hjn : j < nf
    · exact .ofClo hwf (by omega) (f3 _ (by omega) (by omega))
    · have hs := (h.as.sl (s.a + (p + nf - 1 - j)) (by omega) (by omega)).moves (m1' (bt := 0)) (by omega) (by omega)
      have hs2 := hs.copied c2 (b := s.sb) (by omega) (Nat.le_refl _) (m := p + nf - 1 - j) (k := b + (p + nf) - 1 - j) (by omega) (by omega) rfl (by omega)
      obtain ⟨e1, e2⟩ := k3 (b + (p + nf) - 1 - j) (by omega) (by omega)
      rw [hnx]
      exact (hs2.at (m3 (bt := 0)) (Nat.le_refl _) (by omega) e1 e2).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
  · have i1 : b - rest ≤ i := i1'
    have i2 : i < b := i2'
    show Sl P.fe σ.store A3 b (placeLo s.mode) A3.nx i
    have hs := (h.as.sl (s.a + m + (i - (b - rest))) (by omega) (by omega)).copied c1 (b := s.sb) (by omega) (Nat.le_refl _) (m := i - (b - rest)) (k := i)
      (by omega) (by omega) rfl (by omega)
    have hs2 := hs.at (m2 (bt := 0)) (Nat.le_refl _) (by omega) (c2.hOut i (by omega) (by omega)) (c2.pOut i (by omega) (by omega))
    obtain ⟨e1, e2⟩ := k3 i (by omega) (by omega)
    rw [hnx]
    exact (hs2.at (m3 (bt := 0)) (Nat.le_refl _) (by omega) e1 e2).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)

theorem forceAll_ok (hF : FnsOK P) {lo bt hi : Nat} : ∀ {n : Nat} {A : Area} {i : Nat} {r : List Handle × Area} {σ : RState}, forceAll P A i n σ = .ok (r, σ') → σ.store.WF →
    A.Wf → (∀ k, i ≤ k → k < i + n → Sl P.fe σ.store A lo bt hi k) → Built GdS (LvS P.fe) bt A σ r.2 σ'
  | 0, A, i, r, σ, hr, hwf, hw, _ => by
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact .refl hwf hw
  | n + 1, A, i, r, σ, hr, hwf, hw, hs => by
    unfold forceAll at hr
    obtain ⟨⟨x, A1⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨⟨xs, A2⟩, σ2, f2, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    obtain ⟨hB, -⟩ := force_slot hF f1 hwf hw (hs i (Nat.le_refl _) (by omega))
    exact hB.trans (relOK_safe P.fe) (forceAll_ok (n := n) (A := A1) (i := i + 1) (r := (xs, A2)) hF f2 hB.wf hB.awf fun k h1 h2 => (hs k (by omega) (by omega)).moves (Moves.built hB) (Nat.zero_le _) (Nat.zero_le _))

theorem keep_recOld (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) {n us : Handle} (hv : σ.store.viewE? s.t = some (.const n us)) {c vs : Handle} {ci : CInfoH}
    {m : Nat} (hm : m ≤ s.sb - s.a) (hr : rRecOld P s c vs ci m σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) :
    Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  unfold rRecOld at hr
  obtain ⟨⟨xs, A1⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
  have hB := forceAll_ok hF f1 hwf h.base.wf fun k h1 h2 => h.as.sl k h1 (by omega)
  dsimp only at hB
  obtain ⟨o, σ2, f2, hr⟩ := RM.bind_ok.mp hr
  have hx := hF.iotaRec f2 hB.wf
  have h' := (h.built (Moves.built hB)).grow hx
  have he : Area.off (s.a + m) < 2 ^ 32 := off_lt32 (by omega)
  cases o with
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    have hvx : σ2.store.viewE? s.t = some (.const n us) := viewE_grow hx (viewE_grow (Moves.built hB (b := 0)).ext hv)
    exact (h'.headed he (Clo.hd (.ofRange hwf' hlive (lbr_const hwf' hvx))) h.base.c h.base.u).stop hwf'
  | some r =>
    dsimp only at hr
    have hb2 : Base P σ2.store { s with A := A1, t := r, e := s.a + m, a := s.a + m, c := s.c - 1 } :=
      h'.base.step (.grow (b := s.sb) h'.base.wf (Store.Ext.refl _)) (Nat.le_refl _) rfl (show s.a + m ≤ s.sb by omega) (Nat.le_refl _) he
        (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
    have ha2 : As P.fe σ2.store A1 s.sb (placeLo s.mode) A1.nx s.sb (s.a + m) := ⟨by omega, fun i h1 h2 => h'.as.sl i (Nat.le_trans (Nat.le_add_right _ _) h1) h2⟩
    by_cases h0 : s.c = 0
    · rw [ite_eq_left h0] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact hb2.safe ⟨decodeE_isSome hwf' hlive, (ha2.mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)).argsR rfl⟩
    · rw [ite_eq_right h0] at hr
      have hs := enter_store hr
      subst hs
      exact keep_enter hwf' hb2 ha2 hr hlive

/-- The store under the sixteenth meeting. -/
theorem rHotMake_ok (hF : FnsOK P) {m i : Nat} {v : Unit} (h : rHotMake P s m i σ = .ok (v, σ')) (hwf : σ.store.WF) : σ.store.Ext σ'.store ∧ σ'.store.WF := by
  have same : ∀ {i v : Nat} {u : Unit} {τ τ' : RState}, putHotV i v τ = .ok (u, τ') → τ'.store = τ.store := fun h => by cases h; rfl
  have stay : ∀ {i v : Nat} {u : Unit} {τ τ' : RState}, τ.store.WF → putHotV i v τ = .ok (u, τ') → τ.store.Ext τ'.store ∧ τ'.store.WF := fun hw h => by
    rw [same h]; exact ⟨Store.Ext.refl _, hw⟩
  unfold rHotMake at h
  split at h
  · cases h; exact ⟨Store.Ext.refl _, hwf⟩
  rw [bind_get] at h
  split at h
  · cases h; exact ⟨Store.Ext.refl _, hwf⟩
  split at h
  · cases h; exact ⟨Store.Ext.refl _, hwf⟩
  split at h
  · exact stay hwf h
  obtain ⟨p, σ1, h1, h⟩ := RM.bind_ok.mp h
  obtain ⟨x1, w1⟩ := hF.apps h1 hwf
  rw [bind_get] at h
  split at h
  · obtain ⟨x2, w2⟩ := stay w1 h; exact ⟨x1.trans x2, w2⟩
  obtain ⟨o, σ2, h2, h⟩ := RM.bind_ok.mp h
  obtain ⟨x2, w2⟩ := hF.head h2 w1
  split at h
  · obtain ⟨x3, w3⟩ := stay w2 h; exact ⟨(x1.trans x2).trans x3, w3⟩
  · obtain ⟨_, σ3, h3, h⟩ := RM.bind_ok.mp h
    obtain ⟨x3, w3⟩ := stay w2 h3
    obtain ⟨x4, w4⟩ := hF.keepHead h w3
    exact ⟨((x1.trans x2).trans x3).trans x4, w4⟩

theorem rHot_ok (hF : FnsOK P) {mI : Nat} {o : Option Next} (h : rHot P s mI σ = .ok (o, σ')) (hwf : σ.store.WF) : σ.store.Ext σ'.store ∧ σ'.store.WF := by
  have done : ∀ {τ : RState}, (pure none : RM (Option Next)) τ = .ok (o, σ') → σ'.store = τ.store := fun h => by cases h; rfl
  unfold rHot at h
  split at h
  · rw [done h]; exact ⟨Store.Ext.refl _, hwf⟩
  dsimp only at h
  split at h
  · rw [done h]; exact ⟨Store.Ext.refl _, hwf⟩
  obtain ⟨v, -, h⟩ := bind_view h
  split at h
  · split at h
    · rw [done h]; exact ⟨Store.Ext.refl _, hwf⟩
    rw [bind_get] at h
    split at h
    · obtain ⟨_, σ1, h1, h⟩ := RM.bind_ok.mp h
      have e : σ1.store = σ.store := by cases h1; rfl
      rw [done h, e]; exact ⟨Store.Ext.refl _, hwf⟩
    split at h
    · obtain ⟨_, σ1, h1, h⟩ := RM.bind_ok.mp h
      have e : σ1.store = σ.store := by cases h1; rfl
      rw [done h, e]; exact ⟨Store.Ext.refl _, hwf⟩
    split at h
    · obtain ⟨_, σ1, h1, h⟩ := RM.bind_ok.mp h
      obtain ⟨x1, w1⟩ := rHotMake_ok hF h1 hwf
      rw [done h]; exact ⟨x1, w1⟩
    · rw [(rHotHit_ok h).1]; exact ⟨Store.Ext.refl _, hwf⟩
  · rw [done h]; exact ⟨Store.Ext.refl _, hwf⟩

/-- The next link's nodes: the form is a node of the range 0; the argument holds no variable but the first. -/
theorem chainNext_live (hwf : σ.store.WF) {Q g x : Handle} (h0 : σ.store.lbr Q = 0) (h : chainNext P Q σ = .ok (some (g, x), σ')) :
    (σ.store.viewE? g).isSome ∧ σ.store.lbr g = 0 ∧ (σ.store.viewE? x).isSome ∧ σ.store.lbr x ≤ 1 := by
  obtain ⟨-, hh⟩ := chainNext_read h
  obtain ⟨ty, b, H, f, y, ty', b', g1, g2, g3, g4, g5, g6, g7, g8⟩ := hh g x rfl
  have e1 := lbr_lam hwf g1
  have e2 := lbr_app hwf g2
  refine ⟨by rw [g6]; rfl, g8, ?_, ?_⟩
  · have := decodeE_isSome hwf (t := b) (by rw [g2]; rfl)
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp this
    obtain ⟨-, -, F, X, -, hX, -⟩ := dE_app g2 hB
    cases hv : σ.store.viewE? x with
    | none => rw [Store.decodeE.eq_def, hv] at hX; simp at hX
    | some _ => rfl
  · have h1 : lbrPred (σ.store.lbr b) = 0 := by omega
    have h2 : σ.store.lbr b ≤ 1 := by
      revert h1; unfold lbrPred; split
      · intro h; exact absurd h (by decide)
      · intro h; omega
    omega

/-- **One link more**: the state behind it stands as the one before. -/
theorem keep_link (hwf : σ.store.WF) (hb : Base P σ.store s) (ha : As P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a) (h1 : s.sb - s.a = 1) (h2 : 1 < s.a)
    (h3 : s.A.room = true) {g x : Handle} (hx : (σ.store.viewE? x).isSome) (hx1 : σ.store.lbr x ≤ 1) (hr : chainPush s g x σ = .ok (s', σ')) :
    Base P σ.store s' ∧ As P.fe σ.store s'.A s'.sb (placeLo s'.mode) s'.A.nx s'.sb s'.a := by
  have g3 := hb.sb
  have hin : s.a - 1 < Area.nSlots := by omega
  have hp := hb.fr.place
  have hy : Sl P.fe σ.store s.A s.a (placeLo s.mode) s.A.nx s.a := (ha.sl s.a (Nat.le_refl _) (by omega)).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have he : Area.off (s.a + 1) < 2 ^ 32 := by unfold Area.off; unfold Area.nSlots at g3; omega
  have hX : Hd P.fe σ.store s.A s.a (placeLo s.mode) s.A.nx 0 x (s.a + 1) := by
    obtain ⟨X, hd⟩ := Option.isSome_iff_exists.mp (decodeE_isSome hwf hx)
    refine ⟨⟨X, X, hd, .inl ⟨rfl, rfl⟩⟩, by unfold satLbr; omega, by omega, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hy
  have fin : ∀ {A' : Area}, Moves P.fe (placeLo s.mode) s.a σ.store s.A σ.store A' → Sl P.fe σ.store A' s.a (placeLo s.mode) A'.nx (s.a - 1) →
      s' = { s with t := g, e := s.a + 1, sb := s.a, a := s.a - 1, A := A' } →
      Base P σ.store s' ∧ As P.fe σ.store s'.A s'.sb (placeLo s'.mode) s'.A.nx s'.sb s'.a := fun {A'} m hs e => by
    subst e
    refine ⟨hb.step m (by omega) rfl (Nat.sub_le _ _) (by show s.a ≤ s.sb; omega) he hb.c hb.u, ⟨Nat.sub_le _ _, fun i i1 i2 => ?_⟩⟩
    have i1 : s.a - 1 ≤ i := i1
    have i2 : i < s.a := i2
    obtain rfl : i = s.a - 1 := by omega
    exact hs
  rcases chainPush_cases hr with ⟨h0, e⟩ | ⟨j, hv, e⟩ | e
  · have hc : Clo σ.store x := .ofRange hwf hx h0
    exact fin (.setH hb.wf hin (by omega) (hX.lt32 hwf)) (.node hwf hb.wf hin hc) e
  · have m : Moves P.fe (placeLo s.mode) s.a σ.store s.A σ.store (s.A.copy (s.a - 1) s.a) := .copy hb.wf hin (by omega)
    exact fin m (.at m (Nat.le_refl _) hin (by rw [Area.h_copy hb.wf hin hin, ite_eq_left rfl]) (by rw [Area.p_copy hb.wf hin, ite_eq_left rfl]) hy) e
  · exact fin (.pushRec hb.wf h3 hin (by omega) (hX.lt32 hwf) he (by decide) hp) (.pushRec hwf hb.wf h3 hin (by omega) he hp hX) e

/-- **A chain**: its end stands. -/
theorem keep_chain (hwf : σ.store.WF) {c : Nat} {r : Next} (h : ChainTo P σ c s r) (hb : Base P σ.store s) (hc : c ≤ 4096) (h0 : σ.store.lbr s.t = 0)
    (ha : As P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a) (hlive : (σ.store.viewE? r.2.t).isSome) : Safe P σ.store r.1 r.2 := by
  induction h with
  | @last s =>
    exact Base.safe ⟨hb.wf, hb.a, hb.sb, hb.e, Nat.zero_le _, hb.u, hb.want, hb.fr, hb.run0⟩
      ⟨decodeE_isSome hwf hlive, (ha.mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)).argsR rfl⟩
  | @stay c s =>
    exact StR.disp hwf ⟨⟨hb.wf, hb.a, hb.sb, hb.e, by show c ≤ 4096; omega, hb.u, hb.want, hb.fr, hb.run0⟩, Clo.hd (.ofRange hwf hlive h0), ha⟩
  | link h1 h2 h3 h4 h5 _ ih =>
    obtain ⟨-, g2, g3, g4⟩ := chainNext_live hwf h0 h4
    obtain ⟨k1, k2⟩ := keep_link hwf hb ha h1 h2 h3 g3 g4 h5
    obtain ⟨-, A', rfl⟩ := chainPush_read h5
    exact ih k1 (by omega) g2 k2 hlive

/-- **A hit**: the kept form in the place of the recursor and its arguments. -/
theorem keep_hotHit (h : StR P σ.store 0 s) (hwf : σ.store.WF) {m : Nat} {p : Handle} (hm : m ≤ s.sb - s.a) (hr : rHotHit P s m p σ = .ok (some (l', s'), σ'))
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨rfl, h1⟩ := rHotHit_ok hr
  obtain ⟨q, -, -, -, h0, -, e⟩ := h1 _ rfl
  have hb : Base P σ'.store { s with t := q, a := s.a + m } :=
    h.base.step (.grow (b := s.sb) h.base.wf (Store.Ext.refl _)) (Nat.le_refl _) rfl (show s.a + m ≤ s.sb by omega) (Nat.le_refl _) g3 h.base.c h.base.u
  have ha : As P.fe σ'.store s.A s.sb (placeLo s.mode) s.A.nx s.sb (s.a + m) := ⟨by omega, fun i h1 h2 => h.as.sl i (Nat.le_trans (Nat.le_add_right _ _) h1) h2⟩
  exact keep_chain hwf (rChain_to e).2 hb h.base.c h0 ha hlive

/-- The recursor's own way. -/
theorem keep_recY (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) {n us : Handle} (hv : σ.store.viewE? s.t = some (.const n us)) {cv : CValH} {mI rP : Nat}
    {isK : Bool} {rules : List RecRuleH} (h2 : ¬ s.sb - s.a < mI + 1) (hr : rRecY P s n us cv mI rP isK rules σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  unfold rRecY at hr
  dsimp only at hr
  obtain ⟨⟨x, A1⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hB, -⟩ := force_slot hF f1 hwf h.base.wf (h.as.sl (s.a + mI) (by omega) (by omega))
  dsimp only at hr hB
  obtain ⟨o, σ2, f2, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hx, w2⟩ := hF.iota f2 hB.wf
  have h' := (h.built (Moves.built hB)).grow hx
  have hvx : σ2.store.viewE? s.t = some (.const n us) := viewE_grow hx (viewE_grow (Moves.built hB (b := 0)).ext hv)
  cases o with
  | no => obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h'.stop w2
  | ask => exact keep_recOld hF h' w2 hvx (show mI + 1 ≤ s.sb - s.a by omega) hr hwf' hlive
  | fire body major nf =>
    dsimp only at hr
    rw [bind_lbrM] at hr
    by_cases h3 : σ2.store.lbr major = 0
    · rw [ite_eq_right (by simpa using h3)] at hr
      exact keep_fire h' w2 (show mI + 1 ≤ s.sb - s.a by omega) (Nat.min_le_right _ _) h3 hr hlive
    · rw [ite_eq_left h3] at hr
      exact keep_recOld hF h' w2 hvx (show mI + 1 ≤ s.sb - s.a by omega) hr hwf' hlive

theorem keep_rec (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF)
    (hr : rRecr P s σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  unfold rRecr at hr
  obtain ⟨v, hv, hr⟩ := bind_view hr
  split at hr
  · rename_i n us
    rw [bind_linkC] at hr
    generalize hl : P.fe.base.findH σ.store n = o at hr
    split at hr
    · rename_i cv mI rP isK rules
      unfold rRec at hr
      obtain ⟨q, hq, hr⟩ := bind_lsLen hr
      by_cases h1 : q = cv.lps.length
      · rw [ite_eq_right (by simpa using h1)] at hr
        by_cases h2 : s.sb - s.a < mI + 1
        · rw [ite_eq_left h2] at hr
          obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
        rw [ite_eq_right h2] at hr
        obtain ⟨o, σ1, f1, hr⟩ := RM.bind_ok.mp hr
        cases o with
        | some r =>
          obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
          obtain ⟨-, p, f2⟩ := rHot_some f1
          exact keep_hotHit h hwf (show mI + 1 ≤ s.sb - s.a by omega) f2 hlive
        | none =>
          obtain ⟨hx, w1⟩ := rHot_ok hF f1 hwf
          exact keep_recY hF (h.grow hx) w1 (viewE_grow hx hv) h2 hr hwf' hlive
      · rw [ite_eq_left h1] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
    · cases hr
  · cases hr

/-! ## R1, R15: rounds, the ends -/

theorem keep_round (hwf : σ.store.WF) (hw : s.A.Wf) (hc : Clo σ.store s.t) (hm : s.mode = 0) (h0 : s.e0 ≠ 0 → (σ.store.viewE? s.e0).isSome) :
    Safe P σ.store .disp (rRound s) := by
  have hnx : ({ s.A with nx := Area.recLo } : Area).Wf := ⟨hw.hp, hw.rc, Nat.le_refl _, show Area.recLo ≤ Area.recHi + 16 by decide, show Area.recLo % 16 = 0 by decide⟩
  refine StR.disp hwf ⟨⟨hnx, Nat.le_refl _, Nat.le_refl _, show Area.off Area.nSlots < 2 ^ 32 by decide, Nat.le_refl _, Nat.le_refl _, fun h => ?_, .none (show s.mode ≤ 1 by omega), h0⟩, hc.hd,
    ⟨Nat.le_refl _, fun i h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩⟩
  have h' : s.mode = 1 := h
  omega

theorem mkApp_ok (hwf : σ.store.WF) {t x r : Handle} (ht : (σ.store.decodeE t).isSome) (hx : Clo σ.store x) (hr : Red.mkApp t x σ = .ok (r, σ')) :
    σ'.store.WF ∧ σ.store.Ext σ'.store ∧ (σ'.store.decodeE r).isSome ∧ (σ.store.lbr t = 0 → Clo σ'.store r) := by
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp (show Red.runW (·.internE (.app t x)) σ = .ok (r, σ') from hr)
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨X, hX, -⟩ := hx.dec
  have hk : σ.store.KidsOK (.e (.app t x)) := ⟨by rw [hT]; rfl, by rw [hX]; rfl⟩
  obtain ⟨w', hxt, hn, -⟩ := intern_spec hwf hk hi
  have hv : st'.viewE? r = some (.app t x) := by unfold Store.viewE?; rw [hn]
  have hs : (st'.viewE? r).isSome := by rw [hv]; rfl
  refine ⟨w', hxt, decodeE_isSome w' hs, fun h0 => .ofRange w' hs ?_⟩
  rw [lbr_app w' hv, lbr_ext hxt hT, lbr_ext hxt hX, h0, hx.lbr]
  rfl

/-- One argument given back. -/
theorem keep_give (hF : FnsOK P) (hwf : σ.store.WF) (hb : Base P σ.store s) (ht : (σ.store.decodeE s.t).isSome)
    (ha : As P.fe σ.store s.A 0 (placeLo s.mode) s.A.nx s.sb s.a) {o : Option MS} (hr : rGive P s σ = .ok (o, σ')) :
    match o with
    | none => σ = σ'
    | some s2 => σ'.store.WF ∧ Base P σ'.store s2 ∧ (σ'.store.decodeE s2.t).isSome ∧ As P.fe σ'.store s2.A 0 (placeLo s2.mode) s2.A.nx s2.sb s2.a ∧
        (σ.store.lbr s.t = 0 → Clo σ'.store s2.t) := by
  unfold rGive at hr
  by_cases h1 : s.a = s.sb
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, h2⟩ := RM.pure_ok.mp hr
    exact h2.symm
  rw [ite_eq_right h1] at hr
  have := hb.a
  obtain ⟨⟨x, A1⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hB, hc⟩ := force_slot hF f1 hwf hb.wf (ha.sl s.a (Nat.le_refl _) (by omega))
  dsimp only at hr hB hc
  obtain ⟨t, σ2, f2, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
  have m := Moves.built hB (b := 0)
  have hT1 := decodeE_ext m.ext hT
  obtain ⟨w2, hx, hd, hcl⟩ := mkApp_ok hB.wf (by rw [hT1]; rfl) hc f2
  have m2 : Moves P.fe (placeLo s.mode) 0 σ.store s.A σ'.store A1 := m.trans (.grow hB.awf hx)
  refine ⟨w2, hb.step m2 (Nat.zero_le _) rfl (show s.a + 1 ≤ s.sb by omega) (Nat.le_refl _) hb.e hb.c hb.u, hd, ⟨show s.a + 1 ≤ s.sb by omega, fun i h1 h2 => ?_⟩,
    fun h0 => hcl (by rw [lbr_ext m.ext hT]; exact h0)⟩
  exact ((ha.sl i (Nat.le_trans (Nat.le_succ _) h1) h2).moves m2 (Nat.zero_le _) (Nat.zero_le _)).mono (Nat.le_refl _) (Nat.le_refl _) m2.nx

theorem keep_old (hwf' : σ'.store.WF) (hb : Base P σ.store s) (hm : s.mode = 0) (hx : σ.store.Ext σ'.store)
    (hr : rOld P s σ = .ok ((l', s'), σ')) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rOld at hr
  by_cases h0 : s.n = 0
  · rw [ite_eq_left h0] at hr; cases hr
  rw [ite_eq_right h0] at hr
  dsimp only at hr
  have hb' := hb.grow hx
  rw [giveM_bind] at hr
  obtain ⟨e1, σ1, -, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨o, σ2, -, hr⟩ := RM.bind_ok.mp hr
  cases o with
  | some v =>
    dsimp only at hr
    rw [takeM_bind] at hr
    obtain ⟨b, σ3, -, hr⟩ := RM.bind_ok.mp hr
    cases b
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact Base.safe (hb'.headed hb.e hb.c hb.u) ⟨decodeE_isSome hwf' hlive, hm⟩
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact Base.safe (hb'.headed hb.e hb.c hb.u) (decodeE_isSome hwf' hlive)
  | none =>
    dsimp only at hr
    obtain ⟨o, σ3, -, hr⟩ := RM.bind_ok.mp hr
    cases o
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok (takeM_bind.symm.trans hr)
      exact Base.safe (hb'.headed hb.e hb.c hb.u) (decodeE_isSome hwf' hlive)
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok (takeM_bind.symm.trans hr)
      exact Base.safe (hb'.headed hb.e hb.c hb.u) ⟨decodeE_isSome hwf' hlive, hm⟩

/-! ## R11: an open projection -/

theorem TabOK.grow {fe : EnvV} {st st' : Store} (h : TabOK fe st) (hx : st.Ext st') (hd : st'.decl = st.decl) : TabOK fe st' := by
  have e : ∀ n, fe.base.findH st' n = fe.base.findH st n := fun n => by unfold EnvT.findH Store.declOf; rw [hd]
  refine ⟨fun h1 => h.find (by rw [← e]; exact h1), fun {n cv x hint} h1 => ?_⟩
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (h.names (by rw [← e]; exact h1))
  rw [SharedL.decNs_ext hx hks]; rfl

theorem Moves.levels {fe : EnvV} {st st' : Store} {A : Area} {bt o : Nat} {v : Handle} {T T' : Expr} (hw : A.Wf) (hx : st.Ext st') (hm : A.Made o) (hbt : bt ≤ o)
    (h1 : st.decodeE (A.rt o) = some T) (h2 : LvS fe st (A.rl o) T T') (hv : st'.decodeE v = some T') (hs : st'.lbr v < satLbr) (hv32 : v < 2 ^ 32) :
    Moves fe bt 0 st A st' ((A.setR o 0 v).setR o 3 0) := by
  have hle : o ≤ Area.recHi := by have := hm.hi; have := hw.hi; omega
  have w1 := hw.setR o 0 v
  have key : ∀ o' k, Area.recLo ≤ o' → o' % 16 = 0 → k < 4 → ((A.setR o 0 v).setR o 3 0).r o' k = if o = o' ∧ 3 = k then 0 else if o = o' ∧ 0 = k then v else A.r o' k := by
    intro o' k g1 g2 g3
    rw [Area.r_setR w1 hm.lo hle hm.al g1 g2 (by omega) g3 (by decide), Area.r_setR hw hm.lo hle hm.al g1 g2 (by omega) g3 hv32]
  have mk : ∀ {lo bt' o1 e : Nat} {T1 T1' : Expr} {V : List Expr}, A.Made o1 → st.decodeE (A.rt o1) = some T1 → st.lbr (A.rt o1) < satLbr →
      LvS fe st (A.rl o1) T1 T1' → A.rtop o1 = Area.off e → GdS V.length T1' → (A.rh o1 ≠ 0 → st.decodeE (A.rh o1) = some (T1'.instantiateList V)) →
      EnvR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' o1 e V → RecR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' o1 (T1'.instantiateList V) := by
    intro lo bt' o1 e T1 T1' V hm1 g1 gs g2 g3 hg hb ih
    have k0 : ((A.setR o 0 v).setR o 3 0).rt o1 = if o = o1 then v else A.rt o1 := by
      unfold Area.rt; rw [key o1 0 hm1.lo hm1.al (by omega)]; simp
    have k1 : ((A.setR o 0 v).setR o 3 0).rtop o1 = A.rtop o1 := by unfold Area.rtop; rw [key o1 1 hm1.lo hm1.al (by omega)]; simp
    have k2 : ((A.setR o 0 v).setR o 3 0).rh o1 = A.rh o1 := by unfold Area.rh; rw [key o1 2 hm1.lo hm1.al (by omega)]; simp
    have k3 : ((A.setR o 0 v).setR o 3 0).rl o1 = if o = o1 then 0 else A.rl o1 := by
      unfold Area.rl; rw [key o1 3 hm1.lo hm1.al (by omega)]; simp
    have hb' : ((A.setR o 0 v).setR o 3 0).rh o1 ≠ 0 → st'.decodeE (((A.setR o 0 v).setR o 3 0).rh o1) = some (T1'.instantiateList V) := by
      rw [k2]; exact fun h0 => decodeE_ext hx (hb h0)
    have hmade : ((A.setR o 0 v).setR o 3 0).Made o1 := ⟨hm1.lo, hm1.hi, hm1.al⟩
    by_cases ho : o = o1
    · subst ho
      rw [ite_eq_left rfl] at k0 k3
      obtain rfl : T1 = T := Option.some.inj (g1.symm.trans h1)
      obtain rfl : T1' = T' := (relOK_safe fe).det g2 h2
      exact .mk (T := T1') hmade (by rw [k0]; exact hv) (by rw [k0]; exact hs) (by rw [k3]; exact .inl ⟨rfl, rfl⟩) (by rw [k1]; exact g3) ih hg hb'
    · rw [ite_eq_right ho] at k0 k3
      exact .mk (T := T1) hmade (by rw [k0]; exact decodeE_ext hx g1) (by rw [k0, lbr_ext hx g1]; exact gs) (by rw [k3]; exact (relOK_safe fe).ext _ _ _ _ _ hx g2)
        (by rw [k1]; exact g3) ih hg hb'
  have eh : ∀ i, ((A.setR o 0 v).setR o 3 0).h i = A.h i := fun _ => rfl
  have ep : ∀ i, ((A.setR o 0 v).setR o 3 0).p i = A.p i := fun _ => rfl
  have nd : ∀ {lo bt' hi i : Nat} {X : Expr}, i < Area.nSlots → A.h i ≠ 0 → st.decodeE (A.h i) = some X → GdS 0 X →
      SlotR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi i X :=
    fun hn h0 h1 hg => .node hn (by rw [eh]; exact h0) (by rw [eh]; exact decodeE_ext hx h1) hg
  have rd : ∀ {lo bt' hi i : Nat} {X : Expr}, i < Area.nSlots → A.h i = 0 → bt' ≤ A.p i → A.p i < hi → RecR GdS (LvS fe) st A lo bt' (A.p i) X →
      RecR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' (A.p i) X → SlotR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi i X :=
    fun hn h0 hq hp _ ih => .rcd hn (by rw [eh]; exact h0) (by rw [ep]; exact hq) (by rw [ep]; exact hp) (by rw [ep]; exact ih)
  refine ⟨hx, w1.setR o 3 0, Nat.le_refl _, fun {lo bt' hi i X} _ _ h => ?_, fun {lo bt' o1 X} _ h => ?_, fun o' k g1 g2 g3 g4 => ?_⟩
  · exact SlotR.rec (motive_1 := fun hi i X _ => SlotR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi i X)
      (motive_2 := fun q X _ => RecR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' q X) (motive_3 := fun hi e V _ => EnvR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi e V)
      nd (fun {hi i X} hn h0 hq hp hr ih => rd (lo := lo) (bt' := bt') (hi := hi) (i := i) (X := X) hn h0 hq hp hr ih)
      (fun hm h1 h0 h2 h3 _ hg hb ih => mk hm h1 h0 h2 h3 hg hb ih) .nil
      (fun he hl _ _ ih ihE => .cons he hl ih ihE) h
  · exact RecR.rec (motive_1 := fun hi i X _ => SlotR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi i X)
      (motive_2 := fun q X _ => RecR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' q X) (motive_3 := fun hi e V _ => EnvR GdS (LvS fe) st' ((A.setR o 0 v).setR o 3 0) lo bt' hi e V)
      nd (fun {hi i X} hn h0 hq hp hr ih => rd (lo := lo) (bt' := bt') (hi := hi) (i := i) (X := X) hn h0 hq hp hr ih)
      (fun hm h1 h0 h2 h3 _ hg hb ih => mk hm h1 h0 h2 h3 hg hb ih) .nil
      (fun he hl _ _ ih ihE => .cons he hl ih ihE) h
  · rw [key o' k g1 g2 g4, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem followVar_ok (hF : FnsOK P) (s₀ : Handle) (e₀ : Nat) : ∀ (A : Area) (x : Handle) (e : Nat) (σ : RState) (v : Area × Handle × Nat × Bool) (σ' : RState),
    followVar P A s₀ e₀ x e σ = .ok (v, σ') → ∀ (lo bt hi : Nat), σ.store.WF → A.Wf → TabOK P.fe σ.store → Hd P.fe σ.store A lo bt hi 0 s₀ e₀ → Area.off e₀ < 2 ^ 32 →
      Hd P.fe σ.store A lo bt hi 0 x e → Area.off e < 2 ^ 32 →
      σ'.store.WF ∧ Moves P.fe bt 0 σ.store A σ'.store v.1 ∧ v.1.nx = A.nx ∧ Hd P.fe σ'.store v.1 lo bt hi 0 v.2.1 v.2.2.1 ∧ Area.off v.2.2.1 < 2 ^ 32 ∧
        (v.2.2.2 = true → Clo σ'.store v.2.1) := by
  refine followVar.fixpoint_induct P s₀ e₀ (fun f => ∀ (A : Area) (x : Handle) (e : Nat) (σ : RState) (v : Area × Handle × Nat × Bool) (σ' : RState),
    f A x e σ = .ok (v, σ') → ∀ (lo bt hi : Nat), σ.store.WF → A.Wf → TabOK P.fe σ.store → Hd P.fe σ.store A lo bt hi 0 s₀ e₀ → Area.off e₀ < 2 ^ 32 →
      Hd P.fe σ.store A lo bt hi 0 x e → Area.off e < 2 ^ 32 →
      σ'.store.WF ∧ Moves P.fe bt 0 σ.store A σ'.store v.1 ∧ v.1.nx = A.nx ∧ Hd P.fe σ'.store v.1 lo bt hi 0 v.2.1 v.2.2.1 ∧ Area.off v.2.2.1 < 2 ^ 32 ∧
        (v.2.2.2 = true → Clo σ'.store v.2.1)) (RM.admissible_runs3 _) ?_
  intro f ih A x e σ v σ' hr lo bt hi hwf hw hT h0 he0 hx he
  obtain ⟨w, hvx, hr⟩ := bind_view hr
  split at hr
  · rename_i j
    have hl := lbr_bvar hwf hvx hx.sat
    obtain ⟨X, hs⟩ := hx.sl j (by omega)
    dsimp only at hr
    cases hs with
    | node hi' g0 g1 gg =>
      rw [ite_eq_left g0] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hwf, .refl hw, rfl, Clo.hd (.ofDec hwf g1 gg), he0, fun _ => .ofDec hwf g1 gg⟩
    | rcd hi' g0 hq hp hrec =>
      rw [ite_eq_right (by simpa using g0)] at hr
      have hgx := hrec.good (relOK_safe P.fe).inst
      obtain ⟨hh, he'⟩ := hrec.hd hwf
      have hh := hh.mono (lo' := lo) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hp)
      obtain @⟨_, e1, T, T', V, hm, h1, hsat, h2, h3, hV, hg, hb⟩ := hrec
      by_cases hrh : A.rh (A.p (e - 1 - j)) = 0
      · rw [ite_eq_right (by simpa using hrh)] at hr
        by_cases hrl : A.rl (A.p (e - 1 - j)) = 0
        · rw [ite_eq_right (by simpa using hrl)] at hr
          rw [hrl] at hh
          exact ih _ _ _ _ _ _ hr lo bt hi hwf hw hT h0 he0 hh he'
        · rw [ite_eq_left hrl] at hr
          obtain ⟨u, σ1, f1, hr⟩ := RM.bind_ok.mp hr
          obtain ⟨w1, hxt, hd, hu⟩ := hF.lv f1 hwf hT h1 hsat hrl h2
          have hu32 := (dec_bounds w1 hu).2
          have hgn : GdS V.length T' := hg
          have m : Moves P.fe bt 0 σ.store A σ1.store ((A.setR (A.p (e - 1 - j)) 0 u).setR (A.p (e - 1 - j)) 3 0) :=
            .levels hw hxt hm hq h1 h2 hu ((noSat_iff w1 hu).mpr hgn.2) hu32
          have h0' := h0.moves m (Nat.zero_le _)
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih _ _ _ _ _ _ hr lo bt hi w1 m.wf (hT.grow hxt hd) h0' he0 h0' he0
          exact ⟨r1, m.trans r2, r3, r4, r5⟩
      · rw [ite_eq_left hrh] at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hwf, .refl hw, rfl, Clo.hd (.ofDec hwf (hb hrh) hgx), he0, fun _ => .ofDec hwf (hb hrh) hgx⟩
  · obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hwf, .refl hw, rfl, hx, he, fun h => nomatch h⟩

/-- An argument of a spine is a part of it. -/
theorem spine_part {st : Store} (hwf : st.WF) : ∀ {y : Handle} {acc args : List Handle}, Red.appArgsAccS st y acc = some args → (st.decodeE y).isSome →
    ∀ f ∈ args, f ∈ acc ∨ ((st.decodeE f).isSome ∧ st.lbr f ≤ st.lbr y) := by
  intro y
  induction y using Nat.strongRecOn with
  | _ y ih =>
    intro acc args h hd f hf
    rw [Red.appArgsAccS.eq_def] at h
    split at h
    · rename_i g a hv
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨-, -, F, X, hF, hX, -⟩ := dE_app hv hY
      have hl := lbr_app hwf hv
      split at h
      · rename_i hlt
        rcases ih g hlt h (by rw [hF]; rfl) f hf with h1 | ⟨h1, h2⟩
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact .inr ⟨by rw [hX]; rfl, by omega⟩
          · exact .inl h1
        · exact .inr ⟨h1, by omega⟩
      · cases h
    · cases h; exact .inl hf
    · cases h

theorem ctorField_ok {fe : EnvV} {S c us : Handle} {i n : Nat} {o : Option Nat} (hr : ctorField fe S i c us n σ = .ok (o, σ')) :
    σ = σ' ∧ ∀ j, o = some j → j < n := by
  unfold ctorField at hr
  rw [bind_linkC, bind_linkC, bind_linkT] at hr
  generalize fe.base.findH σ.store c = o1 at hr
  generalize fe.base.findH σ.store S = o2 at hr
  generalize fe.base.findTableH σ.store S = o3 at hr
  split at hr
  · obtain ⟨m, -, hr⟩ := bind_lsLen hr
    rw [bind_get] at hr
    split at hr
    · rename_i hc
      obtain ⟨rfl, h⟩ := RM.pure_ok.mp hr
      refine ⟨h.symm, fun j hj => ?_⟩
      have := Option.some.inj hj
      omega
    · obtain ⟨rfl, h⟩ := RM.pure_ok.mp hr
      exact ⟨h.symm, fun j hj => by cases hj⟩
  · obtain ⟨rfl, h⟩ := RM.pure_ok.mp hr
    exact ⟨h.symm, fun j hj => by cases hj⟩

theorem StR.pk {st : Store} (hwf : st.WF) (h : StR P st 0 s) (h0 : st.lbr s.t = 0) (hm : s.mode ≠ 1) {S x : Handle} {i : Nat} (hv : st.viewE? s.t = some (.proj S i x)) :
    Safe P st .pk s := h.base.safe ⟨h.head hwf, h0, hm, S, i, x, hv⟩

/-- An open projection built. -/
theorem keep_build (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hm : s.mode ≠ 1) {S x : Handle} {i : Nat}
    (hv : σ.store.viewE? s.t = some (.proj S i x)) {v : Handle × Area} (hr : P.C.inst s.A s.t s.e σ = .ok (v, σ')) :
    Safe P σ'.store .pk { s with A := v.2, t := v.1 } := by
  obtain ⟨T, T', h1, -⟩ := h.hd.dec
  obtain ⟨V, hl, hV⟩ := env_of_slots h.hd.top h.hd.sl
  have hg : GdS V.length T := (gdS_iff hwf h1 h.hd.sat).mpr (by omega)
  obtain ⟨hB, hd⟩ := hF.inst hr hwf h.base.wf h1 h.hd.sat hV hg
  have hc : Clo σ'.store v.1 := .ofDec hB.wf hd ((relOK_safe P.fe).inst V T (hV.good (relOK_safe P.fe).inst) hg)
  obtain ⟨-, N, X, -, -, rfl⟩ := dE_proj hv h1
  rw [Expr.instantiateList] at hd
  obtain ⟨n', x', hv', -⟩ := decodeE_proj_inv hd
  have h' := h.built (Moves.built hB)
  exact StR.pk hB.wf (h'.headed (t := v.1) (M := s.L) h.base.e hc.hd h.base.c h.base.u (n := s.n)) hc.lbr hm hv'

/-- The projection of a node, built. -/
theorem mkProj_ok (hwf : σ.store.WF) {S x r : Handle} {i : Nat} (hS : (σ.store.decodeN S).isSome) (hx : Clo σ.store x) (hr : M3c.mkProjH S i x σ = .ok (r, σ')) :
    σ'.store.WF ∧ σ.store.Ext σ'.store ∧ (∃ S' x', σ'.store.viewE? r = some (.proj S' i x')) ∧ Clo σ'.store r := by
  unfold M3c.mkProjH mkE at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨X, hX, hg⟩ := hx.dec
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hS
  obtain ⟨w', hxt, hd⟩ := mkProj_spec hwf hN hX hi
  have hgK : GdS 0 (.proj N i X) := ⟨by simpa [Expr.looseBVarsBounded] using hg.1, hg.2⟩
  obtain ⟨S', x', hv, -⟩ := decodeE_proj_inv hd
  exact ⟨w', hxt, ⟨S', x', hv⟩, .ofDec w' hd hgK⟩

theorem keep_openRest (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hm : s.mode ≠ 1) {S S' x y : Handle} {i e : Nat}
    (hv : σ.store.viewE? s.t = some (.proj S' i x)) (hy : Hd P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx 0 y e) (he : Area.off e < 2 ^ 32)
    (hr : rOpenRest P s S i y e σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  unfold rOpenRest at hr
  dsimp only at hr
  have build : (P.C.inst s.A s.t s.e >>= fun q => (pure (.pk, { s with A := q.2, t := q.1 }) : RM Next)) σ = .ok ((l', s'), σ') → Safe P σ'.store l' s' := by
    intro hr
    obtain ⟨q, σ2, f2, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact keep_build hF h hwf hm hv f2
  obtain ⟨g, -, hr⟩ := bind_appFn hr
  obtain ⟨w, -, hr⟩ := bind_view hr
  split at hr
  · obtain ⟨args, ha, hr⟩ := bind_appArgs hr
    obtain ⟨o, σ2, f2, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, -⟩ := ctorField_ok f2
    cases o with
    | none => exact build hr
    | some j =>
      dsimp only at hr
      by_cases h0 : s.c = 0
      · rw [ite_eq_left h0] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
      rw [ite_eq_right h0] at hr
      generalize hf : args[j]? = q at hr
      cases q with
      | none => cases hr
      | some f =>
        dsimp only at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        rcases spine_part hwf ha hy.some f (List.mem_of_getElem? hf) with h2 | ⟨h2, h3⟩
        · cases h2
        · obtain ⟨F, hF'⟩ := Option.isSome_iff_exists.mp h2
          have hfh := hy.part hF' h3
          exact (h.headed he (by exact hfh)
            (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u).disp hwf
  · exact build hr

theorem lookup_ok {fe : EnvV} {eager : Bool} {t : Handle} {o : Option Handle} (h : whnfCoreLookupH fe eager false t σ = .ok (o, σ')) : σ = σ' := by
  unfold whnfCoreLookupH probeU at h
  rw [ite_eq_right (by decide), bind_get] at h
  generalize ((σ.memos eager).get .whnfCore).get? t = o1 at h
  cases o1
  case some => exact (RM.pure_ok.mp h).2.symm
  case none => dsimp only at h; split at h <;> exact (RM.pure_ok.mp h).2.symm

theorem keep_pkAns (h : StR P σ.store 0 s) (hwf : σ.store.WF) {v : Handle} (hr : rPkAns s v σ = .ok ((l', s'), σ')) (hlive : (σ'.store.viewE? s'.t).isSome) :
    Safe P σ'.store l' s' := by
  unfold rPkAns at hr
  by_cases h1 : v = s.t
  · rw [ite_eq_left h1] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
  rw [ite_eq_right h1] at hr
  by_cases h2 : s.c = 0
  · rw [ite_eq_left h2] at hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    exact Base.safe (h.base.headed h.base.e h.base.c h.base.u) ⟨decodeE_isSome hwf hlive, (h.as.mono (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)).argsR rfl⟩
  rw [ite_eq_right h2] at hr
  have hs := enter_store hr
  subst hs
  exact keep_enter hwf (h.base.headed h.base.e (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u) h.as hr hlive

theorem pkAns_store {v : Handle} (hr : rPkAns s v σ = .ok ((l', s'), σ')) : σ = σ' := by
  unfold rPkAns at hr
  split at hr
  · exact (out_ok hr).2.2
  · split at hr
    · exact (out_ok hr).2.2
    · exact enter_store hr

theorem keep_projOpen (hF : FnsOK P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hm : s.mode ≠ 1) {S x : Handle} {i : Nat}
    (hv : σ.store.viewE? s.t = some (.proj S i x)) (hr : rProjOpen P s S i x σ = .ok ((l', s'), σ')) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  obtain ⟨T, T', h1, -⟩ := h.hd.dec
  obtain ⟨-, N, X, hN, hX, -⟩ := dE_proj hv h1
  have hxh := h.hd.part hX (Nat.le_of_eq (lbr_proj hwf hv).symm)
  unfold rProjOpen at hr
  obtain ⟨⟨A1, y, e, b⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨w1, m, hnx, hy, he, hc⟩ := followVar_ok hF _ _ _ _ _ _ _ _ f1 _ _ _ hwf h.base.wf hT hxh h.base.e hxh h.base.e
  dsimp only at hr m hnx hy he hc
  have h' := h.built m
  cases b with
  | false => exact keep_openRest hF h' w1 hm (viewE_grow m.ext hv) (by dsimp only; rw [hnx]; exact hy) he hr
  | true =>
    obtain ⟨t, σ2, f2, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨w2, x2, ⟨_, _, hvt⟩, hct⟩ := mkProj_ok w1 (by rw [decodeN_ext m.ext hN]; rfl) (hc rfl) f2
    have hs2 : StR P σ2.store 0 { s with A := A1, t := t } := (h'.built (.grow h'.base.wf x2)).headed (t := t) (M := s.L) h.base.e hct.hd h.base.c h.base.u (n := s.n)
    obtain ⟨o, σ3, f3, hr⟩ := RM.bind_ok.mp hr
    obtain rfl := lookup_ok f3
    cases o with
    | none => exact keep_openRest hF hs2 w2 hm hvt ((hc rfl).grow x2).hd he hr
    | some v => exact keep_pkAns hs2 w2 hr hlive

/-! ## R10: a closed projection -/

theorem pkHead_ok {x : Handle} {b : Bool} (h : pkHead x σ = .ok (b, σ')) : σ = σ' := by
  unfold pkHead at h
  obtain ⟨g, -, h⟩ := bind_appFn h
  obtain ⟨v, -, h⟩ := bind_view h
  split at h
  · exact (RM.pure_ok.mp h).2.symm
  · rw [bind_keptVal] at h; exact (RM.pure_ok.mp h).2.symm
  · exact (RM.pure_ok.mp h).2.symm

/-- The words of a new frame, and those of the records before it. -/
theorem r_newFrame {A : Area} (hw : A.Wf) (hr : A.room = true) {mode K a sb : Nat} (hm : mode < 2 ^ 32) (hK : K < 2 ^ 32) (ha : a ≤ Area.nSlots) (hb : sb ≤ Area.nSlots)
    {o k : Nat} (ho : A.Made o ∨ o = A.nx) (hk : k < 4) : (A.newFrame mode K a sb).r o k =
      if A.nx = o ∧ 3 = k then Area.off sb else if A.nx = o ∧ 2 = k then Area.off a else if A.nx = o ∧ 1 = k then K else if A.nx = o ∧ 0 = k then mode else A.r o k := by
  have hh : A.nx ≤ Area.recHi := by simpa [Area.room] using hr
  have hlo : Area.recLo ≤ o ∧ o % 16 = 0 := by
    rcases ho with h | rfl
    · exact ⟨h.lo, h.al⟩
    · exact ⟨hw.lo, hw.al⟩
  show (((((A.setR A.nx 0 mode).setR A.nx 1 K).setR A.nx 2 (Area.off a)).setR A.nx 3 (Area.off sb))).r o k = _
  have w1 := hw.setR A.nx 0 mode
  have w2 := w1.setR A.nx 1 K
  have w3 := w2.setR A.nx 2 (Area.off a)
  rw [Area.r_setR w3 hw.lo hh hw.al hlo.1 hlo.2 (by omega) hk (off_lt32 hb), Area.r_setR w2 hw.lo hh hw.al hlo.1 hlo.2 (by omega) hk (off_lt32 ha),
    Area.r_setR w1 hw.lo hh hw.al hlo.1 hlo.2 (by omega) hk hK, Area.r_setR hw hw.lo hh hw.al hlo.1 hlo.2 (by omega) hk hm]

theorem Moves.frame {fe : EnvV} {st : Store} {A : Area} {bt : Nat} (hw : A.Wf) (hr : A.room = true) {mode K a sb : Nat} (hm : mode < 2 ^ 32) (hK : K < 2 ^ 32)
    (ha : a ≤ Area.nSlots) (hb : sb ≤ Area.nSlots) (hbt : bt ≤ A.nx) : Moves fe bt 0 st A st (A.newFrame mode K a sb) := by
  have hh : A.nx ≤ Area.recHi := by simpa [Area.room] using hr
  have hl := hw.lo; have hal := hw.al
  have w := (((hw.setR A.nx 0 mode).setR A.nx 1 K).setR A.nx 2 (Area.off a)).setR A.nx 3 (Area.off sb)
  have hwf : (A.newFrame mode K a sb).Wf := ⟨w.hp, w.rc, show Area.recLo ≤ A.nx + 16 by omega, show A.nx + 16 ≤ Area.recHi + 16 by omega, show (A.nx + 16) % 16 = 0 by omega⟩
  have hw' : ∀ {o k : Nat}, A.Made o → k < 4 → (A.newFrame mode K a sb).r o k = A.r o k := fun {o k} ho hk => by
    have := ho.lt
    rw [r_newFrame hw hr hm hK ha hb (.inl ho) hk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine .ofKeep (Store.Ext.refl _) hwf (Nat.le_add_right _ _) (fun lo _ => ?_) (fun o k h1 h2 h3 h4 => hw' ⟨h1, by omega, h2⟩ h4)
  exact { ext := Store.Ext.refl _, made := fun h => ⟨h.lo, by have := h.hi; show _ ≤ A.nx + 16; omega, h.al⟩, rt := fun h => hw' h (by omega), rtop := fun h => hw' h (by omega),
          rl := fun h => hw' h (by omega), rh := fun h => .inl (hw' (by cases h; assumption) (by omega)), h := fun _ _ => .inl rfl, p := fun _ _ _ _ => rfl }

theorem FrR.lt {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (h : FrR fe st A b mode) (hw : A.Wf) : mode < A.nx := by
  cases h with
  | none h => have := hw.lo; simp only [Area.recLo] at this; omega
  | frame h1 h2 => exact h2.lt

theorem keep_pk (h : StR P σ.store 0 s) (hwf : σ.store.WF) (h0 : σ.store.lbr s.t = 0) (hm : s.mode ≠ 1) (hr : rPk P s σ = .ok ((l', s'), σ'))
    (hx : σ.store.Ext σ'.store) (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  unfold rPk at hr
  obtain ⟨v, hv, hr⟩ := bind_view hr
  split at hr
  · rename_i S i x
    obtain ⟨o, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    have hs := lookup_ok f1
    subst hs
    cases o with
    | some v =>
      dsimp only at hr
      have hs := pkAns_store hr
      subst hs
      exact keep_pkAns h hwf hr hlive
    | none =>
      dsimp only at hr
      have old : ∀ {τ : RState}, (P.k.whnfCore false P.d s.t >>= fun v => rPkAns s v) τ = .ok ((l', s'), σ') → Safe P σ'.store l' s' := by
        intro τ hr
        obtain ⟨v, σ2, -, hr⟩ := RM.bind_ok.mp hr
        have hs := pkAns_store hr
        subst hs
        exact keep_pkAns (h.grow hx) hwf' hr hlive
      obtain ⟨b, σ1, f2, hr⟩ := RM.bind_ok.mp hr
      have hs := pkHead_ok f2
      subst hs
      split at hr
      · rename_i hc
        obtain ⟨-, hroom, -, -⟩ := hc
        obtain ⟨q, σ1, -, hr⟩ := RM.bind_ok.mp hr
        by_cases h1 : q = 0
        · rw [ite_eq_right (by simpa using h1)] at hr
          by_cases h2 : s.c = 0
          · rw [ite_eq_left h2] at hr
            obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact (h.grow hx).hand hwf'
          rw [ite_eq_right h2] at hr
          obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
          have h' := h.grow hx
          have hv' := viewE_grow hx hv
          have hK := h'.hd.lt32 hwf'
          have hnx : s.A.nx < 2 ^ 32 := by have := h.base.wf.hi; simp only [Area.recHi] at this; omega
          have hmo := h'.base.fr.lt h.base.wf
          have ha1 : s.a ≤ Area.nSlots := by omega
          have hlo := h.base.wf.lo
          have hc : Clo σ1.store s.t := by
            refine h'.hd.clo hwf' ?_
            obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h.hd.some
            rw [lbr_ext hx hT]; exact h0
          have m : ∀ {bt : Nat}, bt ≤ s.A.nx → Moves P.fe bt 0 σ1.store s.A σ1.store (s.A.newFrame s.mode s.t s.a s.sb) :=
            fun hb => .frame h.base.wf hroom (by omega) hK ha1 g2 hb
          have hw := (m (Nat.zero_le _)).wf
          have rw' : ∀ k, k < 4 → (s.A.newFrame s.mode s.t s.a s.sb).r s.A.nx k = if 3 = k then Area.off s.sb else if 2 = k then Area.off s.a else if 1 = k then s.t else if 0 = k then s.mode
              else s.A.r s.A.nx k := fun k hk => by rw [r_newFrame h.base.wf hroom (by omega) hK ha1 g2 (.inr rfl) hk]; simp only [true_and]
          have e0 : (s.A.newFrame s.mode s.t s.a s.sb).fMode s.A.nx = s.mode := by unfold Area.fMode; rw [rw' 0 (by omega)]; rfl
          have e1 : (s.A.newFrame s.mode s.t s.a s.sb).fK s.A.nx = s.t := by unfold Area.fK; rw [rw' 1 (by omega)]; rfl
          have e2 : (s.A.newFrame s.mode s.t s.a s.sb).r s.A.nx 2 = Area.off s.a := by rw [rw' 2 (by omega)]; rfl
          have e3 : (s.A.newFrame s.mode s.t s.a s.sb).r s.A.nx 3 = Area.off s.sb := by rw [rw' 3 (by omega)]; rfl
          obtain ⟨X, hX⟩ := (h'.as.moves (m (Nat.zero_le _)) (Nat.zero_le _) (Nat.zero_le _)).argsR rfl
          have hfr : FrR P.fe σ1.store (s.A.newFrame s.mode s.t s.a s.sb) s.a s.A.nx := by
            refine .frame (by simp only [Area.recLo] at hlo; omega) ⟨h.base.wf.lo, Nat.le_refl _, h.base.wf.al⟩ (by rw [e1]; exact hc) (by rw [e1]; exact hv') e2 e3 (Nat.le_refl _) g1 g2
              (by rw [e0]; exact hX) (by rw [e0]; exact hmo) (by rw [e0]; exact hm) ?_
            rw [e0]
            exact h'.base.fr.moves (m h'.base.fr.place) (Nat.zero_le _) (Nat.le_refl _)
          have hb : Base P σ1.store { s with A := s.A.newFrame s.mode s.t s.a s.sb, mode := s.A.nx, sb := s.a, t := x, c := s.c - 1 } :=
            ⟨hw, Nat.le_refl _, ha1, g3, Nat.le_trans (Nat.sub_le _ _) h.base.c, h.base.u, fun h1 => by
              have h1' : s.A.nx = 1 := h1
              simp only [Area.recLo] at hlo; omega, hfr, h'.base.run0⟩
          exact StR.disp hwf' ⟨hb, Clo.hd (.ofRange hwf' hlive (by rw [← lbr_proj hwf' hv']; exact hc.lbr)),
            ⟨Nat.le_refl _, fun i h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩⟩
        · rw [ite_eq_left h1] at hr
          exact old hr
      · exact old hr
  · cases hr

/-! ## R12, R13: a frame's end -/

/-- The records behind the place `q` are free again: what names earlier ones only stays. -/
theorem SlotR.cut {fe : EnvV} {st : Store} {A : Area} {lo bt hi i q : Nat} {X : Expr} (hq : q % 16 = 0) (h : SlotR GdS (LvS fe) st A lo bt hi i X) (hh : hi ≤ q) :
    SlotR GdS (LvS fe) st { A with nx := q } lo bt hi i X :=
  SlotR.rec (Gd := GdS) (Lv := LvS fe) (st := st) (A := A) (lo := lo) (bt := bt) (motive_1 := fun hi i X _ => hi ≤ q → SlotR GdS (LvS fe) st { A with nx := q } lo bt hi i X)
    (motive_2 := fun o X _ => o < q → RecR GdS (LvS fe) st { A with nx := q } lo bt o X) (motive_3 := fun hi e V _ => hi ≤ q → EnvR GdS (LvS fe) st { A with nx := q } lo bt hi e V)
    (fun hn h0 h1 hg _ => .node hn h0 h1 hg) (fun hn h0 hq' hp _ ih hh => .rcd hn h0 hq' hp (ih (Nat.lt_of_lt_of_le hp hh)))
    (fun hm h1 h0 h2 h3 _ hg hb ih ho => .mk ⟨hm.lo, by have := hm.al; show _ + 16 ≤ q; omega, hm.al⟩ h1 h0 h2 h3 (ih (Nat.le_of_lt ho)) hg hb) (fun _ => .nil)
    (fun he hl _ _ ih ihE hh => .cons he hl (ih hh) (ihE hh)) h hh

theorem As.cut {fe : EnvV} {st : Store} {A : Area} {lo bt hi sb a q : Nat} (hq : q % 16 = 0) (h : As fe st A lo bt hi sb a) (hh : hi ≤ q) :
    As fe st { A with nx := q } lo bt hi sb a :=
  ⟨h.le, fun i h1 h2 => by obtain ⟨X, hX⟩ := h.sl i h1 h2; exact ⟨X, hX.cut hq hh⟩⟩

theorem FrR.cut {fe : EnvV} {st : Store} {A : Area} {b mode q : Nat} (h : FrR fe st A b mode) (hq : q % 16 = 0) (hm : mode < q ∨ mode ≤ 1) :
    FrR fe st { A with nx := q } b mode := by
  induction h with
  | none h => exact .none h
  | @frame b o S i x af sbf V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih =>
    have ho : o < q := by omega
    obtain ⟨X, hX⟩ := ((As.of_argsR h10).cut hq (Nat.le_of_lt ho)).argsR rfl
    exact .frame h1 ⟨h2.lo, by have := h2.al; show o + 16 ≤ q; omega, h2.al⟩ h3 h4 h5 h6 h7 h8 h9 hX h11 h12 (ih (.inl (by omega)))

theorem FrR.inv {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (h : FrR fe st A b mode) (hm : 1 < mode) :
    A.Made mode ∧ Clo st (A.fK mode) ∧ (∃ S i x, st.viewE? (A.fK mode) = some (.proj S i x)) ∧ b ≤ A.fA mode ∧ A.fA mode ≤ A.fSB mode ∧ A.fSB mode ≤ Area.nSlots ∧
      As fe st A (A.fSB mode) (placeLo (A.fMode mode)) mode (A.fSB mode) (A.fA mode) ∧ A.fMode mode < mode ∧ A.fMode mode ≠ 1 ∧ FrR fe st A (A.fSB mode) (A.fMode mode) := by
  cases h with
  | none h => omega
  | @frame b o S i x af sbf V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    have e1 : A.fA mode = af := by unfold Area.fA; rw [h5, Area.ix_off]
    have e2 : A.fSB mode = sbf := by unfold Area.fSB; rw [h6, Area.ix_off]
    rw [e1, e2]
    exact ⟨h2, h3, ⟨S, i, x, h4⟩, h7, h8, h9, .of_argsR h10, h11, h12, h13⟩

theorem placeLo_lt {m o : Nat} (h : m < o) (hm : m % 16 = 0 ∨ m ≤ 1) (ho : o % 16 = 0) : placeLo m ≤ o := by unfold placeLo; split <;> omega

/-- **The waiting state again.** -/
theorem keep_unframe {st : Store} (hb : Base P st s) (hm : 1 < s.mode) (t : Handle) :
    Base P st (unframe s t) ∧ As P.fe st (unframe s t).A (unframe s t).sb (placeLo (unframe s t).mode) (unframe s t).A.nx (unframe s t).sb (unframe s t).a := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10⟩ := hb.fr.inv hm
  have hal := h1.al
  exact ⟨⟨⟨hb.wf.hp, hb.wf.rc, h1.lo, show s.mode ≤ Area.recHi + 16 by have := h1.hi; have := hb.wf.hi; omega, hal⟩, h5, h6, hb.e, hb.c, hb.u, fun h => absurd h h9,
    h10.cut hal (.inl h8), hb.run0⟩, h7.cut hal (Nat.le_refl _)⟩

theorem keep_frBuilt (hF : FnsOK P) (hP : PutExt P) (hwf : σ.store.WF) (hb : Base P σ.store s) (hm : 1 < s.mode) {v : Handle} (hr : rFrBuilt P s v σ = .ok ((l', s'), σ'))
    (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rFrBuilt at hr
  obtain ⟨r, σ1, f1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨⟨⟩, σ2, f2, hr⟩ := RM.bind_ok.mp hr
  have x1 := hF.core f1 hwf
  have x2 := hP f2
  have hs := enter_store hr
  subst hs
  obtain ⟨g1, g2⟩ := keep_unframe (hb.grow (x1.trans x2)) hm v
  exact keep_enter hwf' (g1.headed (t := r) (M := s.L) (off_lt32 (Nat.le_refl _)) g1.c g1.u (n := s.n)) g2 hr hlive

theorem keep_frField (hF : FnsOK P) (hP : PutExt P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hm : 1 < s.mode) {j : Nat} (h1 : s.a ≤ j) (h2 : j < s.sb)
    (hr : rFrField P s j σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  have hsj := h.as.sl j h1 h2
  unfold rFrField at hr
  by_cases h3 : s.A.h j = 0
  · rw [ite_eq_right (by simpa using h3)] at hr
    dsimp only at hr
    by_cases h4 : s.A.rh (s.A.p j) = 0
    · rw [ite_eq_right (by simpa using h4), bind_get] at hr
      by_cases h5 : (!bigField σ.store (s.A.rt (s.A.p j))) = true ∨ s.sb < s.A.fSB s.mode - s.A.fA s.mode
      · rw [ite_eq_left h5] at hr
        obtain ⟨⟨v, A1⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hB, -⟩ := force_slot hF f1 hwf h.base.wf hsj
        exact keep_frBuilt (s := { s with A := A1 }) hF hP hB.wf (h.built (Moves.built hB)).base hm hr hwf' hlive
      · rw [ite_eq_right h5] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        obtain ⟨k1, k2, -, k4, k5, k6, k7, k8, k9, k10⟩ := h.base.fr.inv hm
        obtain ⟨X, hs⟩ := hsj
        cases hs with
        | node _ g0 _ _ => exact absurd h3 g0
        | rcd hin _ hq hp hrec =>
          obtain ⟨hh, he⟩ := hrec.hd hwf
          generalize hn : s.A.fSB s.mode - s.A.fA s.mode = n at h5
          have hlt : placeLo (s.A.fMode s.mode) ≤ placeLo s.mode := by unfold placeLo; split <;> split <;> omega
          have c : Area.Copied s.A (s.A.copyDown s.sb (s.A.fSB s.mode) n) (s.sb - n) (s.A.fA s.mode) n :=
            copied_dn h.base.wf (by omega) (by omega) fun _ => ⟨by omega, by omega, .inr (by omega)⟩
          have m : ∀ {bt : Nat}, Moves P.fe bt s.sb σ.store s.A σ.store (s.A.copyDown s.sb (s.A.fSB s.mode) n) := .copied c (by omega)
          have hst : ∀ {M : Handle}, M = s.A.rl (s.A.p j) → StR P σ.store M { s with
              A := s.A.copyDown s.sb (s.A.fSB s.mode) n, mode := s.A.fMode s.mode, t := s.A.rt (s.A.p j), L := s.A.rl (s.A.p j),
              e := Area.ix (s.A.rtop (s.A.p j)), a := s.sb - n } := by
            intro M hM
            subst hM
            refine ⟨⟨c.wf, show s.sb - n ≤ s.sb by omega, g2, he, h.base.c, h.base.u, fun h => absurd h k9,
              (k10.moves (m (bt := placeLo (s.A.fMode s.mode))) (show s.sb ≤ s.A.fSB s.mode by omega) (Nat.le_refl _)).down (show s.sb ≤ s.A.fSB s.mode by omega), h.base.run0⟩, ?_, ⟨show s.sb - n ≤ s.sb by omega, fun i i1' i2' => ?_⟩⟩
            · show Hd P.fe σ.store (s.A.copyDown s.sb (s.A.fSB s.mode) n) s.sb (placeLo (s.A.fMode s.mode)) (s.A.copyDown s.sb (s.A.fSB s.mode) n).nx
                (s.A.rl (s.A.p j)) (s.A.rt (s.A.p j)) (Area.ix (s.A.rtop (s.A.p j)))
              rw [c.nx]
              exact (hh.moves (m (bt := 0)) (Nat.le_refl _)).mono (Nat.le_refl _) hlt (Nat.le_of_lt hp)
            · have i1 : s.sb - n ≤ i := i1'
              have i2 : i < s.sb := i2'
              show Sl P.fe σ.store (s.A.copyDown s.sb (s.A.fSB s.mode) n) s.sb (placeLo (s.A.fMode s.mode)) (s.A.copyDown s.sb (s.A.fSB s.mode) n).nx i
              rw [c.nx]
              exact ((k7.sl (s.A.fA s.mode + (i - (s.sb - n))) (by omega) (by omega)).copied c (b := s.sb) (by omega) (by omega) (m := i - (s.sb - n)) (by omega) (by omega) rfl
                (by omega)).mono (by omega) (Nat.le_refl _) (Nat.le_of_lt k1.lt)
          by_cases h6 : s.A.rl (s.A.p j) = 0
          · rw [ite_eq_left h6]
            exact (hst h6.symm).disp hwf
          · rw [ite_eq_right h6]
            exact StR.ldisp hwf (hst rfl) h6
    · rw [ite_eq_left h4] at hr
      exact keep_frBuilt hF hP hwf h.base hm hr hwf' hlive
  · rw [ite_eq_left h3] at hr
    exact keep_frBuilt hF hP hwf h.base hm hr hwf' hlive

theorem frameK_ok {q : Handle × Nat × Handle} (hr : frameK s σ = .ok (q, σ')) : σ = σ' := by
  unfold frameK at hr
  obtain ⟨v, -, hr⟩ := bind_view hr
  split at hr
  · exact (RM.pure_ok.mp hr).2.symm
  · cases hr

theorem keep_ctor (hF : FnsOK P) (hP : PutExt P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hm : s.mode ≠ 1) (hr : rCtor P s σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rCtor at hr
  obtain ⟨v, hv, hr⟩ := bind_view hr
  split at hr
  · obtain ⟨⟨S, i⟩, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    have hs : σ = σ1 := by
      by_cases h0 : s.mode = 0
      · rw [ite_eq_left h0] at f1; exact (RM.pure_ok.mp f1).2.symm
      · rw [ite_eq_right h0] at f1
        obtain ⟨q, σ2, f2, f3⟩ := RM.bind_ok.mp f1
        rw [frameK_ok f2]; exact (RM.pure_ok.mp f3).2.symm
    subst hs
    dsimp only at hr
    obtain ⟨o, σ2, f2, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, hj⟩ := ctorField_ok f2
    cases o with
    | none => obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf
    | some j =>
      have hj := hj j rfl
      dsimp only at hr
      by_cases h0 : s.mode = 0
      · rw [ite_eq_left h0] at hr
        obtain ⟨⟨v, A1⟩, σ3, f3, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hB, -⟩ := force_slot hF f3 hwf h.base.wf (h.as.sl (s.a + j) (Nat.le_add_right _ _) (by omega))
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        have h' := (h.built (Moves.built hB)).base
        exact Base.safe (h'.headed (t := v) (M := s.L) h.base.e h.base.c h.base.u (n := s.n)) (decodeE_isSome hwf' hlive)
      · rw [ite_eq_right h0] at hr
        exact keep_frField hF hP h hwf (by omega) (Nat.le_add_right _ _) (by omega) hr hwf' hlive
  · cases hr

/-- **The projection's answer from its structure's**, at the end of a frame (behind `frStop`, and behind `wm_proj` at `frHand`). -/
theorem safe_frRes (hb : Base P σ'.store s) (hm : 1 < s.mode) {r : Option Handle} (hr : rFrRes P s r σ = .ok ((l', s'), σ')) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rFrRes at hr
  cases r with
  | some v =>
    dsimp only at hr
    have hs := enter_store hr
    subst hs
    obtain ⟨g1, g2⟩ := keep_unframe hb hm v
    exact keep_enter hwf' g1 g2 hr hlive
  | none =>
    dsimp only at hr
    obtain ⟨⟨⟩, σ1, -, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    obtain ⟨g1, g2⟩ := keep_unframe hb hm (s.A.fK s.mode)
    exact (StR.mk g1 (Clo.hd (hb.fr.inv hm).2.1) g2 : StR P σ1.store 0 _).stop hwf'

theorem keep_frStop (hb : Base P σ.store s) (hm : 1 < s.mode) (hr : rFrStop P s σ = .ok ((l', s'), σ')) (hx : σ.store.Ext σ'.store) (hwf' : σ'.store.WF)
    (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold rFrStop at hr
  obtain ⟨⟨S, i, x⟩, σ1, -, hr⟩ := RM.bind_ok.mp hr
  dsimp only at hr
  obtain ⟨⟨⟩, σ2, -, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨r, σ3, -, hr⟩ := RM.bind_ok.mp hr
  exact safe_frRes (hb.grow hx) hm hr hwf' hlive

/-! ## The step -/

theorem keep_disp (hF : FnsOK P) (hN : NatExt P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hr : wmStep P .disp s σ = .ok ((l', s'), σ'))
    (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  unfold wmStep at hr
  dsimp only at hr
  obtain ⟨v, hv, hr⟩ := bind_view hr
  cases v with
  | app f x => exact keep_app hF h hwf hv hr hwf'
  | const n us => exact keep_const hF hN h hwf hv hr hwf' hlive
  | lam ty b => exact keep_lam h hwf hr
  | proj S i x =>
    dsimp only at hr
    by_cases h1 : s.mode = 1
    · rw [ite_eq_left h1] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.hand hwf
    rw [ite_eq_right h1, bind_lbrM] at hr
    by_cases h2 : σ.store.lbr s.t = 0
    · rw [ite_eq_left h2] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.pk hwf h2 h1 hv
    · rw [ite_eq_right h2] at hr
      exact keep_projOpen hF h hwf hT h1 hv hr hlive
  | bvar j => exact keep_bvar h hwf hv hr
  | letE ty v b => exact keep_let h hwf hv hr
  | _ => obtain ⟨rfl, rfl, rfl⟩ := out_ok hr; exact h.stop hwf

theorem keep_ldisp (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store)
    (hr : wmStep P .ldisp s σ = .ok ((l', s'), σ')) : Safe P σ'.store l' s' := by
  unfold wmStep at hr
  dsimp only at hr
  obtain ⟨v, hv, hr⟩ := bind_view hr
  cases v with
  | app f x => exact keep_lapp hF h hL hwf hT hv hr
  | lam ty b => exact keep_llam hF h hL hwf hT hr
  | bvar j => exact keep_bvar h hwf hv hr
  | letE ty v b => exact keep_llet hF h hL hwf hT hv hr
  | _ => exact keep_lconv hF h hL hwf hT hr

/-- An end's first half: the head built. -/
theorem keep_end (hF : FnsOK P) (hb : Base P σ.store s) (h : HeadR P.fe σ.store 0 0 s) (hwf : σ.store.WF) {v : Handle × Area} (hr : P.C.inst s.A s.t s.e σ = .ok (v, σ')) :
    Base P σ'.store { s with A := v.2, t := v.1 } ∧ Clo σ'.store v.1 ∧ RestR P.fe σ'.store { s with A := v.2, t := v.1 } := by
  obtain ⟨hh, ha⟩ := h.hd hwf
  obtain ⟨hB, hc⟩ := inst_head hF hr hwf hb.wf hh
  have m : Moves P.fe (placeLo s.mode) 0 σ.store s.A σ'.store v.2 := Moves.built hB
  exact ⟨hb.step m (Nat.zero_le _) rfl hb.a (Nat.le_refl _) hb.e hb.c hb.u, hc,
    ((ha.moves m (Nat.zero_le _) (Nat.zero_le _)).mono (Nat.le_refl _) (Nat.le_refl _) m.nx).argsR rfl⟩

/-- **Every step keeps what holds at the labels.** -/
theorem safe_step (hF : FnsOK P) (hN : NatExt P) (hP : PutExt P) {l : Lab} (h : Safe P σ.store l s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hr : wmStep P l s σ = .ok ((l', s'), σ'))
    (hx : σ.store.Ext σ'.store) (hwf' : σ'.store.WF) (hlive : (σ'.store.viewE? s'.t).isSome) : Safe P σ'.store l' s' := by
  have hb := h.base
  have ha := h.at'
  cases l with
  | round =>
    unfold wmStep at hr
    dsimp only at hr
    split at hr
    · cases hr
    · obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact keep_round hwf hb.wf ha.1 ha.2 hb.run0
  | disp => exact keep_disp hF hN (.ofHead hwf hb ha) hwf hT hr hwf' hlive
  | ldisp => exact keep_ldisp hF (.ofHead hwf hb ha.1) ha.2 hwf hT hr
  | clink => exact keep_clink hF (.ofHead hwf hb ha.1) hwf hT hr hx hwf' hlive
  | lim => exact keep_lim hF (.ofHead hwf hb ha.1) hwf hT hr hx hwf' hlive
  | recr => exact keep_rec hF (.ofHead hwf hb ha.1) hwf hr hwf' hlive
  | ctor => exact keep_ctor hF hP (.ofHead hwf hb ha.1) hwf ha.2.1 hr hwf' hlive
  | pk => exact keep_pk (.ofHead hwf hb ha.1) hwf ha.2.1 ha.2.2.1 hr hx hwf' hlive
  | halt =>
    unfold wmStep at hr
    dsimp only at hr
    obtain ⟨v, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    obtain ⟨g1, g2, g3⟩ := keep_end hF hb ha hwf f1
    exact g1.safe ⟨by obtain ⟨T, hT, -⟩ := g2.dec; rw [hT]; rfl, g3⟩
  | hand =>
    unfold wmStep at hr
    dsimp only at hr
    obtain ⟨v, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
    obtain ⟨g1, g2, g3⟩ := keep_end hF hb ha hwf f1
    exact g1.safe ⟨decodeE_isSome hwf' hlive, g3⟩
  | stopT =>
    unfold wmStep at hr
    dsimp only at hr
    obtain ⟨hc, X, hX⟩ := ha
    obtain ⟨o, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    have hg := keep_give hF hwf hb hc (.of_argsR hX) f1
    cases o with
    | some s2 =>
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      obtain ⟨-, k2, k3, k4, -⟩ := hg
      exact k2.safe ⟨k3, k4.argsR rfl⟩
    | none =>
      dsimp only at hr hg
      subst hg
      by_cases h1 : 1 < s.mode
      · rw [ite_eq_left h1] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        exact hb.safe ⟨hc, h1⟩
      · rw [ite_eq_right h1] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        exact hb.safe (decodeE_isSome hwf' hlive)
  | handT =>
    unfold wmStep at hr
    dsimp only at hr
    obtain ⟨hc, X, hX⟩ := ha
    obtain ⟨o, σ1, f1, hr⟩ := RM.bind_ok.mp hr
    have hg := keep_give hF hwf hb hc (.of_argsR hX) f1
    cases o with
    | some s2 =>
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      obtain ⟨-, k2, k3, k4, -⟩ := hg
      exact k2.safe ⟨k3, k4.argsR rfl⟩
    | none =>
      dsimp only at hr hg
      subst hg
      by_cases h1 : s.mode = 1
      · rw [ite_eq_left h1, giveAM_bind] at hr
        obtain ⟨r, σ2, -, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok (takeAM_bind.symm.trans hr)
        exact Base.safe ((hb.grow hx).headed (t := r) (M := s.L) hb.e hb.c hb.u (n := s.n)) (decodeE_isSome hwf' hlive)
      rw [ite_eq_right h1] at hr
      by_cases h2 : s.mode = 0
      · rw [ite_eq_left h2] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        exact hb.safe ⟨hc, h2⟩
      · rw [ite_eq_right h2] at hr
        obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
        exact hb.safe ⟨hc, by omega⟩
  | old => exact keep_old hwf' hb ha.2 hx hr hlive
  | again =>
    unfold wmStep at hr
    dsimp only at hr
    rw [bind_lbrM] at hr
    by_cases h1 : σ.store.lbr s.t = 0
    · rw [ite_eq_left h1] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact Base.safe ⟨hb.wf, hb.a, hb.sb, hb.e, hb.c, hb.u, hb.want, hb.fr, fun h => absurd rfl h⟩ ⟨.ofRange hwf hlive h1, ha.2⟩
    · rw [ite_eq_right h1] at hr
      obtain ⟨rfl, rfl, rfl⟩ := out_ok hr
      exact Base.safe ⟨hb.wf, hb.a, hb.sb, hb.e, hb.c, hb.u, hb.want, hb.fr, fun h => absurd rfl h⟩ ha
  | frStop => exact keep_frStop hb ha.2 hr hx hwf' hlive
  | frHand => cases hr
  | ret f => cases hr

end Arms

/-! ## The models of `wm_force`, `wm_inst` and `wm_lv` owe what is asked -/

section Models

variable {fe : EnvV} {σ σ' : RState}

theorem force_law {lr : Handle → Handle → Array Handle → RM Handle} (hlr : LrOK (LvS fe) lr) {A : Area} {i : Nat} {v : Handle × Area}
    (hr : wmForceH lr A i σ = .ok (v, σ')) {lo bt hi : Nat} {X : Expr} (hwf : σ.store.WF) (hw : A.Wf) (h : SlotR GdS (LvS fe) σ.store A lo bt hi i X) :
    Built GdS (LvS fe) bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some X := by
  obtain ⟨h1, h2, -⟩ := (all_spec (lo := lo) (bt := bt) (relOK_safe fe) hlr).1 _ _ _ _ _ hr hi X hwf hw h
  exact ⟨h1, h2⟩

theorem inst_law {lr : Handle → Handle → Array Handle → RM Handle} (hlr : LrOK (LvS fe) lr) {A : Area} {t : Handle} {e : Nat} {v : Handle × Area}
    (hr : wmInstH lr A t e σ = .ok (v, σ')) {lo bt hi : Nat} {T : Expr} {V : List Expr} (hwf : σ.store.WF) (hw : A.Wf) (h1 : σ.store.decodeE t = some T)
    (hs : σ.store.lbr t < satLbr) (hV : EnvR GdS (LvS fe) σ.store A lo bt hi e V) (hg : GdS V.length T) :
    Built GdS (LvS fe) bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some (T.instantiateList V) :=
  (all_spec (lo := lo) (bt := bt) (relOK_safe fe) hlr).2.2.2 _ _ _ _ _ _ hr hi T V hwf hw h1 hs hV hg

/-- `hov`: no temporary constant has the name of one in the table. -/
theorem lv_law (hov : ∀ n c, fe.base.consts.toList.find? (fun c => c.cv.name == n) = some c → fe.ovl.find? (fun c => c.cv.name == n) = none) {t L v : Handle}
    (hr : wmLvH fe t L σ = .ok (v, σ')) {T T' : Expr} (hwf : σ.store.WF) (hT : TabOK fe σ.store) (h1 : σ.store.decodeE t = some T) (hL : L ≠ 0)
    (h2 : LvS fe σ.store L T T') : σ'.store.WF ∧ σ.store.Ext σ'.store ∧ σ'.store.decl = σ.store.decl ∧ σ'.store.decodeE v = some T' := by
  rcases h2 with ⟨h0, -⟩ | ⟨-, n, us, cv, x, hint, ks, ls, g1, g2, g3, g4, g5, rfl⟩
  · exact absurd h0 hL
  unfold wmLvH Hand.Model.ProjLazy.constInstH at hr
  obtain ⟨w, hw, hr⟩ := bind_view hr
  rw [g1] at hw
  cases hw
  dsimp only at hr
  obtain ⟨o, σ1, f1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hf, hs⟩ := Red.findC_ok.mp f1
  subst hs
  cases o with
  | none => cases hr
  | some ci =>
    have hb : fe.base.findH σ1.store n = some ci := by
      unfold EnvV.findV at hf
      rw [hov n _ g2] at hf
      exact hf.symm
    have hc := hT.find hb
    rw [g2] at hc
    cases hc
    dsimp only at hr
    unfold instLevelParamsH at hr
    obtain ⟨usL, σ2, f2, hr2⟩ := RM.bind_ok.mp hr
    obtain ⟨hv, hs⟩ := Red.readS_ok.mp f2
    rw [hs] at hr2
    obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr2
    obtain ⟨k1, k2, k3⟩ := instLPW_spec_node hwf h1 (namesDec_of_mapM g3) g4 hv hi
    exact ⟨k1, k2.ext, k2.decl, by show st'.decodeE v = _; rw [k3, Expr.instLevelParams_spec]⟩

end Models

end ConLecheX86.Link.Head
