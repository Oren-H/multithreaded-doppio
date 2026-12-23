module

public import ConLecheX86.F2.Models.Head.Machine
public import ConLecheX86.F2.Models.Head.ForceLink
public import ConLecheX86.M3a.SharedLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- **No part of the term has a range that the store does not know** (`satLbr`): every variable's number is small. -/
def NoSat : Expr → Prop
  | .bvar i => i + 1 < satLbr
  | .app f a => NoSat f ∧ NoSat a
  | .lam t b | .forallE t b => NoSat t ∧ NoSat b
  | .letE t v b => NoSat t ∧ NoSat v ∧ NoSat b
  | .proj _ _ e => NoSat e
  | .fvar .. | .sort _ | .const .. | .lit _ => True

/-- The variables of a term, bounded, and every part's stored range is the true one. -/
def GdS (n : Nat) (X : Expr) : Prop := X.looseBVarsBounded n = true ∧ NoSat X

/-- The stored range is the true one exactly where no part's is unknown. -/
theorem noSat_iff {st : Store} (hwf : st.WF) {X : Expr} : ∀ {h : Handle}, st.decodeE h = some X → (st.lbr h < satLbr ↔ NoSat X) := by
  induction X with
  | bvar i =>
    intro h hd
    have hv := decodeE_bvar_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrSucc, NoSat]
    omega
  | fvar idx ety _ =>
    intro h hd
    obtain ⟨ty, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | sort u =>
    intro h hd
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | const n us =>
    intro h hd
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | app ef ea ihf iha =>
    intro h hd
    obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
    simp only [NoSat, ← ihf hf, ← iha ha]
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]
    omega
  | lam et eb iht ihb =>
    intro h hd
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
    have h2 := (lbr_spec hwf hb).1
    simp only [NoSat, ← iht ht, ← ihb hb]
    simp only [Store.lbr] at h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrPred]
    split <;> omega
  | forallE et eb iht ihb =>
    intro h hd
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
    have h2 := (lbr_spec hwf hb).1
    simp only [NoSat, ← iht ht, ← ihb hb]
    simp only [Store.lbr] at h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrPred]
    split <;> omega
  | letE et ev eb iht ihv ihb =>
    intro h hd
    obtain ⟨t, v, b, hv, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
    have h2 := (lbr_spec hwf hb).1
    simp only [NoSat, ← iht ht, ← ihv hv', ← ihb hb]
    simp only [Store.lbr] at h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrPred]
    split <;> omega
  | lit l =>
    intro h hd
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
    | byteArrayVal b =>
      obtain ⟨w, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | proj n i ee ih =>
    intro h hd
    obtain ⟨nh, eh, hv, -, -, -, he⟩ := decodeE_proj_inv hd
    simp only [NoSat, ← ih he]
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

theorem noSat_inst1 {v : Expr} (hv : NoSat v) : ∀ {T : Expr} {d : Nat}, NoSat T → NoSat (T.instantiate1 v d) := by
  intro T
  induction T with
  | bvar i =>
    intro d h
    simp only [NoSat] at h
    rw [Expr.instantiate1]
    split
    · exact hv
    · split
      · simp only [NoSat]; omega
      · exact h
  | app f a ih1 ih2 => intro d h; exact ⟨ih1 h.1, ih2 h.2⟩
  | lam t b ih1 ih2 => intro d h; exact ⟨ih1 h.1, ih2 h.2⟩
  | forallE t b ih1 ih2 => intro d h; exact ⟨ih1 h.1, ih2 h.2⟩
  | letE t v b ih1 ih2 ih3 => intro d h; exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj n i e ih => intro d h; exact @ih d h
  | _ => intro d _; trivial

theorem noSat_levels {ks : List Name} {ls : List Level} : ∀ {T : Expr}, NoSat (T.instantiateLevelParams ks ls) ↔ NoSat T := by
  intro T
  induction T <;> simp_all [Expr.instantiateLevelParams, NoSat]

/-- **The levels still to come from the constant at `L`**: its record is a definition of the table, its names and levels as many. -/
def LvS (fe : EnvV) (st : Store) (L : Handle) (T T' : Expr) : Prop :=
  (L = 0 ∧ T' = T) ∨ (L ≠ 0 ∧ ∃ n us cv x hint ks ls, st.viewE? L = some (.const n us) ∧
    fe.base.consts.toList.find? (fun c => c.cv.name == n) = some (.defnInfo cv x hint) ∧ st.decNs cv.lps = some ks ∧ st.decodeLs us = some ls ∧
    ls.length = ks.length ∧ T' = T.instantiateLevelParams ks ls)

/-- A node stays when the store grows. -/
theorem viewE_grow {st st' : Store} (hx : st.Ext st') {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : st'.viewE? h = some v := by
  cases hn : st.nodes[h]? with
  | none => simp [Store.viewE?, Store.node?, hn] at hv
  | some ent =>
    simp only [Store.viewE?, Store.node?, hn, Option.map_some] at hv
    simp only [Store.viewE?, Store.node?, hx.nodes h ent hn, Option.map_some]
    exact hv

/-- Closed values put in for all the loose variables leave a closed term. -/
theorem gdS_inst {V : List Expr} (hV : ∀ v ∈ V, GdS 0 v) : ∀ {T : Expr} {m : Nat}, GdS (m + V.length) T → GdS m (T.instantiateList V m) := by
  induction V with
  | nil => intro T m h; rw [Expr.instantiateList_nil]; exact h
  | cons v V ih =>
    intro T m h
    rw [Expr.instantiateList_cons]
    have h' := ih (fun w hw => hV w (by simp [hw])) (T := T) (m := m + 1)
      (by rw [show m + 1 + V.length = m + (v :: V).length by simp; omega]; exact h)
    exact ⟨Expr.looseBVarsBounded_instantiate1_gen (hV v (by simp)).1 h'.1, noSat_inst1 (hV v (by simp)).2 h'.2⟩

theorem relOK_safe (fe : EnvV) : RelOK GdS (LvS fe) where
  inst := fun _ _ hV h => gdS_inst hV (by rw [Nat.zero_add]; exact h)
  ext := fun st st' L T T' hx h => by
    rcases h with h | ⟨h0, n, us, cv, x, hint, ks, ls, h1, h2, h3, h4, h5, h6⟩
    · exact .inl h
    · exact .inr ⟨h0, n, us, cv, x, hint, ks, ls, viewE_grow hx h1, h2, SharedL.decNs_ext hx h3, decodeLs_ext hx h4, h5, h6⟩
  bound := fun h => h.1
  det := fun h1 h2 => by
    rcases h1 with ⟨a, rfl⟩ | ⟨h0, n, us, cv, x, hint, ks, ls, h1, h3, h4, h5, h6, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨h0, _⟩
      · rfl
      · exact absurd a h0
    · rcases h2 with ⟨a, _⟩ | ⟨_, n', us', cv', x', hint', ks', ls', g1, g3, g4, g5, g6, rfl⟩
      · exact absurd a h0
      · rw [h1] at g1; cases g1
        rw [h3] at g3; cases g3
        rw [h4] at g4; cases g4
        rw [h5] at g5; cases g5
        rfl
  zero := fun h => by
    rcases h with ⟨_, h⟩ | ⟨h0, _⟩
    · exact h
    · exact absurd rfl h0
  range := fun h => by
    rcases h with ⟨_, rfl⟩ | ⟨_, n, us, cv, x, hint, ks, ls, _, _, _, _, _, rfl⟩
    · rfl
    · refine Nat.le_antisymm ?_ ?_
      · rw [← bounded_iff, Expr.looseBVarsBounded_instantiateLevelParams, bounded_iff]
        exact Nat.le_refl _
      · rw [← bounded_iff, ← Expr.looseBVarsBounded_instantiateLevelParams ks ls, bounded_iff]
        exact Nat.le_refl _

/-- A closed term's node. -/
structure Clo (st : Store) (t : Handle) : Prop where
  dec : ∃ T, st.decodeE t = some T ∧ GdS 0 T
  lbr : st.lbr t = 0

/-- The least place of a record that a state inside the frame `mode` may name. -/
def placeLo (mode : Nat) : Nat := if mode ≤ 1 then 0 else mode + 16

/-- **The frames**: `b` bounds the slots of what runs inside, `mode` is the frame word. At a frame's place: the frame before, a closed projection, the slots
of the arguments that wait for its answer. -/
inductive FrR (fe : EnvV) (st : Store) (A : Area) : Nat → Nat → Prop
  | none {b mode : Nat} : mode ≤ 1 → FrR fe st A b mode
  | frame {b o S i x af sbf : Nat} {V : List Expr} : 1 < o → A.Made o → Clo st (A.fK o) → st.viewE? (A.fK o) = some (.proj S i x) →
      A.r o 2 = Area.off af → A.r o 3 = Area.off sbf → b ≤ af → af ≤ sbf → sbf ≤ Area.nSlots →
      ArgsR GdS (LvS fe) st A sbf (placeLo (A.fMode o)) o sbf af V → A.fMode o < o → A.fMode o ≠ 1 → FrR fe st A sbf (A.fMode o) → FrR fe st A b o

/-- **A head under an environment, with its arguments**: `lo` bounds the slots of the environments from below. -/
def HeadR (fe : EnvV) (st : Store) (lo : Nat) (L : Handle) (s : MS) : Prop :=
  ∃ (T T' : Expr) (V X : List Expr), st.decodeE s.t = some T ∧ st.lbr s.t < satLbr ∧ LvS fe st L T T' ∧ GdS V.length T' ∧
    EnvR GdS (LvS fe) st s.A lo (placeLo s.mode) s.A.nx s.e V ∧ ArgsR GdS (LvS fe) st s.A lo (placeLo s.mode) s.A.nx s.sb s.a X

/-- The arguments alone. -/
def RestR (fe : EnvV) (st : Store) (s : MS) : Prop :=
  ∃ X : List Expr, ArgsR GdS (LvS fe) st s.A 0 (placeLo s.mode) s.A.nx s.sb s.a X

/-- What holds of the head at a label. -/
def AtLab (fe : EnvV) (st : Store) (l : Lab) (s : MS) : Prop :=
  match l with
  | .disp => HeadR fe st s.sb 0 s
  | .ldisp => HeadR fe st s.sb s.L s ∧ s.L ≠ 0
  | .clink | .recr => HeadR fe st s.sb 0 s ∧ ∃ n us, st.viewE? s.t = some (.const n us)
  | .ctor => HeadR fe st s.sb 0 s ∧ s.mode ≠ 1 ∧ ∃ n us, st.viewE? s.t = some (.const n us)
  | .lim => HeadR fe st s.sb 0 s ∧ s.u = 0 ∧ ∃ n us, st.viewE? s.t = some (.const n us)
  | .pk => HeadR fe st s.sb 0 s ∧ st.lbr s.t = 0 ∧ s.mode ≠ 1 ∧ ∃ S i x, st.viewE? s.t = some (.proj S i x)
  | .stop | .hand => HeadR fe st 0 0 s
  | .stopT => Clo st s.t ∧ RestR fe st s
  | .handT => (st.decodeE s.t).isSome ∧ RestR fe st s
  | .round => Clo st s.t ∧ s.mode = 0
  | .old | .again => (st.decodeE s.t).isSome ∧ s.mode = 0
  | .frStop => Clo st s.t ∧ 1 < s.mode
  | .frHand => (st.decodeE s.t).isSome ∧ 1 < s.mode
  | .ret _ => (st.decodeE s.t).isSome

/-- **What holds at every label.** -/
structure Safe (P : WmP) (st : Store) (l : Lab) (s : MS) : Prop where
  wf : s.A.Wf
  a : s.a ≤ s.sb
  sb : s.sb ≤ Area.nSlots
  /-- the top is a word; a head with a variable has it at most at the slots' end (`EnvR.get`) -/
  e : Area.off s.e < 2 ^ 32
  c : s.c ≤ 4096
  u : s.u ≤ 4096
  /-- `whnf_core`'s mode wants no field -/
  want : s.mode = 1 → P.want = false
  fr : FrR P.fe st s.A s.sb s.mode
  at' : AtLab P.fe st l s

/-- **The table's names**, at the start of a step: a declaration number finds the constant that the table has under the name; a definition's level names are
names. -/
structure TabOK (fe : EnvV) (st : Store) : Prop where
  find : ∀ {n : Handle} {c : CInfoH}, fe.base.findH st n = some c → fe.base.consts.toList.find? (fun c => c.cv.name == n) = some c
  names : ∀ {n : Handle} {cv : CValH} {x : Handle} {hint : ReducibilityHint}, fe.base.findH st n = some (.defnInfo cv x hint) → (st.decNs cv.lps).isSome

/-! ## The measure -/

/-- Two more than the highest place of a record that a variable of the head names; `1`: its variables have handles only; `0`: it has none. -/
def placeHi (st : Store) (s : MS) : Nat :=
  (List.range (st.lbr s.t)).foldl (fun m j => max m (if s.A.h (s.e - 1 - j) = 0 then s.A.p (s.e - 1 - j) + 2 else 1)) 0

/-- How far a label is from the end of the round. -/
def Lab.grp : Lab → Nat
  | .disp | .ldisp => 6
  | .clink => 5
  | .lim | .recr | .ctor | .pk => 4
  | .stop | .hand => 3
  | .stopT | .handT => 2
  | .frStop | .frHand => 1
  | .round | .old | .again | .ret _ => 0

def Lab.sub : Lab → Nat
  | .ldisp | .again => 3
  | .disp | .round | .old => 2
  | _ => 1

def wmMeas (st : Store) (φ : Nat) (l : Lab) (s : MS) : Nat :=
  let cu := match l with | .round | .old | .again | .ret _ => 0 | _ => s.c + s.u
  let md := match l with | .round | .old | .again | .ret _ => 0 | _ => s.mode
  let x := match l with | .disp | .ldisp => s.a | .stopT | .handT => s.sb - s.a | _ => 0
  let β := match l with | .disp | .ldisp => placeHi st s | _ => 0
  ((((φ * 2 ^ 16 + cu) * 2 ^ 40 + md) * 2 ^ 4 + l.grp) * 2 ^ 12 + x) * 2 ^ 40 * 2 ^ 4 + β * 2 ^ 4 + 2 * l.sub

end ConLecheX86.Link.Head
