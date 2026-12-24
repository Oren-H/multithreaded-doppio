module

public import ConLecheX86.F2.Models.Head.Safe
public import ConLecheX86.F2.Models.Head.Slots
public import ConLecheX86.F2.Models.Head.Ends
public import ConLecheX86.F2.Models.Head.Lazy
public import ConLecheX86.F2.Models.Head.Sim
public import ConLecheX86.M3c.Link.Whnf
public import ConLecheX86.M3c.Link.Lazy
public import ConLecheX86.Hand.Link.ProjLazy
public import ConLecheX86.F2.Models.Head.ProjOneLink
public import ConLecheX86.Hand.Link.RoundPair
import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

/-! ## The two notions of the area's relations -/

/-- The levels still to come, over con-leche's environment. -/
abbrev LvE (env : Env) : Store → Handle → Expr → Expr → Prop := fun st => LvR st env

theorem LvR.zero {st : Store} {env : Env} {T T' : Expr} (h : LvR st env 0 T T') : T' = T := by
  rcases h with ⟨_, h⟩ | ⟨h0, _⟩
  · exact h
  · exact absurd rfl h0

theorem LvR.refl {st : Store} {env : Env} (T : Expr) : LvR st env 0 T T := .inl ⟨rfl, rfl⟩

/-- A term under way: at most `n` loose variables, its free variables below `d`, every part's stored range the true one. -/
def GdL (d n : Nat) (X : Expr) : Prop := Good d n X ∧ NoSat X

theorem gdInst_link (d : Nat) : GdInst (GdL d) := fun V T hV h =>
  ⟨Good.inst0 (fun v hv => (hV v hv).1) h.1, (gdS_inst (V := V) (T := T) (m := 0) (fun v hv => ⟨(hV v hv).1.bound, (hV v hv).2⟩)
    (by rw [Nat.zero_add]; exact ⟨h.1.bound, h.2⟩)).2⟩

theorem relOK_link (env : Env) (d : Nat) : RelOK (GdL d) (LvE env) where
  inst := gdInst_link d
  ext := lvExt_lvR env
  bound := fun h => h.1.bound
  det := fun h1 h2 => by
    rcases h1 with ⟨a, rfl⟩ | ⟨h0, K, us, cv, v, hint, h1, h3, _, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨h0, _⟩
      · rfl
      · exact absurd a h0
    · rcases h2 with ⟨a, _⟩ | ⟨_, K', us', cv', v', hint', g1, g3, _, rfl⟩
      · exact absurd a h0
      · rw [h1] at g1; cases g1
        rw [h3] at g3; cases g3
        rfl
  zero := LvR.zero
  range := fun h => by
    rcases h with ⟨_, rfl⟩ | ⟨_, K, us, cv, v, hint, _, _, _, rfl⟩
    · rfl
    · refine Nat.le_antisymm ?_ ?_
      · rw [← bounded_iff, Expr.looseBVarsBounded_instantiateLevelParams, bounded_iff]
        exact Nat.le_refl _
      · rw [← bounded_iff, ← Expr.looseBVarsBounded_instantiateLevelParams cv.levelParams us, bounded_iff]
        exact Nat.le_refl _

/-! ## What a write or a call leaves -/

/-- **What a step of the words leaves**: every reading that looks at no slot below `b`; the words of the places below `bt`. -/
structure Kp (env : Env) (d : Nat) (st : Store) (A : Area) (b bt : Nat) (st' : Store) (A' : Area) : Prop where
  wf : A'.Wf
  nx : A.nx ≤ A'.nx
  ext : st.Ext st'
  made : ∀ {o}, A.Made o → A'.Made o
  slot : ∀ {lo bt' hi i : Nat} {X : Expr}, b ≤ lo → b ≤ i → SlotR (GdL d) (LvE env) st A lo bt' hi i X → SlotR (GdL d) (LvE env) st' A' lo bt' hi i X
  low : ∀ o k, A.Made o → o < bt → k < 4 → A'.r o k = A.r o k

section Kp

variable {env : Env} {d : Nat} {st st' : Store} {A A' : Area} {b bt : Nat}

theorem Kp.ofKeep (hw : A'.Wf) (hx : A.nx ≤ A'.nx) (k : ∀ lo, b ≤ lo → Keep (GdL d) (LvE env) st A lo (fun i => b ≤ i) st' A')
    (hl : ∀ o k, A.Made o → o < bt → k < 4 → A'.r o k = A.r o k) : Kp env d st A b bt st' A' where
  wf := hw
  nx := hx
  ext := (k b (Nat.le_refl _)).ext
  made := (k b (Nat.le_refl _)).made
  slot := fun h1 h2 h => h.keep (relOK_link env d).inst (relOK_link env d).ext (k _ h1) (.inr h2)
  low := hl

/-- An environment stays. -/
theorem Kp.envs {lo bt' hi e : Nat} {V : List Expr} (k : Kp env d st A b bt st' A') (h1 : b ≤ lo) (h : EnvR (GdL d) (LvE env) st A lo bt' hi e V) :
    EnvR (GdL d) (LvE env) st' A' lo bt' hi e V := by
  by_cases hV : V = []
  · subst hV; exact .nil
  · have hl := h.length_le hV
    refine EnvR.of_slots V (by lia) fun j hj => ?_
    obtain ⟨g1, g2, g3⟩ := h.get (List.getElem?_eq_getElem hj)
    exact k.slot h1 (by lia) g3

/-- The arguments stay. -/
theorem Kp.args {lo bt' hi sb a : Nat} {S : List Expr} (k : Kp env d st A b bt st' A') (h1 : b ≤ lo) (h2 : b ≤ a)
    (h : ArgsR (GdL d) (LvE env) st A lo bt' hi sb a S) : ArgsR (GdL d) (LvE env) st' A' lo bt' hi sb a S :=
  ArgsR.of_slots S h.slots.1 fun j hj => k.slot h1 (by lia) (h.slots.2 j hj)

theorem Kp.ofExt (hw : A.Wf) (hx : st.Ext st') (b bt : Nat) : Kp env d st A b bt st' A :=
  .ofKeep hw (Nat.le_refl _) (fun _ _ => Keep.ofExt hx _) (fun _ _ _ _ _ => rfl)

theorem Kp.refl (hw : A.Wf) (b bt : Nat) : Kp env d st A b bt st A := Kp.ofExt hw (Store.Ext.refl _) b bt

theorem Kp.trans {st2 : Store} {A2 : Area} (k1 : Kp env d st A b bt st' A') (k2 : Kp env d st' A' b bt st2 A2) : Kp env d st A b bt st2 A2 where
  wf := k2.wf
  nx := Nat.le_trans k1.nx k2.nx
  ext := k1.ext.trans k2.ext
  made := fun h => k2.made (k1.made h)
  slot := fun h1 h2 h => k2.slot h1 h2 (k1.slot h1 h2 h)
  low := fun o k hm ho hk => (k2.low o k (k1.made hm) ho hk).trans (k1.low o k hm ho hk)

theorem Kp.mono {b' bt' : Nat} (k : Kp env d st A b bt st' A') (hb : b ≤ b') (ht : bt' ≤ bt) : Kp env d st A b' bt' st' A' where
  wf := k.wf
  nx := k.nx
  ext := k.ext
  made := k.made
  slot := fun h1 h2 h => k.slot (Nat.le_trans hb h1) (Nat.le_trans hb h2) h
  low := fun o k' hm ho hk => k.low o k' hm (Nat.lt_of_lt_of_le ho ht) hk

/-- Slots below `b` are written, nothing else. -/
theorem Kp.slots (hw : A'.Wf) (hrc : A'.rc = A.rc) (hnx : A'.nx = A.nx) (hs : ∀ i, i < Area.nSlots → b ≤ i → A'.h i = A.h i ∧ A'.p i = A.p i) (bt : Nat) :
    Kp env d st A b bt st A' :=
  .ofKeep hw (Nat.le_of_eq hnx.symm) (fun _ hl => Keep.slots hrc hnx (fun i hi h => hs i hi (h.elim (Nat.le_trans hl) id)))
    (fun o k _ _ _ => by unfold Area.r; rw [hrc])

theorem Kp.setH (hw : A.Wf) {i v : Nat} (hi : i < b) (hin : i < Area.nSlots) (hv : v < 2 ^ 32) (bt : Nat) : Kp env d st A b bt st (A.setH i v) :=
  Kp.slots (A := A) (b := b) (hw.setH i v) rfl rfl (fun j _ (hj : b ≤ j) => ⟨by rw [Area.h_setH hw hin hv, ite_eq_right (by lia)], Area.p_setH hin⟩) bt

theorem Kp.copy (hw : A.Wf) {i j : Nat} (hi : i < b) (hin : i < Area.nSlots) (bt : Nat) : Kp env d st A b bt st (A.copy i j) :=
  Kp.slots (A := A) (b := b) (hw.copy i j) rfl rfl (fun k hk (hj : b ≤ k) => ⟨by rw [Area.h_copy hw hin hk, ite_eq_right (by lia)], by rw [Area.p_copy hw hin, ite_eq_right (by lia)]⟩) bt

theorem Kp.newRec (hw : A.Wf) (hr : A.room = true) {t e L : Nat} (ht : t < 2 ^ 32) (he : Area.off e < 2 ^ 32) (hL : L < 2 ^ 32) (b bt : Nat) :
    Kp env d st A b bt st (A.newRec t e L) :=
  .ofKeep (Area.Wf.newRec hw hr t e L) (by show A.nx ≤ A.nx + 16; lia) (fun _ _ => Keep.newRec hw hr ht he hL _)
    (fun _ _ hm _ hk => Area.r_newRec hw hr hm hk ht he hL)

theorem Kp.copied {i j n : Nat} (hc : Area.Copied A A' i j n) (hb : i + n ≤ b) (bt : Nat) : Kp env d st A b bt st A' :=
  Kp.slots (A := A) (b := b) hc.wf hc.rc hc.nx (fun k hk (hj : b ≤ k) => ⟨hc.hOut k hk (.inr (by lia)), hc.pOut k hk (.inr (by lia))⟩) bt

end Kp

/-! ## Terms -/

/-- The mode's flag for `whnfCore`. -/
def cM (mode : Nat) : Bool := decide (mode = 1)

/-- **An application of a definition above the rank `r`**, no operation of the literals. -/
def Above (env : Env) (r : Nat) (x : Expr) : Prop :=
  ∃ K us cv v hint xs, x = Expr.mkAppN (.const K us) xs ∧ xs ≠ [] ∧ env.find? K = some (.defnInfo cv v hint) ∧
    us.length = cv.levelParams.length ∧ NoOp K ∧ r < rankOf hint

/-- What the chain of cheap normal forms answers on `X` it answers on `X0`, `j` unfoldings later. -/
def CUp (eager : Bool) (env : Env) (d r j : Nat) (X X0 : Expr) : Prop :=
  ∀ j' W, CoreChain .verified eager env true d (Above env r) j' X W → CoreChain .verified eager env true d (Above env r) (j' + j) X0 W

/-- **A head under an environment with its arguments stands for `X`**; `lo` bounds the slots of the environments from below. -/
def HeadAt (env : Env) (d : Nat) (st : Store) (lo : Nat) (L : Handle) (s : MS) (X : Expr) : Prop :=
  ∃ (T : Expr) (S : TState), st.decodeE s.t = some T ∧ st.lbr s.t < satLbr ∧ LvR st env L T S.T ∧ GdL d S.V.length S.T ∧
    EnvR (GdL d) (LvE env) st s.A lo (placeLo s.mode) s.A.nx s.e S.V ∧ ArgsR (GdL d) (LvE env) st s.A lo (placeLo s.mode) s.A.nx s.sb s.a S.A ∧ X = S.term

/-- **A built head with its arguments stands for `X`.** -/
def RestAt (env : Env) (d : Nat) (st : Store) (s : MS) (X : Expr) : Prop :=
  ∃ (T : Expr) (Xs : List Expr), st.decodeE s.t = some T ∧ T.WScoped d ∧ ArgsR (GdL d) (LvE env) st s.A 0 (placeLo s.mode) s.A.nx s.sb s.a Xs ∧
    X = Expr.mkAppN T Xs

/-- **The term `X` is the end of the loop**, or of `whnfCore` in its mode. -/
def Fin (env : Env) (eager : Bool) (d mode : Nat) (X : Expr) : Prop :=
  if mode = 1 then whnfCore .verified eager env d X true = .ok X else Ends .verified eager env d X X

theorem own_le_fuel : ownRounds < whnfLoopFuel := by unfold ownRounds whnfLoopFuel; decide

theorem hitRounds_le_fuel : hitRounds ≤ whnfLoopFuel := by unfold hitRounds whnfLoopFuel; decide

inductive Prog (env : Env) (eager : Bool) (d r : Nat) (cc : Bool) (X0 : Expr) (st : Store) (A : Area) : Nat → Nat → Nat → Nat → Expr → Prop
  | whnf {b n m k : Nat} {X : Expr} : cc = false → LUp .verified eager env d k X X0 → k + n + m ≤ ownRounds → m ≤ hitRounds → Prog env eager d r cc X0 st A 0 b n m X
  | core {b n m j : Nat} {X : Expr} : cc = true → CUp eager env d r j X X0 → 8 * j + m ≤ 32777 → Prog env eager d r cc X0 st A 1 b n m X
  | frame {b n m o k : Nat} {S x : Handle} {i : Nat} {SN : Name} {Sx : Expr} {af sbf : Nat} {Xs : List Expr} {X : Expr} :
      1 < o → A.Made o → st.viewE? (A.fK o) = some (.proj S i x) → st.decodeE (A.fK o) = some (.proj SN i Sx) → st.lbr (A.fK o) = 0 → st.decodeN S = some SN →
      st.decodeE x = some Sx → GdL d 0 Sx → A.r o 2 = Area.off af → A.r o 3 = Area.off sbf → b ≤ af → sbf ≤ Area.nSlots →
      ArgsR (GdL d) (LvE env) st A sbf (placeLo (A.fMode o)) o sbf af Xs → A.fMode o < o → A.fMode o ≠ 1 →
      LUp .verified eager env d k X Sx → k + m ≤ hitRounds →
      Prog env eager d r cc X0 st A (A.fMode o) sbf n m (Expr.mkAppN (.proj SN i Sx) Xs) → Prog env eager d r cc X0 st A o b n m X

section Terms

variable {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st st' : Store} {A A' : Area} {mode b n m : Nat} {X X' : Expr}

theorem ArgsR.le {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {lo bt hi sb a : Nat} {S : List Expr}
    (h : ArgsR Gd Lv st A lo bt hi sb a S) : a ≤ sb := by have := h.slots.1; lia

theorem placeLo_le {m m' : Nat} (h : m ≤ m') : placeLo m ≤ placeLo m' := by unfold placeLo; split <;> split <;> lia

theorem Prog.less {m' : Nat} (h : Prog env eager d r cc X0 st A mode b n m X) (hm : m' ≤ m) : Prog env eager d r cc X0 st A mode b n m' X := by
  induction h with
  | whnf h0 h1 h2 h3 => exact .whnf h0 h1 (by lia) (by lia)
  | core h0 h1 h2 => exact .core h0 h1 (by lia)
  | frame h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ ih =>
    exact .frame h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (by lia) (ih hm)

/-- The bound of the slots may fall. -/
theorem Prog.bound {b' : Nat} (h : Prog env eager d r cc X0 st A mode b n m X) (hb : b' ≤ b) : Prog env eager d r cc X0 st A mode b' n m X := by
  cases h with
  | whnf h0 h1 h2 h3 => exact .whnf h0 h1 h2 h3
  | core h0 h1 h2 => exact .core h0 h1 h2
  | frame h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    exact .frame h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 (Nat.le_trans hb h10) h11 h12 h13 h14 h15 h16 h17

theorem CoreChain.of_up {P : Expr → Prop} {j : Nat} {X' X W : Expr} (hu : Up .verified eager env true d X' X)
    (h : CoreChain .verified eager env true d P j X' W) : CoreChain .verified eager env true d P j X W := h.up hu

/-- **A step of `whnfCore`** (for the mode's flag) in front. -/
theorem Prog.up (h : Prog env eager d r cc X0 st A mode b n m X) (hu : Up .verified eager env (cM mode) d X' X) : Prog env eager d r cc X0 st A mode b n m X' := by
  cases h with
  | whnf h0 h1 h2 h3 => exact .whnf h0 (by simpa using hu.loop.trans h1) h2 h3
  | core h0 h1 h2 => exact .core h0 (fun j' W h => h1 j' W (h.up hu)) h2
  | frame h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    have hc : cM mode = false := by unfold cM; exact decide_eq_false (by lia)
    rw [hc] at hu
    exact .frame h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 (by simpa using hu.loop.trans h15) h16 h17

theorem Prog.step {s s' : TState} (h : Prog env eager d r cc X0 st A mode b n m s.term) (hs : CStep .verified eager env (cM mode) d s s') :
    Prog env eager d r cc X0 st A mode b n m s'.term := h.up hs.up

/-- **A round of the loop** in front, paid by one of `m`. -/
theorem Prog.round (h : Prog env eager d r cc X0 st A mode b n (m + 1) X) (h1 : mode ≠ 1) (hu : LUp .verified eager env d 1 X' X) :
    Prog env eager d r cc X0 st A mode b n m X' := by
  cases h with
  | whnf h0 g1 g2 g3 => exact .whnf h0 (hu.trans g1) (by lia) (by lia)
  | core h0 g1 g2 => exact absurd rfl h1
  | frame g1 g2 g3 g4 g4' g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 =>
    exact .frame g1 g2 g3 g4 g4' g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 (hu.trans g15) (by lia) (g17.less (Nat.le_succ m))

/-- **`j` rounds of the loop at once**, paid by as many. -/
theorem Prog.rounds {j : Nat} (h : Prog env eager d r cc X0 st A mode b n (m + j) X) (h1 : mode ≠ 1) (hu : LUp .verified eager env d j X' X) :
    Prog env eager d r cc X0 st A mode b n m X' := by
  cases h with
  | whnf h0 g1 g2 g3 => exact .whnf h0 (hu.trans g1) (by lia) (by lia)
  | core h0 g1 g2 => exact absurd rfl h1
  | frame g1 g2 g3 g4 g4' g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 =>
    exact .frame g1 g2 g3 g4 g4' g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 (hu.trans g15) (by lia) (g17.less (Nat.le_add_right m j))

/-- **An unfolding in `whnf_core`'s mode.** -/
theorem Prog.chain (h : Prog env eager d r cc X0 st A 1 b n (m + 8) X)
    (hu : ∀ j' W, CoreChain .verified eager env true d (Above env r) j' X' W → CoreChain .verified eager env true d (Above env r) (j' + 1) X W) :
    Prog env eager d r cc X0 st A 1 b n m X' := by
  cases h with
  | core h0 g1 g2 => exact .core h0 (fun j' W h => by have := g1 _ _ (hu j' W h); rwa [Nat.add_assoc] at this) (by lia)
  | frame g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd g1 (Nat.lt_irrefl _)

/-- **What the words say of the frames stays.** -/
theorem Prog.keep {b₀ : Nat} (h : Prog env eager d r cc X0 st A mode b n m X) (k : Kp env d st A b₀ (placeLo mode) st' A') (hb : b₀ ≤ b) :
    Prog env eager d r cc X0 st' A' mode b n m X := by
  induction h with
  | whnf h0 h1 h2 h3 => exact .whnf h0 h1 h2 h3
  | core h0 h1 h2 => exact .core h0 h1 h2
  | @frame b n m o k' S x i SN Sx af sbf Xs X h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ ih =>
    have hR := relOK_link env d
    have hx := k.ext
    have hle := h12.le
    have hw : ∀ k, k < 4 → A'.r o k = A.r o k := fun q hq => k.low o q h2 (by unfold placeLo; split <;> lia) hq
    have eK : A'.fK o = A.fK o := hw 1 (by lia)
    have eM : A'.fMode o = A.fMode o := hw 0 (by lia)
    have hma := k.made h2
    have hK := lbr_ext hx h4
    refine .frame (Xs := Xs) h1 hma (by rw [eK]; exact viewE_grow hx h3) (by rw [eK]; exact decodeE_ext hx h4) (by rw [eK, hK]; exact h4') (decodeN_ext hx h5)
      (decodeE_ext hx h6) h7
      (by rw [hw 2 (by lia)]; exact h8) (by rw [hw 3 (by lia)]; exact h9) h10 h11 ?_ (by rw [eM]; exact h13) (by rw [eM]; exact h14) h15 h16 ?_
    · rw [eM]
      exact k.args (by lia) (by lia) h12
    · rw [eM]
      exact ih (k.mono (Nat.le_refl _) (placeLo_le (Nat.le_of_lt h13))) (by lia)

theorem HeadAt.keep {s : MS} {lo b₀ : Nat} {L : Handle} (h : HeadAt env d st lo L s X) (k : Kp env d st s.A b₀ (placeLo s.mode) st' A') (hlo : b₀ ≤ lo)
    (ha : b₀ ≤ s.a) : HeadAt env d st' lo L { s with A := A' } X := by
  obtain ⟨T, S, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hR := relOK_link env d
  refine ⟨T, S, decodeE_ext k.ext h1, by rw [lbr_ext k.ext h1]; exact h2, h3.ext k.ext, h4, (k.envs hlo h5).monoHi k.nx,
    (k.args hlo ha h6).monoHi k.nx, h7⟩

theorem RestAt.keep {s : MS} (h : RestAt env d st s X) (k : Kp env d st s.A 0 (placeLo s.mode) st' A') : RestAt env d st' { s with A := A' } X := by
  obtain ⟨T, Xs, h1, h2, h3, h4⟩ := h
  have hR := relOK_link env d
  exact ⟨T, Xs, decodeE_ext k.ext h1, h2, (k.args (Nat.le_refl _) (Nat.zero_le _) h3).monoHi k.nx, h4⟩

end Terms

theorem whnf_of_lup {env : Env} {eager : Bool} {d k : Nat} {X X0 V : Expr} (h : LUp .verified eager env d k X X0) (hk : k < whnfLoopFuel)
    (hW : Ends .verified eager env d X V) : ConLeche.whnf .verified eager env d X0 = .ok V := by
  rw [whnf_unfold]
  show whnfLoop (pureFns .verified eager env) env d whnfLoopFuel X0 = _
  have := (h (whnfLoopFuel - k - 1 + 1) V).mp (hW _)
  rwa [show whnfLoopFuel - k - 1 + 1 + k = whnfLoopFuel by lia] at this

/-! ## What holds at a label -/

/-- The run's parameters on con-leche's side. -/
structure LkP where
  P : Env
  env : Env
  /-- `whnf_core`'s mode -/
  cc : Bool
  /-- the start -/
  X0 : Expr
  /-- the wanted field's structure -/
  SN : Name
  /-- the store at the start -/
  S0 : Store

/-- con-leche's rounds that this pass still has: a step stands for eight at the most (a kept head form, `HeadForm`), an unfolding for one; nine more, for the end
and for a form that is met when no step is left (`HandAt`). -/
def MS.paid (s : MS) : Nat := 8 * s.c + s.u + 9

theorem paid_pos (s : MS) : 0 < s.paid := by unfold MS.paid; lia

/-! ## What waits at a frame -/

structure Wait (w : WmP) (q : LkP) (st : Store) (s : MS) (S x : Handle) (i : Nat) (SN : Name) (Sx : Expr) (Xs : List Expr) : Prop where
  view : st.viewE? (s.A.fK s.mode) = some (.proj S i x)
  dec : st.decodeE (s.A.fK s.mode) = some (.proj SN i Sx)
  lbr : st.lbr (s.A.fK s.mode) = 0
  sn : st.decodeN S = some SN
  x : st.decodeE x = some Sx
  good : GdL w.d 0 Sx
  mode1 : s.A.fMode s.mode ≠ 1
  lt : s.A.fMode s.mode < s.mode
  made : s.A.Made s.mode
  a : s.sb ≤ s.A.fA s.mode
  sb : s.A.fSB s.mode ≤ Area.nSlots
  args : ArgsR (GdL w.d) (LvE q.env) st s.A (s.A.fSB s.mode) (placeLo (s.A.fMode s.mode)) s.mode (s.A.fSB s.mode) (s.A.fA s.mode) Xs
  prog : Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A (s.A.fMode s.mode) (s.A.fSB s.mode) s.n s.paid (Expr.mkAppN (.proj SN i Sx) Xs)

structure Popped (w : WmP) (q : LkP) (st : Store) (s : MS) (X : Expr) (S x : Handle) (i : Nat) (SN : Name) (Sx : Expr) (Xs : List Expr) (k : Nat) : Prop
    extends Wait w q st s S x i SN Sx Xs where
  run : LUp .verified w.eager q.env w.d k X Sx
  cnt : k + s.paid ≤ hitRounds

theorem Prog.pop {w : WmP} {q : LkP} {st : Store} {s : MS} {X : Expr} (h : Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X) (h1 : 1 < s.mode) :
    ∃ S x i SN Sx Xs k, Popped w q st s X S x i SN Sx Xs k := by
  generalize hm : s.mode = mode at h h1
  generalize hb : s.sb = b at h
  generalize hp : s.paid = m at h
  generalize hn : s.n = n at h
  cases h with
  | whnf => exact absurd h1 (by lia)
  | core => exact absurd h1 (by lia)
  | @frame _ _ _ _ k S x i SN Sx af sbf Xs _ g1 g2 g3 g4 g4' g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 =>
    subst hm; subst hb; subst hp; subst hn
    have ea : s.A.fA s.mode = af := by unfold Area.fA; rw [g8, Area.ix_off]
    have es : s.A.fSB s.mode = sbf := by unfold Area.fSB; rw [g9, Area.ix_off]
    exact ⟨S, x, i, SN, Sx, Xs, k, ⟨g3, g4, g4', g5, g6, g7, g14, g13, g2, by rw [ea]; exact g10, by rw [es]; exact g11, by rw [ea, es]; exact g12,
      by rw [es]; exact g17⟩, g15, g16⟩

theorem whnf_of_ends {P env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} {d k : Nat} {X X0 V : Expr} (hw : X0.WScoped d) (h : LUp .verified eager env d k X X0)
    (hk : k < ownRounds) (hW : Ends .verified eager env d X V) : ConLeche.whnf .verified eager env d X0 = .ok V ∧ SlotCount P env eager st .whnf X0 :=
  whnf_of_own henv hw (n := 0 + 1 + k) (by lia) ((h (0 + 1) V).mp (hW 0))

/-- **The run has come to its end `X`**: con-leche's head normal form of the start, or of the structure that a frame waits for, and the start is counted; in `whnf_core`'s
mode the end of the chain. -/
def Ended (w : WmP) (q : LkP) (st : Store) (s : MS) (X : Expr) : Prop :=
  (s.mode = 0 ∧ q.cc = false ∧ ConLeche.whnf .verified w.eager q.env w.d q.X0 = .ok X ∧ SlotCount q.P q.env w.eager st .whnf q.X0) ∨
  (s.mode = 1 ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A 1 s.sb s.n s.paid X ∧ whnfCore .verified w.eager q.env w.d X true = .ok X) ∨
  (1 < s.mode ∧ ∃ S x i SN Sx Xs, Wait w q st s S x i SN Sx Xs ∧ ConLeche.whnf .verified w.eager q.env w.d Sx = .ok X ∧ SlotCount q.P q.env w.eager st .whnf Sx)

/-- **The run's answer.** -/
def Res (w : WmP) (q : LkP) (st : Store) (V : Expr) : Prop :=
  if q.cc then ∃ j, j ≤ 4096 ∧ CoreChain .verified w.eager q.env true w.d (Above q.env w.rank) j q.X0 V
  else ConLeche.whnf .verified w.eager q.env w.d q.X0 = .ok V ∧ SlotCount q.P q.env w.eager st .whnf q.X0

def Lab.fresh : Lab → Bool
  | .again | .ret _ => false
  | _ => true

/-- **The run's term is known in its first round only**: it is the start, and the round began with all rounds left. -/
def Fst (q : LkP) (st : Store) (s : MS) : Prop := s.e0 ≠ 0 → st.decodeE s.e0 = some q.X0 ∧ ownRounds ≤ s.n + hitRounds

theorem Fst.of_eq {q : LkP} {st : Store} {s s' : MS} (h : Fst q st s) (h0 : s'.e0 = s.e0) (hn : s'.n = s.n) : Fst q st s' := by unfold Fst; rw [h0, hn]; exact h

theorem Fst.ext {q : LkP} {st st' : Store} {s : MS} (h : Fst q st s) (hx : st.Ext st') : Fst q st' s := fun h0 => ⟨decodeE_ext hx (h h0).1, (h h0).2⟩

/-- **No operation of the literals answers on the constant at the head** with its arguments (`Nat.succ` apart: it is a constructor). -/
def NatQ (w : WmP) (q : LkP) (st : Store) (s : MS) (X : Expr) : Prop :=
  ∀ N US, st.decodeE s.t = some (.const N US) → N ≠ natSuccName → reduceNat (pureFns .verified w.eager q.env) q.env w.d X = .ok none

/-- **What is handed over**: the term under way, or what a kept head form makes of it, met when no step was left to pay for it. -/
def HandAt (w : WmP) (q : LkP) (st : Store) (s : MS) (X : Expr) : Prop :=
  Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X ∨
  (s.mode ≠ 1 ∧ ∃ X' j, j ≤ hotRounds ∧ LUp .verified w.eager q.env w.d j X X' ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X')

/-- What holds of the head at a label. -/
def LkAt (w : WmP) (q : LkP) (st : Store) (l : Lab) (s : MS) : Prop :=
  match l with
  | .disp => ∃ X, HeadAt q.env w.d st s.sb 0 s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X
  | .ldisp => s.L ≠ 0 ∧ ∃ X, HeadAt q.env w.d st s.sb s.L s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X
  | .clink | .recr | .ctor => (∃ n us, st.viewE? s.t = some (.const n us)) ∧ (l = .ctor → s.mode ≠ 1 ∧ (s.mode = 0 → w.want = true) ∧
        ∃ N US cv nP nF T, st.decodeE s.t = some (.const N US) ∧ N ≠ natSuccName ∧ q.env.find? N = some (.ctorInfo cv nP nF T)) ∧
      ∃ X, HeadAt q.env w.d st s.sb 0 s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X ∧ NatQ w q st s X
  | .lim => s.u = 0 ∧ (∃ N US cv val hint, st.decodeE s.t = some (.const N US) ∧ q.env.find? N = some (.defnInfo cv val hint)) ∧
      ∃ X, HeadAt q.env w.d st s.sb 0 s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X
  | .pk => s.mode ≠ 1 ∧ st.lbr s.t = 0 ∧ (∃ S i x, st.viewE? s.t = some (.proj S i x)) ∧
      ∃ X, HeadAt q.env w.d st s.sb 0 s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X
  | .stop => ∃ X, HeadAt q.env w.d st 0 0 s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X ∧ Fin q.env w.eager w.d s.mode X
  | .hand => ∃ X, HeadAt q.env w.d st 0 0 s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X
  | .stopT => ∃ X, RestAt q.env w.d st s X ∧ Ended w q st s X
  | .handT => ∃ X, RestAt q.env w.d st s X ∧ HandAt w q st s X
  | .round => (s.e0 ≠ 0 → s.n = ownRounds) ∧ s.mode = 0 ∧ ∃ X, st.decodeE s.t = some X ∧ GdL w.d 0 X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A 0 s.sb s.n 0 X
  | .again | .old => s.mode = 0 ∧ ∃ X, st.decodeE s.t = some X ∧ X.WScoped w.d ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A 0 s.sb s.n 0 X
  | .frStop => 1 < s.mode ∧ ∃ X, st.decodeE s.t = some X ∧ X.WScoped w.d ∧ Ended w q st s X
  | .frHand => 1 < s.mode ∧ ∃ X, st.decodeE s.t = some X ∧ X.WScoped w.d ∧ HandAt w q st s X
  | .ret false => ∃ V, st.decodeE s.t = some V ∧ V.WScoped w.d ∧ Res w q st V
  | .ret true => q.cc = false ∧ w.want = true ∧ ∃ V M, ConLeche.whnf .verified w.eager q.env w.d q.X0 = .ok V ∧ reduceProjCore .verified q.env q.SN w.i V = some M ∧
      st.decodeE s.t = some M ∧ M.WScoped w.d

/-- What is handed over stays when the store and the area grow. -/
theorem HandAt.keep {w : WmP} {q : LkP} {st st' : Store} {s s' : MS} {X : Expr} (h : HandAt w q st s X)
    (k : Kp q.env w.d st s.A 0 (placeLo s.mode) st' s'.A) (e1 : s'.mode = s.mode) (e2 : s'.sb = s.sb) (e3 : s'.paid = s.paid) (e4 : s'.n = s.n) :
    HandAt w q st' s' X := by
  unfold HandAt
  rw [e1, e2, e3, e4]
  rcases h with h | ⟨h1, X', j, h2, h3, h4⟩
  · exact .inl (h.keep k (Nat.zero_le _))
  · exact .inr ⟨h1, X', j, h2, h3, h4.keep k (Nat.zero_le _)⟩

/-- Outside `whnf_core`'s mode it is under way, when no round of this pass is left. -/
theorem HandAt.last {w : WmP} {q : LkP} {st : Store} {s : MS} {X : Expr} (h : HandAt w q st s X) (h1 : s.mode ≠ 1) :
    Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n 0 X := by
  rcases h with h | ⟨-, X', j, h2, h3, h4⟩
  · exact h.less (Nat.zero_le _)
  · exact (h4.less (m' := 0 + j) (by unfold hotRounds at h2; unfold MS.paid; lia)).rounds h1 h3

/-- **The end of a run, from what it is for its start.** -/
theorem Ended.of_fin {w : WmP} {q : LkP} {st : Store} {s : MS} {X : Expr} (henv : EnvWF q.env) (hx : q.cc = false → q.X0.WScoped w.d)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X) (hE : Fin q.env w.eager w.d s.mode X) : Ended w q st s X := by
  have hpos := paid_pos s
  unfold Fin at hE
  rcases Nat.lt_trichotomy s.mode 1 with h | h | h
  · have h0 : s.mode = 0 := by lia
    rw [h0] at hP hE
    cases hP with
    | whnf g0 g1 g2 g3 =>
      obtain ⟨e1, e2⟩ := whnf_of_ends (P := q.P) (st := st) henv (hx g0) g1 (by lia) (by simpa using hE)
      exact .inl ⟨h0, g0, e1, e2⟩
    | frame h1 => exact absurd h1 (by lia)
  · rw [h] at hP hE
    exact .inr (.inl ⟨h, hP, by simpa using hE⟩)
  · obtain ⟨S, x, i, SN, Sx, Xs, k, hp⟩ := hP.pop h
    rw [ite_eq_right (by lia)] at hE
    have hh : hitRounds < ownRounds := by rw [ConLecheX86.Link.RoundBudget.ownRounds_eq]; unfold hitRounds; decide
    obtain ⟨e1, e2⟩ := whnf_of_ends (P := q.P) (st := st) henv hp.good.1.scope hp.run (by have := hp.cnt; lia) hE
    exact .inr (.inr ⟨h, S, x, i, SN, Sx, Xs, hp.toWait, e1, e2⟩)

theorem Ended.frame {w : WmP} {q : LkP} {st : Store} {s : MS} {X : Expr} (h : Ended w q st s X) (h1 : 1 < s.mode) :
    ∃ S x i SN Sx Xs, Wait w q st s S x i SN Sx Xs ∧ ConLeche.whnf .verified w.eager q.env w.d Sx = .ok X ∧ SlotCount q.P q.env w.eager st .whnf Sx := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · exact absurd h1 (by lia)
  · exact absurd h1 (by lia)
  · exact h

/-- What a put of a count asks stays when the store grows. -/
theorem slotCount_ext {P env : Env} {eager : Bool} {st st' : Store} {sl : ConLecheX86.Model.Slot} {a : Expr} (h : SlotCount P env eager st sl a) (hx : st.Ext st') :
    SlotCount P env eager st' sl a := fun h1 h2 => (h h1 h2).ext hx

/-- **What holds at the label `l`.** -/
structure Lk (w : WmP) (q : LkP) (l : Lab) (s : MS) (σ : RState) : Prop where
  kok : KOKL q.P q.env w.fe σ
  wf : s.A.Wf
  sb : s.sb ≤ Area.nSlots
  a : s.a ≤ s.sb
  e : Area.off s.e < 2 ^ 32
  /-- `whnf_core`'s mode has no unfolding of its own and no round -/
  core : s.mode = 1 → s.u = 0 ∧ s.n = ownRounds
  want : q.cc = true → w.want = false
  ext : q.S0.Ext σ.store
  sn : w.want = true → σ.store.decodeN w.sn = some q.SN
  x0 : q.cc = false → q.X0.WScoped w.d
  first : l.fresh = true → Fst q σ.store s
  at' : LkAt w q σ.store l s

/-! ## The routines' laws -/

/-- **What `wm_head` gives back** for `PE`: a term without a variable of the range 0, which may be kept where the constants of `PE` stand in the prefix. -/
def HeadGives (P : Env) (eager : Bool) (PE : Expr) (st : Store) (r : Handle) : Prop :=
  ∃ QE, st.decodeE r = some QE ∧ st.lbr r = 0 ∧ QE.hasFvar = false ∧ QE.looseBVarsBounded 0 = true ∧ (ResT P PE → HeadKept P eager PE QE)

/-- **What is asked of the environment, the knot and the routines that the machine calls.** -/
structure FnsLink (P env : Env) (w : WmP) : Prop where
  knot : KnotSpec P env w.fe w.eager w.k
  envwf : EnvWF env
  /-- the literals' names, in the environment of the table: the machine reads the table alone -/
  natk : NatKinds P
  /-- a constant found by its link is the one the view finds -/
  link : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env w.fe σ → w.fe.base.findH σ.store n = some c → w.fe.findV σ.store n = some c
  /-- **a kept value stands at a constant with its definition's number of levels** (`const_val_at` is called behind that test only) -/
  cvLen : ∀ {σ : RState} {k i : Handle} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}, KOKL P env w.fe σ →
    σ.constVal.get? k = some i → σ.store.decodeE k = some (.const K us) → env.find? K = some (.defnInfo cv v hint) → us.length = cv.levelParams.length
  force : ∀ {σ : RState} {A : Area} {lo bt hi i : Nat} {X : Expr}, KOKL P env w.fe σ → A.Wf → SlotR (GdL w.d) (LvE env) σ.store A lo bt hi i X →
    Runs P env w.fe σ (w.C.force A i) (fun st v => st.decodeE v.1 = some X ∧ v.1 ≠ 0 ∧ v.2.h i = v.1 ∧ Kp env w.d σ.store A 0 bt st v.2)
  inst : ∀ {σ : RState} {A : Area} {t : Handle} {e lo bt hi : Nat} {T : Expr} {V : List Expr}, KOKL P env w.fe σ → A.Wf → σ.store.decodeE t = some T →
    σ.store.lbr t < satLbr → EnvR (GdL w.d) (LvE env) σ.store A lo bt hi e V → GdL w.d V.length T →
    Runs P env w.fe σ (w.C.inst A t e) (fun st v => st.decodeE v.1 = some (T.instantiateList V) ∧ v.2.nx = A.nx ∧ Kp env w.d σ.store A 0 bt st v.2)
  lv : ∀ {σ : RState} {t L : Handle} {T T' : Expr}, KOKL P env w.fe σ → σ.store.decodeE t = some T → L ≠ 0 → LvR σ.store env L T T' →
    Runs P env w.fe σ (w.C.lv t L) (fun st v => st.decodeE v = some T')
  /-- the walk that puts a constant's levels and the values in at once, as the projection of an unfolded constant calls it -/
  lr : LrRuns P env w.fe w.C.lr
  /-- the iota step on the major alone, at a record that decodes to the one that the environment has under the name -/
  iota : ∀ {σ : RState} {c r m : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {K : Name} {US : List Level} {M : Expr}
    {CV : ConstantVal} {rs : List RecRule}, KOKL P env w.fe σ → σ.store.decCV cv = some CV → rules.mapM σ.store.decRule = some rs →
    env.find? K = some (.recInfo CV mI rP isK rs) → P.find? K = some (.recInfo CV mI rP isK rs) → σ.store.decodeN c = some K →
    σ.store.decodeE r = some (.const K US) → US.length = cv.lps.length → σ.store.decodeE m = some M → M.WScoped w.d →
    Runs P env w.fe σ (w.C.iota w.d c r (.recInfo cv mI rP isK rules) m) (fun st o => match o with
      | .no => ∀ ys : List Expr, ys.length = mI → (∀ y ∈ ys, y.WScoped w.d) →
          iotaRec .verified (pureFns .verified w.eager env) env w.d (Expr.mkAppN (.const K US) (ys ++ [M])) = .ok none
      | .ask => True
      | .fire body major nf => ∃ B H fs, st.decodeE body = some B ∧ B.WScoped w.d ∧ st.decodeE major = some (Expr.mkAppN H fs) ∧ nf ≤ fs.length ∧
          (∀ f ∈ fs, f.WScoped w.d) ∧ ∀ ys : List Expr, ys.length = mI → (∀ y ∈ ys, y.WScoped w.d) →
            iotaRec .verified (pureFns .verified w.eager env) env w.d (Expr.mkAppN (.const K US) (ys ++ [M])) =
              .ok (some (B.instantiateList ((ys ++ [M]).take (min rP (mI + 1)) ++ fs.drop (fs.length - nf)).reverse)))
  /-- the whole rule -/
  iotaRec : ∀ {σ : RState} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {K : Name} {US : List Level} {as : List Handle}
    {As : List Expr} {CV : ConstantVal} {rs : List RecRule}, KOKL P env w.fe σ → σ.store.decCV cv = some CV → rules.mapM σ.store.decRule = some rs →
    env.find? K = some (.recInfo CV mI rP isK rs) → σ.store.decodeN c = some K →
    σ.store.decodeLs us = some US → US.length = cv.lps.length → σ.store.decodeList as = some As → As.length = mI + 1 → (∀ a ∈ As, a.WScoped w.d) →
    Runs P env w.fe σ (w.C.iotaRec w.d c us (.recInfo cv mI rP isK rules) as) (fun st o => ∃ oE,
      ConLeche.iotaRec .verified (pureFns .verified w.eager env) env w.d (Expr.mkAppN (.const K US) As) = .ok oE ∧ OptSim w.d st o oE)
  seenBy : ∀ {σ : RState} (h : Handle) (i : Nat), KOKL P env w.fe σ → Runs P env w.fe σ (w.C.seenBy h i) (fun _ _ => True)
  askRaw : ∀ {σ : RState} (h : Handle), KOKL P env w.fe σ → Runs P env w.fe σ (w.C.askRaw h) (fun _ _ => True)
  enter : ∀ {σ : RState}, KOKL P env w.fe σ → Runs P env w.fe σ w.C.enter (fun _ _ => True)
  leave : ∀ {σ : RState}, KOKL P env w.fe σ → Runs P env w.fe σ w.C.leave (fun _ _ => True)
  /-- a name without an operation's number is no operation -/
  num : ∀ {σ : RState} {n : Handle} {N : Name}, KOKL P env w.fe σ → σ.store.decodeN n = some N → w.C.num n ≤ 8 ∨ 24 < w.C.num n →
    N ≠ byteArraySizeName ∧ N ∉ natBinNames
  /-- an operation of the literals is a definition, where the table has it -/
  opKind : ∀ {N : Name} {c : ConstantInfo}, N ∈ natBinNames ∨ N = byteArraySizeName → P.find? N = some c → ∃ cv v hint, c = .defnInfo cv v hint
  /-- no recursor bears an operation's name, a block's temporary ones included -/
  opRec : ∀ {N : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}, N ∈ natBinNames → env.find? N ≠ some (.recInfo cv mI rP isK rules)
  /-- a projection table has the level names of its structure -/
  tabLv : ∀ {σ : RState} {S : Handle} {T : ProjTableH} {cv : CValH} {caps : IndCapsH}, KOKL P env w.fe σ → w.fe.base.findTableH σ.store S = some T →
    w.fe.base.findH σ.store S = some (.indInfo cv caps) → cv.lps.length = T.levelParams.length
  /-- no structure's constructor is `Nat.succ` -/
  tabSucc : ∀ {σ : RState} {SN : Name} {i : Nat} {E : ProjEntry}, KOKL P env w.fe σ → env.findProj? SN i = some E → E.ctor ≠ natSuccName
  /-- the numbers 9 to 22 are the operations on numbers -/
  numOp : ∀ {n : Handle}, 8 < w.C.num n → w.C.num n ≤ 22 → (natBinOpOfH? w.fe n).isSome = true
  /-- the head form of an application without a variable -/
  head : ∀ {σ : RState} {p : Handle} {PE : Expr} {k : Nat}, KOKL P env w.fe σ → σ.store.decodeE p = some PE → PE.hasFvar = false → 1 ≤ k →
    Runs P env w.fe σ (w.C.head p w.d k) (fun st o => ∀ q, o = some q → HeadGives P w.eager PE st q)
  apps : ∀ {σ : RState} {f : Handle} {l : List Handle} {F : Expr} {L : List Expr}, KOKL P env w.fe σ → σ.store.decodeE f = some F → σ.store.decodeList l = some L →
    Runs P env w.fe σ (w.C.apps f l) (fun st r => st.decodeE r = some (Expr.mkAppN F L))
  /-- a head form that was made is kept -/
  keepHead : ∀ {σ : RState} {p q : Handle} {F X : Expr}, KOKL P env w.fe σ → σ.store.decodeE p = some (.app F X) → (Expr.app F X).hasFvar = false →
    (Expr.app F X).looseBVarsBounded 0 = true → HeadGives P w.eager (.app F X) σ.store q → Runs P env w.fe σ (w.C.keepHead p q) (fun _ _ => True)

/-! ## Runs from a label -/

theorem runs_ite {P env : Env} {fe : EnvV} {α : Type} {σ : RState} {c : Prop} [Decidable c] {x y : RM α} {R : Store → α → Prop}
    (hx : c → Runs P env fe σ x R) (hy : ¬ c → Runs P env fe σ y R) : Runs P env fe σ (if c then x else y) R := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx h
  · rw [ite_eq_right h]; exact hy h

/-- **Every answer of `m` from `σ` is a label with its state, where `Lk` holds.** -/
def Goes (w : WmP) (q : LkP) (σ : RState) (m : RM Next) : Prop := ∀ l s σ', m σ = .ok ((l, s), σ') → Lk w q l s σ'

section Goes

variable {w : WmP} {q : LkP} {σ : RState} {α : Type}

theorem Goes.pure {l : Lab} {s : MS} (h : Lk w q l s σ) : Goes w q σ (pure (l, s)) := by
  intro l' s' σ' hr
  cases hr; exact h

theorem Goes.throw {e : Stop} : Goes w q σ (throw e) := fun _ _ _ h => nomatch h

theorem Goes.bind {c : RM α} {f : α → RM Next} {Q : Store → α → Prop} (hc : Runs q.P q.env w.fe σ c Q)
    (hf : ∀ a σ₁, KOKL q.P q.env w.fe σ₁ → σ.store.Ext σ₁.store → Q σ₁.store a → Goes w q σ₁ (f a)) : Goes w q σ (c >>= f) := by
  intro l s σ' h
  obtain ⟨a, σ₁, h1, h2⟩ := RM.bind_ok.mp h
  obtain ⟨k1, x1, q1⟩ := hc a σ₁ h1
  exact hf a σ₁ k1 x1 q1 l s σ' h2

theorem Goes.read {c : RM α} {f : α → RM Next} {a : α} (hc : c σ = .ok (a, σ)) (hf : Goes w q σ (f a)) : Goes w q σ (c >>= f) := by
  intro l s σ' h
  rw [runBind hc] at h
  exact hf l s σ' h

/-- The room given back and taken again: the invariant does not read it. -/
theorem _root_.ConLecheX86.Link.KOKL.gv {P env : Env} {fe : EnvV} {σ : RState} (h : KOKL P env fe σ) : KOKL P env fe (gvS σ) := h.hm _ rfl rfl
theorem _root_.ConLecheX86.Link.KOKL.tk {P env : Env} {fe : EnvV} {σ : RState} (h : KOKL P env fe σ) : KOKL P env fe (tkS σ) := h.hm _ rfl rfl

theorem _root_.ConLecheX86.Link.KOKL.ga {P env : Env} {fe : EnvV} {σ : RState} (h : KOKL P env fe σ) : KOKL P env fe (gaS σ) := h.hm _ rfl rfl
theorem _root_.ConLecheX86.Link.KOKL.ta {P env : Env} {fe : EnvV} {σ : RState} (h : KOKL P env fe σ) : KOKL P env fe (taS σ) := h.hm _ rfl rfl

theorem Lk.ta {l : Lab} {s : MS} (h : Lk w q l s σ) : Lk w q l s (taS σ) where
  kok := h.kok.ta
  wf := h.wf
  sb := h.sb
  a := h.a
  e := h.e
  core := h.core
  want := h.want
  ext := by rw [taS_store]; exact h.ext
  sn := by rw [taS_store]; exact h.sn
  x0 := h.x0
  first := by rw [taS_store]; exact h.first
  at' := by rw [taS_store]; exact h.at'

theorem Lk.tk {l : Lab} {s : MS} (h : Lk w q l s σ) : Lk w q l s (tkS σ) where
  kok := h.kok.tk
  wf := h.wf
  sb := h.sb
  a := h.a
  e := h.e
  core := h.core
  want := h.want
  ext := by rw [tkS_store]; exact h.ext
  sn := by rw [tkS_store]; exact h.sn
  x0 := h.x0
  first := by rw [tkS_store]; exact h.first
  at' := by rw [tkS_store]; exact h.at'

theorem Goes.runAsked {α : Type} {c : RM α} {f : α → RM Next} {a : α} (h : c σ = .ok (a, σ.asked)) (hf : Goes w q σ.asked (f a)) : Goes w q σ (c >>= f) := fun l s σ' hr => by
  rw [runBind h] at hr; exact hf l s σ' hr

theorem Goes.give {f : Unit → RM Next} (hf : Goes w q (gvS σ) (f ())) : Goes w q σ (giveM >>= f) := fun l s σ' h => hf l s σ' h
theorem Goes.take {f : Unit → RM Next} (hf : Goes w q (tkS σ) (f ())) : Goes w q σ (takeM >>= f) := fun l s σ' h => hf l s σ' h

theorem Goes.giveA {f : Unit → RM Next} (hf : Goes w q (gaS σ) (f ())) : Goes w q σ (giveAM >>= f) := fun l s σ' h => hf l s σ' h
theorem Goes.takeA {f : Unit → RM Next} (hf : Goes w q (taS σ) (f ())) : Goes w q σ (takeAM >>= f) := fun l s σ' h => hf l s σ' h

theorem Goes.bind_read {c : RM α} {f : α → RM Next} (hc : ∀ a σ₁, c σ = .ok (a, σ₁) → σ₁ = σ) (hf : ∀ a, c σ = .ok (a, σ) → Goes w q σ (f a)) :
    Goes w q σ (c >>= f) := by
  intro l s σ' h
  obtain ⟨a, σ₁, h1, h2⟩ := RM.bind_ok.mp h
  obtain rfl := hc a σ₁ h1
  exact hf a h1 l s σ' h2

theorem Goes.ite {c : Prop} [Decidable c] {x y : RM Next} (hx : c → Goes w q σ x) (hy : ¬ c → Goes w q σ y) : Goes w q σ (if c then x else y) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx h
  · rw [ite_eq_right h]; exact hy h

theorem lbrM_at (h : Handle) (σ : RState) : lbrM h σ = .ok (σ.store.lbr h, σ) := rfl
theorem hasLPM_run (h : Handle) (σ : RState) : hasLPM h σ = .ok (σ.store.hasLP h, σ) := rfl
theorem linkC_at (fe : EnvV) (n : Handle) (σ : RState) : linkC fe n σ = .ok (fe.base.findH σ.store n, σ) := rfl
theorem linkT_run (fe : EnvV) (n : Handle) (σ : RState) : linkT fe n σ = .ok (fe.base.findTableH σ.store n, σ) := rfl
theorem keptVal_run (h : Handle) (σ : RState) : keptVal h σ = .ok (σ.constVal.get? h, σ) := rfl

theorem view_run {h : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := Red.view_ok.mpr ⟨hv, rfl⟩

theorem frameK_run {σ : RState} {s : MS} {S x : Handle} {i : Nat} (hv : σ.store.viewE? (s.A.fK s.mode) = some (.proj S i x)) : frameK s σ = .ok ((S, i, x), σ) := by
  unfold frameK; rw [runBind (view_run hv)]; rfl

end Goes

/-! ## Closed terms by their stored range -/

theorem gd0_of_lbr {st : Store} {d : Nat} (hwf : st.WF) {t : Handle} {X : Expr} (hd : st.decodeE t = some X) (hw : X.WScoped d) (h0 : st.lbr t = 0) :
    GdL d 0 X := by
  have hs : st.lbr t < satLbr := by rw [h0]; decide
  refine ⟨⟨bounded_iff.mpr ?_, hw⟩, (noSat_iff hwf hd).mp hs⟩
  rw [← (lbr_spec hwf hd).2 hs, h0]
  exact Nat.le_refl _

theorem lbr_of_gd0 {st : Store} {d : Nat} (hwf : st.WF) {t : Handle} {X : Expr} (hd : st.decodeE t = some X) (h : GdL d 0 X) : st.lbr t = 0 := by
  rw [(lbr_spec hwf hd).2 ((noSat_iff hwf hd).mpr h.2)]; exact Nat.le_zero.mp (bounded_iff.mp h.1.bound)

/-- A term is bounded by its stored range. -/
theorem gd_lbr {st : Store} {d n : Nat} (hwf : st.WF) {t : Handle} {T : Expr} (hd : st.decodeE t = some T) (hg : GdL d n T) :
    GdL d (st.lbr t) T ∧ st.lbr t ≤ n := by
  have h := (lbr_spec hwf hd).2 ((noSat_iff hwf hd).mpr hg.2)
  exact ⟨⟨⟨bounded_iff.mpr (by rw [h]; exact Nat.le_refl _), hg.1.scope⟩, hg.2⟩, by rw [h]; exact bounded_iff.mp hg.1.bound⟩

theorem LvR.noSat {st : Store} {env : Env} {L : Handle} {T T' : Expr} (h : LvR st env L T T') : NoSat T' ↔ NoSat T := by
  rcases h with ⟨_, rfl⟩ | ⟨_, K, us, cv, v, hint, _, _, _, rfl⟩
  · exact Iff.rfl
  · exact noSat_levels

/-- The bound of a term with its levels is that of the term as it stands. -/
theorem LvR.gd {st : Store} {env : Env} {L : Handle} {T T' : Expr} {d n m : Nat} (h : LvR st env L T T') (hg : GdL d n T') (hb : T.bvarBound ≤ m) :
    GdL d m T' := ⟨⟨bounded_iff.mpr (by rw [(relOK_link env d).range h]; exact hb), hg.1.scope⟩, hg.2⟩

theorem GdL.mono {d n m : Nat} {X : Expr} (h : GdL d n X) (hm : n ≤ m) : GdL d m X := ⟨h.1.mono hm, h.2⟩
theorem GdL.closed {d : Nat} {X : Expr} (h : GdL d 0 X) (V : List Expr) : X.instantiateList V = X := h.1.closed V
theorem GdL.app {d n : Nat} {F A : Expr} (h : GdL d n (.app F A)) : GdL d n F ∧ GdL d n A :=
  ⟨⟨(Good.app.mp h.1).1, h.2.1⟩, ⟨(Good.app.mp h.1).2, h.2.2⟩⟩
theorem GdL.lam {d n : Nat} {t b : Expr} (h : GdL d n (.lam t b)) : GdL d (n + 1) b := ⟨h.1.lam, h.2.2⟩
theorem GdL.letE {d n : Nat} {t v b : Expr} (h : GdL d n (.letE t v b)) : GdL d n v ∧ GdL d (n + 1) b := ⟨⟨h.1.letE.1, h.2.2.1⟩, ⟨h.1.letE.2, h.2.2.2⟩⟩
theorem GdL.proj {d n : Nat} {S : Name} {i : Nat} {e : Expr} (h : GdL d n (.proj S i e)) : GdL d n e := ⟨h.1.proj, h.2⟩

/-- The state on con-leche's side. -/
theorem okOf {env : Env} {d : Nat} {st : Store} {A : Area} {lo bt hi lo' bt' hi' sb a e : Nat} {S : TState} (hg : GdL d S.V.length S.T)
    (hE : EnvR (GdL d) (LvE env) st A lo bt hi e S.V) (hA : ArgsR (GdL d) (LvE env) st A lo' bt' hi' sb a S.A) : S.OK d :=
  ⟨hg.1, fun v hv => (hE.good (gdInst_link d) v hv).1, fun a' ha => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    exact ((hA.slots.2 k hk).good (gdInst_link d)).1⟩

end ConLecheX86.Link.Head
