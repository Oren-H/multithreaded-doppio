import ConLecheX86.Prove.Kept.LocRel
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.Kept

open ConLecheX86.Model (LWay RState)
open ConLecheX86.Prove.F7 (LiveE)

abbrev LGCells (S : BitVec 64) (l : LImg) : SepProp := LCells S l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 l.gen)

/-- **`LocRel` reads only `loc`, `lgen` and `localLog` of the state**: a step that keeps those three keeps it. -/
theorem LocRel.of_eq {s s' : RState} {l : LImg} (h : LocRel s l) (e1 : s'.loc = s.loc) (e2 : s'.lgen = s.lgen)
    (e3 : s'.localLog = s.localLog) : LocRel s' l where
  ok := h.ok
  lg := h.lg.trans e3.symm
  gen := h.gen.trans e2.symm
  gen_lt := by rw [e2]; exact h.gen_lt
  gen_pos := by rw [e2]; exact h.gen_pos
  sets j hj := by rw [e1]; exact h.sets j hj
  big j hj := by rw [e1]; exact h.big j hj

theorem LocRel.bump {s s' : RState} {l : LImg} (h : LocRel s l) (e1 : s'.loc = s.loc) (e2 : s'.lgen = s.lgen + 1)
    (e3 : s'.localLog = s.localLog) (hlt : s'.lgen < 2 ^ LM_GEN_BITS) : LocRel s' { l with gen := s'.lgen } where
  ok := ⟨h.ok.lg_le, h.ok.len, by show s'.lgen < 2 ^ 32; simp only [LM_GEN_BITS] at hlt; omega, h.ok.wrap⟩
  lg := h.lg.trans e3.symm
  gen := rfl
  gen_lt := hlt
  gen_pos := by rw [e2]; omega
  sets j hj := by rw [e1]; exact h.sets j hj
  big j hj := by rw [e1]; exact h.big j hj

/-- **`LocRel.bump` at the image's own generation**: after the bump the image's ghost is `l.gen + 1` (the word
`ovl_push` / a popping `ovl_pop_to` writes at `S + 528`), which is the model's `lgen + 1` by `LocRel.gen`. The form
`KeptKRel.bump` states. -/
theorem LocRel.bumpImg {s s' : RState} {l : LImg} (h : LocRel s l) (e1 : s'.loc = s.loc) (e2 : s'.lgen = s.lgen + 1)
    (e3 : s'.localLog = s.localLog) (hlt : s'.lgen < 2 ^ LM_GEN_BITS) : LocRel s' { l with gen := l.gen + 1 } where
  ok := ⟨h.ok.lg_le, h.ok.len, by
    show l.gen + 1 < 2 ^ 32
    have hg := h.gen
    simp only [LM_GEN_BITS] at hlt
    omega, h.ok.wrap⟩
  lg := h.lg.trans e3.symm
  gen := by show l.gen + 1 = s'.lgen; rw [e2, h.gen]
  gen_lt := hlt
  gen_pos := by rw [e2]; omega
  sets j hj := by rw [e1]; exact h.sets j hj
  big j hj := by rw [e1]; exact h.big j hj

theorem LocRel.gen_lt_limit_of_mod {s : RState} {l : LImg} (h : LocRel s l) (hm : l.gen % 2 ^ 32 < 2 ^ 28) :
    l.gen < LM_GEN_LIMIT := by
  rw [Nat.mod_eq_of_lt h.ok.gen_lt] at hm
  show l.gen < 2 ^ 28
  exact hm

/-! ### T15's values are live -/

/-- **T15's values are live**: every value a way of the model's phase memo holds -- in every set, at every
generation -- is a live expression node of the store. `KeptKRel.live`'s `MemoLive` reads `σ.memos` (the slot
read) only, so a T15 hit of the probe (`probeU`'s miss arm inside a phase) had no `LiveE` source.
Over every way rather than over `getL`: a bump keeps it with no work (`loc` and the store do
not move), a store step by `LiveE.ext`, a phase put given the written value's `LiveE`. The `getL` form is
`LocLive.getL`. -/
def LocLive (σ : RState) : Prop :=
  ∀ (j : Nat) (w₀ w₁ : Option LWay), σ.loc[j]? = some (w₀, w₁) →
    (∀ w, w₀ = some w → LiveE σ.store w.v) ∧ (∀ w, w₁ = some w → LiveE σ.store w.v)

/-- A way that answers is a way, and its answer is its value. -/
theorem wayAt_some {o : Option LWay} {sid gen : Nat} {k v : Nat} (h : LWay.at? o sid gen k = some v) :
    ∃ w, o = some w ∧ w.v = v := by
  cases o with
  | none => exact absurd h (by simp [LWay.at?])
  | some w =>
    refine ⟨w, rfl, ?_⟩
    simp only [LWay.at?, Option.bind_some] at h
    split at h
    · exact Option.some.inj h
    · exact absurd h (by simp)

/-- **The `getL` form**: what the phase memo answers is live. -/
theorem LocLive.getL {σ : RState} (h : LocLive σ) {sid : Nat} {k v : Nat} (hg : σ.getL sid k = some v) :
    LiveE σ.store v := by
  unfold ConLecheX86.Model.RState.getL at hg
  cases hj : σ.loc[ConLecheX86.Model.locSet σ.localLog k sid σ.lgen]? with
  | none => simp [hj] at hg
  | some p =>
    obtain ⟨w₀, w₁⟩ := p
    obtain ⟨h0, h1⟩ := h _ w₀ w₁ hj
    simp only [hj] at hg
    cases hw : LWay.at? w₀ sid σ.lgen k with
    | some v0 =>
      rw [hw, Option.some_or] at hg
      obtain rfl : v0 = v := Option.some.inj hg
      obtain ⟨w, rfl, rfl⟩ := wayAt_some hw
      exact h0 w rfl
    | none =>
      rw [hw, Option.none_or] at hg
      obtain ⟨w, rfl, rfl⟩ := wayAt_some hg
      exact h1 w rfl

/-- **A step that keeps `loc` and grows the store keeps `LocLive`**: a bump (`lgen` only), every step of the other
tables, a store step (`LiveE.ext`). -/
theorem LocLive.of_loc {σ σ' : RState} (h : LocLive σ) (e : σ'.loc = σ.loc) (hx : σ.store.Ext σ'.store) :
    LocLive σ' := by
  intro j w₀ w₁ hj
  rw [e] at hj
  obtain ⟨h0, h1⟩ := h j w₀ w₁ hj
  exact ⟨fun w hw => LiveE.ext hx (h0 w hw), fun w hw => LiveE.ext hx (h1 w hw)⟩

/-- **An empty phase memo is live** (the entry: `RState.init`'s `loc` is `{}`). -/
theorem LocLive.of_empty {σ : RState} (e : σ.loc = ∅) : LocLive σ := by
  intro j w₀ w₁ hj
  rw [e, Std.HashMap.getElem?_empty] at hj
  exact absurd hj (by simp)

/-- **A phase put keeps `LocLive`** when the value it writes is live: the new way 0 holds that value, the new way 1
the old way 0, and the store does not move. -/
theorem LocLive.putL {σ : RState} (h : LocLive σ) {sid k v : Nat} (hv : LiveE σ.store v) :
    LocLive (σ.putLRaw sid k v) := by
  intro j w₀ w₁ hj
  simp only [ConLecheX86.Model.RState.putLRaw, Std.HashMap.getElem?_insert, beq_iff_eq] at hj
  show (∀ w, w₀ = some w → LiveE σ.store w.v) ∧ (∀ w, w₁ = some w → LiveE σ.store w.v)
  split at hj
  · rename_i e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · obtain rfl := Option.some.inj hw; exact hv
    · cases hj' : σ.loc[ConLecheX86.Model.locSet σ.localLog k sid σ.lgen]? with
      | none => simp [hj'] at hw
      | some p =>
        obtain ⟨a, b⟩ := p
        simp only [hj'] at hw
        exact (h _ a b hj').1 w hw
  · exact h j w₀ w₁ hj

end ConLecheX86.Prove.Kept
