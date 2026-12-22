import ConLecheX86.Prove.View.RBits
import ConLecheX86.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.Compose.Bridge.KeptPutFacts
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1
import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.Prove.Kept.Fresh (FArgs fCells freshStore FreshWords NameOK)

set_option maxRecDepth 1000000

namespace ConLecheX86.Compose.F7Edges10

open ConLecheX86.Compose.Bridge.Kept (KeptKRel FreshEnv PutLaws PutWords StorePut PutStep PutShape MemoLive
  storePut_refl putWords_refl putWords_of_freshW isE_res ext_of_res envV_ovl_nil freshFor_shape putShape_refl
  memoLive_iff live'_store live'_putB geom_of_put stackArea_top area48 kgeom_refl ext_refl)

variable [XHost] {V : KView}

/-! ## A chain of two refreshes is one store step -/

/-- Two res-only store changes are one. -/
theorem store_res_trans {st st1 st2 : Store} (h1 : st1 = { st with res := st1.res })
    (h2 : st2 = { st1 with res := st2.res }) : st2 = { st with res := st2.res } := by
  rw [h2, h1]

/-- **A node of the second step's store is a node of the first's**, because a refresh changes only R bits. -/
theorem node_res {st st1 : Store} (h : st1 = { st with res := st1.res }) {j : Nat}
    (hn : (st1.node? j).isSome) : (st.node? j).isSome := by
  rw [h] at hn
  exact hn

/-! ## The model state after `pm_put` -/

/-- A refresh extends the store. -/
theorem freshFor_ext {s s1 : RState} {fe : EnvV} {k : Handle} (h : s.freshFor fe k = some s1) :
    s.store.Ext s1.store := by
  rw [M.freshFor_def] at h
  split at h
  · cases h; exact ext_refl _
  · rw [fresh_eq] at h
    obtain ⟨st1, hst, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ext_of_res (Fresh.freshStore_res hst)

/-- The PAIR write keeps every field but the store and the PAIR. -/
theorem putB_shape (σ : RState) (st1 : Store) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    PutShape σ (({ σ with store := st1 } : RState).putB fe e a b r) := by
  unfold PutShape
  rw [M.putB_def]
  split
  · rw [M.putBRaw_def]
  · split
    · rw [M.putPRaw_def]
    · rfl

theorem pm_model {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hl : MemoLive σ) (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    putBM fe e a b r σ = .ok ((), s') ∧ PutShape σ s' ∧ MemoLive s' := by
  have h1 := freshFor_shape hf1
  have hx1 := freshFor_ext hf1
  rw [memoLive_iff] at hl
  rw [ConLecheX86.Link.putBM_run, hf1]
  cases hba : s1.store.resBit a with
  | false =>
    simp only [hba, Bool.false_eq_true, ↓reduceIte] at hif ⊢
    subst hif
    refine ⟨rfl, ?_, ?_⟩
    · rw [h1]; exact putB_shape σ s1.store fe e a b r
    · rw [memoLive_iff]
      refine live'_putB ?_ fe e a b r
      rw [h1]; exact live'_store hl hx1
  | true =>
    simp only [hba, ↓reduceIte] at hif ⊢
    obtain ⟨s2, hf2, rfl⟩ := hif
    have h2 := freshFor_shape hf2
    have hx2 := freshFor_ext hf2
    have h12 : s2 = ({ σ with store := s2.store } : RState) := by rw [h2, h1]
    refine ⟨by rw [hf2], ?_, ?_⟩
    · rw [h12]; exact putB_shape σ s2.store fe e a b r
    · rw [memoLive_iff]
      refine live'_putB ?_ fe e a b r
      rw [h12]
      exact live'_store hl (hx1.trans hx2)

theorem pm_rbase {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hwf : σ.store.WF) (hR : ConLecheX86.Prove.View.RBase σ.store fe) (hda : (σ.store.decodeE a).isSome)
    (hdb : (σ.store.decodeE b).isSome) (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    ConLecheX86.Prove.View.RBase s'.store fe := by
  have h1 := ConLecheX86.Prove.View.RBase.freshFor hwf hR rfl rfl hda hf1
  cases hba : s1.store.resBit a with
  | false =>
    simp only [hba, Bool.false_eq_true, ↓reduceIte] at hif
    subst hif
    rw [ConLecheX86.Link.RState.store_putB]
    exact h1
  | true =>
    simp only [hba, ↓reduceIte] at hif
    obtain ⟨s2, hf2, rfl⟩ := hif
    have hwf1 := ConLecheX86.Prove.View.wf_freshFor hwf hf1
    have hdb1 : (s1.store.decodeE b).isSome := by
      obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hdb
      rw [ConLecheX86.Link.decodeE_ext (freshFor_ext hf1) heb]
      rfl
    rw [ConLecheX86.Link.RState.store_putB]
    exact ConLecheX86.Prove.View.RBase.freshFor hwf1 h1 rfl rfl hdb1 hf2

/-- `putB` writes the PAIR only. -/
theorem putB_pair (s : RState) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    ∃ p, s.putB fe e a b r = { s with pair := p } := by
  rw [M.putB_def]
  split
  · rw [M.putBRaw_def]; exact ⟨_, rfl⟩
  · split
    · rw [M.putPRaw_def]; exact ⟨_, rfl⟩
    · exact ⟨s.pair, rfl⟩

/-- **T15 through `pm_put`'s refreshes and its PAIR write**: T15, its generation and its log are kept and
the store only grows, so the state after the put has the `LocRel` and `LocLive` that `KeptKRel.back` asks for, at the same `li k` (a put that does not write T15 passes `li k`). -/
theorem pm_loc {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    s'.loc = σ.loc ∧ s'.lgen = σ.lgen ∧ s'.localLog = σ.localLog ∧ σ.store.Ext s'.store := by
  have h1 := freshFor_shape hf1
  have hx1 := freshFor_ext hf1
  have e1 : s1.loc = σ.loc ∧ s1.lgen = σ.lgen ∧ s1.localLog = σ.localLog :=
    ⟨(congrArg RState.loc h1 : s1.loc = _), (congrArg RState.lgen h1 : s1.lgen = _),
      (congrArg RState.localLog h1 : s1.localLog = _)⟩
  cases hba : s1.store.resBit a with
  | false =>
    simp only [hba, Bool.false_eq_true, ↓reduceIte] at hif
    subst hif
    obtain ⟨p, hp⟩ := putB_pair s1 fe e a b r
    rw [hp]
    exact ⟨e1.1, e1.2.1, e1.2.2, hx1⟩
  | true =>
    simp only [hba, ↓reduceIte] at hif
    obtain ⟨s2, hf2, rfl⟩ := hif
    have h2 := freshFor_shape hf2
    have hx2 := freshFor_ext hf2
    have e2 : s2.loc = s1.loc ∧ s2.lgen = s1.lgen ∧ s2.localLog = s1.localLog :=
      ⟨(congrArg RState.loc h2 : s2.loc = _), (congrArg RState.lgen h2 : s2.lgen = _),
        (congrArg RState.localLog h2 : s2.localLog = _)⟩
    obtain ⟨p, hp⟩ := putB_pair s2 fe e a b r
    rw [hp]
    exact ⟨e2.1.trans e1.1, e2.2.1.trans e1.2.1, e2.2.2.trans e1.2.2, hx1.trans hx2⟩

/-! ## The PAIR after a put keeps its geometry -/

/-! ## The knot's memory at `pm_put` -/

/-! ## The bridge -/

example : ConLecheX86.Text.Checker2.fn.pm_get = ConLecheX86.Text.F8Tower1.fn.pm_get := rfl
example : ConLecheX86.Text.Checker2.fn.pm_put = ConLecheX86.Text.F8Tower1.fn.pm_put := rfl

end ConLecheX86.Compose.F7Edges10
