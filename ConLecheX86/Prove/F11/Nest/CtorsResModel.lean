import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M3a.RedBase

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Nest.CtorsResM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux

/-! ## M3a's handle readers are the pure readings -/

/-- `Red.appFnS` is `appFnP` at a live node of a well-formed store. -/
theorem appFnS_eqP {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    Red.appFnS st h = some (appFnP st h) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.appFnS, appFnP_app hv (lt3 hf3)]
    simp only [hv, lt3 hf3, ↓reduceIte]
    exact appFnS_eqP hwf f hf
  | _ =>
    rw [Red.appFnS, appFnP_not (by intro f a h; cases h.symm.trans hv)]
    simp only [hv]
termination_by h
decreasing_by exact lt3 hf3

/-- `Red.numArgsS h n` is `n` plus the length of `appArgsP h` at a live node of a well-formed store. -/
theorem numArgsS_eqP {st : Store} (hwf : st.WF) (h : Handle) (n : Nat) (hl : LiveX st h) :
    Red.numArgsS st h n = some (n + (appArgsP st h).length) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.numArgsS, appArgsP_app hv (lt3 hf3)]
    simp only [hv, lt3 hf3, ↓reduceIte]
    rw [numArgsS_eqP hwf f (n + 1) hf, List.length_append, List.length_singleton]
    congr 1
    omega
  | _ =>
    rw [Red.numArgsS, appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    simp only [hv, List.length_nil, Nat.add_zero]
termination_by h
decreasing_by exact lt3 hf3

/-- **Every argument of a spine is a live expression node** (on a well-formed store, at a live node). -/
theorem appArgsP_live {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    ∀ a ∈ appArgsP st h, LiveX st a := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, ⟨ha, -⟩⟩ := kids hwf hv
    rw [appArgsP_app hv (lt3 hf3)]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact appArgsP_live hwf f hf x hx
    · rw [List.mem_singleton.mp hx]; exact ha
  | _ =>
    rw [appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    intro x hx
    cases hx
termination_by h
decreasing_by exact lt3 hf3

/-! ## The runs of the model -/

variable {σ : Type} [IndCtx σ]

/-- **`nestResHead cur`** on a live `cur < 2 ^ 32` of a well-formed store: the head's node's tag is `fvar`, the
state unchanged. -/
theorem nestResHead_run (s : σ) (hwf : (IndCtx.store s).WF) {e : Handle} (hl : LiveX (IndCtx.store s) e)
    (h32 : e < 2 ^ 32) {h : Handle} (hh : Red.appFnS (IndCtx.store s) e = some h) {v : NodeE}
    (hv : (IndCtx.store s).viewE? h = some v) :
    (nestResHead (σ := σ) e).run s = .ok (tagE v == ETag.fvar, s) := by
  rw [appFnS_eqP hwf e hl] at hh
  cases hh
  unfold nestResHead
  rw [StateT.run_bind, getAppFn_run hwf coreWalkFuel e hl (lt_fuel h32), ok_bind, StateT.run_bind,
    tagOf_run hv, ok_bind]
  rfl

/-- **`getAppArgs coreWalkFuel cur`** on a live `cur < 2 ^ 32` of a well-formed store: `appArgsP`, the state
unchanged. -/
theorem getAppArgs_runP (s : σ) (hwf : (IndCtx.store s).WF) {e : Handle} (hl : LiveX (IndCtx.store s) e)
    (h32 : e < 2 ^ 32) :
    (getAppArgs (σ := σ) coreWalkFuel e).run s = .ok (appArgsP (IndCtx.store s) e, s) :=
  getAppArgs_run hwf coreWalkFuel e hl (lt_fuel h32)

/-- `spine_len`'s count is the length of the model's `getAppArgs`. -/
theorem len_eq {st : Store} (hwf : st.WF) {e : Handle} (hl : LiveX st e) {k : Nat}
    (hk : Red.numArgsS st e 0 = some k) : k = (appArgsP st e).length := by
  rw [numArgsS_eqP hwf e 0 hl, Nat.zero_add] at hk
  exact (Option.some.inj hk).symm

/-! ## The tag byte -/

/-- **The tag byte test of the text** (`cmpb $2, 0(%r15,%rdx,8)`) at the head's arena word: tag `2` exactly for an
`fvar` node. -/
theorem tag2_iff {v : NodeE} {w : BitVec 64} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v)) :
    BitVec.setWidth 8 w = 2#8 ↔ tagE v = ETag.fvar := by
  have e8 : BitVec.setWidth 8 w = 2#8 ↔ w.toNat % 256 = 2 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_setWidth] using this
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, h]
  rw [e8, ht]
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf, tagE]

/-- The test taken (`jne cl_reject` not taken): the head is an `fvar`. -/
theorem tag2_true {v : NodeE} {w : BitVec 64} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (he : BitVec.setWidth 8 w = 2#8) : (tagE v == ETag.fvar) = true := by
  rw [(tag2_iff ht).mp he]; rfl

end ConLecheX86.Prove.F11.Nest.CtorsResM
