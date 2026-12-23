import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.Mdl
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

/-! ## `Red.runW` -/

theorem runW_eq {α : Type} (f : Store → Option (α × Store)) (σ : RState) :
    Red.runW f σ = match f σ.store with
      | some (a, st') => .ok (a, { σ with store := st' })
      | none => .error .exhausted := by
  unfold Red.runW
  cases h : f σ.store <;> simp [h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set, StateT.set,
    MonadStateOf.set]

theorem runW_ok_iff {α : Type} {f : Store → Option (α × Store)} {σ σ' : RState} {a : α} :
    Red.runW f σ = .ok (a, σ') ↔ ∃ st', f σ.store = some (a, st') ∧ σ' = { σ with store := st' } := by
  rw [runW_eq]
  cases hf : f σ.store with
  | none => simp
  | some p =>
    obtain ⟨b, st'⟩ := p
    constructor
    · intro h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨st', rfl, rfl⟩
    · rintro ⟨st'', h1, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rfl

/-! ## Live handles decode -/

theorem argsDec_of_live {st : Store} (hwf : st.WF2) {l : List Handle} (hl : ∀ h ∈ l, LiveE st h) :
    ∃ As, ArgsDec st l.toArray As := by
  refine ⟨l.toArray.map (fun h => (st.decodeE h).getD (.bvar 0)), by simp, ?_⟩
  intro i h h'
  simp only [Array.getElem_map]
  have hm : l.toArray[i] ∈ l := by simp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hl _ hm)
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (decodeE_isSome_of_view hwf.toWF hv)
  rw [hE]; rfl

/-- A live expression handle decodes. -/
theorem decodeE_isSome_of_live {st : Store} (hwf : st.WF2) {h : Handle} (hl : LiveE st h) :
    (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact decodeE_isSome_of_view hwf.toWF hv

/-! ## The bulk walks: the memo policy -/

def InstRevPolicyF2 : Prop :=
  ∀ (p : MemoPolicy) {st : Store} {e : Handle} {args : Array Handle} {As : Array Expr} {s n d : Nat},
    st.WF2 → ArgsDec st args As → instRevRangeWF2 p st e args s n d = instRevRangeWF2 memoNever st e args s n d

/-- **`instListAccW memoAlways` is the memo-free range walk on the reversed accumulator**. -/
theorem instListAcc_of_range (hpol : InstRevPolicyF2) {σ σ' : RState} {cur : Handle} {acc : List Handle} {v : Handle}
    (hwf : σ.store.WF2) (hl : ∀ h ∈ acc, LiveE σ.store h)
    (h : Red.instRevRangeF2 cur acc.reverse.toArray 0 acc.length 0 σ = .ok (v, σ')) :
    Red.runW (fun st => instListAccWF2 memoAlways st cur acc) σ = .ok (v, σ') := by
  have hl' : ∀ x ∈ acc.reverse, LiveE σ.store x := fun x hx => hl x (List.mem_reverse.1 hx)
  obtain ⟨As, ha⟩ := argsDec_of_live hwf hl'
  unfold Red.instRevRangeF2 at h
  rw [runW_eq] at h ⊢
  unfold instListAccWF2 instRevWF2
  rw [hpol memoAlways hwf ha]
  simpa using h

/-! ## `pi_residual`: the accumulator as a range -/

/-- The accumulator after the arguments `s .. i-1` (`[args[i-1], …, args[s]]`). -/
def accOf (args : List Handle) (s i : Nat) : List Handle := ((args.drop s).take (i - s)).reverse

theorem accOf_self (args : List Handle) (i : Nat) : accOf args i i = [] := by
  simp [accOf]

theorem accOf_reverse (args : List Handle) (s i : Nat) :
    (accOf args s i).reverse = (args.drop s).take (i - s) := by
  simp [accOf]

theorem accOf_length {args : List Handle} {s i : Nat} (hsi : s ≤ i) (hi : i ≤ args.length) :
    (accOf args s i).length = i - s := by
  simp [accOf]; omega

theorem accOf_succ {args : List Handle} {s i : Nat} (hsi : s ≤ i) (hi : i < args.length) :
    accOf args s (i + 1) = args[i] :: accOf args s i := by
  unfold accOf
  rw [show i + 1 - s = (i - s) + 1 by omega, List.take_add_one]
  have hg : (args.drop s)[i - s]? = some args[i] := by
    rw [List.getElem?_drop, show s + (i - s) = i by omega, List.getElem?_eq_getElem hi]
  rw [hg]
  simp

theorem accOf_ne_nil {args : List Handle} {s i : Nat} (hsi : s < i) (hi : i ≤ args.length) :
    accOf args s i ≠ [] := by
  intro h
  have := accOf_length (args := args) (Nat.le_of_lt hsi) hi
  rw [h] at this
  simp at this; omega

theorem accOf_mem {args : List Handle} {s i : Nat} {x : Handle} (h : x ∈ accOf args s i) : x ∈ args := by
  unfold accOf at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.1 h))

/-- The cells of the range `[s, i)` of a buffer, as handles: the reversed accumulator. -/
theorem hs_range (vs : List (BitVec 32)) (s i : Nat) :
    hs ((vs.drop s).take (i - s)) = (accOf (hs vs) s i).reverse := by
  rw [accOf_reverse]; simp [hs, List.map_drop, List.map_take]

theorem hs_length (vs : List (BitVec 32)) : (hs vs).length = vs.length := by simp [hs]

/-- The rest of `piResidualAccW memoAlways` from a state: accumulator, current term, arguments left. -/
noncomputable def piRem (acc : List Handle) (cur : Handle) (rest : List Handle) : RM (Option Handle) :=
  Red.runW (fun st => piResidualAccWF2 memoAlways st acc cur rest)

/-- A `forallE`: its body, one argument more in the accumulator. -/
theorem piRem_pi {acc : List Handle} {cur a ty b : Handle} {as : List Handle} {σ : RState}
    (hv : σ.store.viewE? cur = some (.forallE ty b)) :
    piRem acc cur (a :: as) σ = piRem (a :: acc) b as σ := by
  unfold piRem
  rw [runW_eq, runW_eq, piResidualAccWF2.eq_def]
  simp only [hv]

/-- A `bvar` with an empty accumulator: `none`. -/
theorem piRem_bvar_nil {cur a : Handle} {j : Nat} {as : List Handle} {σ : RState}
    (hv : σ.store.viewE? cur = some (.bvar j)) :
    piRem [] cur (a :: as) σ = .ok (none, σ) := by
  unfold piRem
  rw [runW_eq, piResidualAccWF2.eq_def]
  simp only [hv]

/-- A node that is neither a `forallE` nor a `bvar`: `none`. -/
theorem piRem_other {acc : List Handle} {cur a : Handle} {v : NodeE} {as : List Handle} {σ : RState}
    (hv : σ.store.viewE? cur = some v) (hpi : ∀ ty b, v ≠ .forallE ty b) (hbv : ∀ j, v ≠ .bvar j) :
    piRem acc cur (a :: as) σ = .ok (none, σ) := by
  unfold piRem
  rw [runW_eq, piResidualAccWF2.eq_def]
  simp only [hv]
  all_goals (cases v <;> first | rfl | exact absurd rfl (hpi _ _) | exact absurd rfl (hbv _))

/-- A `bvar` with a nonempty accumulator: the bulk instantiation, then on with an empty accumulator. -/
theorem piRem_bvar_cons {acc : List Handle} {cur a e' : Handle} {j : Nat} {as : List Handle} {σ σ' : RState}
    (hv : σ.store.viewE? cur = some (.bvar j)) (hne : acc ≠ [])
    (h : Red.runW (fun st => instListAccWF2 memoAlways st cur acc) σ = .ok (e', σ')) :
    piRem acc cur (a :: as) σ = piRem [] e' (a :: as) σ' := by
  obtain ⟨st', hf, rfl⟩ := runW_ok_iff.1 h
  unfold piRem
  rw [runW_eq, runW_eq, piResidualAccWF2.eq_def]
  simp only [hv]
  cases acc with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [hf]

/-- The end of the arguments: the bulk instantiation is the answer. -/
theorem piRem_end {acc : List Handle} {cur r : Handle} {σ σ' : RState}
    (h : Red.runW (fun st => instListAccWF2 memoAlways st cur acc) σ = .ok (r, σ')) :
    piRem acc cur [] σ = .ok (some r, σ') := by
  obtain ⟨st', hf, rfl⟩ := runW_ok_iff.1 h
  unfold piRem
  rw [runW_eq, piResidualAccWF2.eq_def]
  simp only [hf]

/-! ## `inst_spine` -/

/-- `args.length = t + 1`: the memo-free range walk on the whole array. -/
theorem instSpineH_bulk (hpol : InstRevPolicyF2) {args : List Handle} {t : Nat} {e : Handle} {σ : RState}
    (hlen : args.length = t + 1) (hwf : σ.store.WF2) (hl : ∀ h ∈ args, LiveE σ.store h) :
    Red.instSpineHF2 args t e σ = Red.instRevRangeF2 e args.toArray 0 args.length 0 σ := by
  obtain ⟨As, ha⟩ := argsDec_of_live hwf hl
  unfold Red.instSpineHF2 Red.instRevRangeF2
  rw [runW_eq, runW_eq]
  unfold instSpineWF2
  rw [if_pos hlen]
  unfold instRevWF2
  rw [hpol memoAlways hwf ha]
  simp

/-- The rest of the chain `instSpineChainW` from a state. -/
noncomputable def chainRem (rest : List Handle) (t : Nat) (e : Handle) : RM Handle :=
  Red.runW (fun st => instSpineChainWF2 st rest t e)

theorem instSpineH_chain {args : List Handle} {t : Nat} {e : Handle} (hlen : args.length ≠ t + 1) :
    Red.instSpineHF2 args t e = chainRem args t e := by
  unfold Red.instSpineHF2 chainRem
  congr 1
  funext st
  unfold instSpineWF2
  rw [if_neg hlen]

theorem chainRem_nil (t : Nat) (e : Handle) (σ : RState) : chainRem [] t e σ = .ok (e, σ) := by
  unfold chainRem
  rw [runW_eq, instSpineChainWF2]

theorem chainRem_cons {a e e' : Handle} {as : List Handle} {t : Nat} {σ σ' : RState}
    (h : Red.inst1F2 e a t σ = .ok (e', σ')) : chainRem (a :: as) t e σ = chainRem as (t - 1) e' σ' := by
  unfold Red.inst1F2 at h
  obtain ⟨st', hf, rfl⟩ := runW_ok_iff.1 h
  unfold chainRem
  rw [runW_eq, runW_eq, instSpineChainWF2]
  simp only [hf]

end ConLecheX86.F2.Prove.F7.IotaB.Mdl
