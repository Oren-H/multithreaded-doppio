import AsmRead
import ConLecheX86.Prove.F11.Blk.MemberCountsC
import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M4b.BlockShape
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux
import X86WP.Mech.Contract
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32)

/-! ## The text -/

namespace ConLecheX86.Prove.F11.Blk.MC

open Kraken.X64.Parser

end ConLecheX86.Prove.F11.Blk.MC

/-! ## The model, as pure values -/

namespace ConLecheX86.Prove.F11.Blk.MC

open ConLecheX86.Model.Store ConLeche
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewBind_apply)

set_option linter.unusedVariables false

theorem words_e_ge (w : NodeE) : 3 ≤ (Node.e w).words := by
  cases w <;> simp only [Node.words] <;> (try split) <;> omega

theorem viewE_isSome_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome = true) :
    (st.viewE? c).isSome = true := by
  cases hv : st.viewE? c with
  | some _ => rfl
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact hd

theorem node_of_viewE {st : Store} {h : Handle} {w : NodeE} (hv : st.viewE? h = some w) :
    st.node? h = some (.e w) := by
  unfold viewE? at hv
  split at hv
  · rename_i v hn; cases hv; exact hn
  · cases hv

theorem below3 {st : Store} (hwf : st.WF) {h c : Handle} {w : NodeE} (hv : st.viewE? h = some w)
    (hc : (st.viewE? c).isSome = true) (hlt : c < h) : c + 3 ≤ h := by
  obtain ⟨wc, hvc⟩ := Option.isSome_iff_exists.mp hc
  have hn := node_of_viewE hv
  have hnc := node_of_viewE hvc
  unfold node? at hn hnc
  obtain ⟨ent, he, hent⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨entc, hec, hentc⟩ := Option.map_eq_some_iff.mp hnc
  have := hwf.apart c entc h ent hec he hlt
  have h3 := words_e_ge wc
  rw [hentc] at this
  simp only [Handle] at *
  omega

/-- The body of a `forallE` node of a well-formed store: an expression node, 3 words or more below. -/
theorem pi_body {st : Store} (hwf : st.WF) {h ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) :
    (st.viewE? b).isSome = true ∧ b + 3 ≤ h ∧ ty < h := by
  have hn := node_of_viewE hv
  have hk := hwf.kids_lt hn
  have hd := hwf.decodes_of_node hn
  simp only [Decodes] at hd
  rw [ConLecheX86.Link.decodeE_view_lt hv hk] at hd
  simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hk
  simp only [ConLecheX86.Link.opt2_isSome, Bool.and_eq_true] at hd
  exact ⟨viewE_isSome_of_decodeE hd.2, below3 hwf hv (viewE_isSome_of_decodeE hd.2) hk.2, hk.1⟩

/-! ### The monad -/

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {a : α}
    (h : x s = .ok (a, s')) : (x >>= f) s = f a s' := by
  show StateT.bind x f s = _
  unfold StateT.bind
  rw [h]; rfl

/-! ### `piBinders` -/

/-- The domains of the leading `forallE` binders of the term at `h` (outermost first) and the first body that is
no `forallE` (M4b `piBinders`'s value). -/
def piBindP (st : Store) (h : Handle) : List Handle × Handle :=
  match st.viewE? h with
  | some (.forallE ty b) => if hc : b < h then (ty :: (piBindP st b).1, (piBindP st b).2) else ([], h)
  | _ => ([], h)
termination_by h
decreasing_by all_goals exact hc

theorem piBindP_pi {st : Store} {h ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) (hb : b < h) :
    piBindP st h = (ty :: (piBindP st b).1, (piBindP st b).2) := by
  rw [piBindP.eq_1, hv]; exact dite_eq_left hb

theorem piBindP_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ ty b, v ≠ .forallE ty b) : piBindP st h = ([], h) := by
  rw [piBindP.eq_1, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem lt3 {h c : Nat} (hc : c + 3 ≤ h) : c < h := by omega

theorem fuel_lt {h c fuel : Nat} (hc : c + 3 ≤ h) (hlt : h < 3 * (fuel + 1)) : c < 3 * fuel := by
  omega

theorem lt_fuel {e : Nat} (h32 : e < 2 ^ 32) : e < 3 * coreWalkFuel := by
  unfold coreWalkFuel; omega

omit [IndCtx σ] in
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem piBinders_runP {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle),
    ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    (piBinders (σ := σ) fuel h).run s = .ok (piBindP (IndCtx.store s) h, s)
  | 0, h, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, hvs, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    rw [piBinders.eq_2, StateT.run_bind]
    rw [show (tagOf h : AM σ ETag).run s = .ok (ConLecheX86.Link.Ind.Facts.ExprOpsAux.tagV w, s) by
      show (tagOf h : AM σ ETag) s = _
      rw [ExprOpsAux.tagOf_apply, hv]]
    rw [ok_bind]
    cases w with
    | forallE ty b =>
      obtain ⟨hb, hb3, -⟩ := pi_body hwf hv
      rw [piBindP_pi hv (lt3 hb3)]
      simp only [ConLecheX86.Link.Ind.Facts.ExprOpsAux.tagV, beq_self_eq_true, ↓reduceIte, StateT.run_bind]
      rw [show (viewBind h : AM σ (Option (Handle × Handle))).run s = .ok (some (ty, b), s) by
        show (viewBind h : AM σ (Option (Handle × Handle))) s = _
        rw [ExprOpsAux.viewBind_apply, hv]]
      rw [ok_bind]
      simp only [StateT.run_bind]
      rw [piBinders_runP hwf fuel b hb (fuel_lt hb3 hlt), ok_bind]
      rfl
    | bvar _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | fvar _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | sort _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | const _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | app _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | lam _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | letE _ _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | natLit _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | strLit _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl
    | proj _ _ _ => rw [piBindP_other hv (by intro _ _ h; cases h)]; rfl

/-- At the model's fuel: `e < 2^32`. -/
theorem piBinders_core {s : σ} (hwf : (IndCtx.store s).WF) {e : Nat}
    (hv : ((IndCtx.store s).viewE? e).isSome = true) (h32 : e < 2 ^ 32) :
    (piBinders (σ := σ) coreWalkFuel e) s = .ok (piBindP (IndCtx.store s) e, s) :=
  piBinders_runP hwf coreWalkFuel e hv (lt_fuel h32)

end ConLecheX86.Prove.F11.Blk.MC

/-! ### `findM?`, `blockCounts`, `blockMemberCounts` on pure readers -/

namespace ConLecheX86.Prove.F11.Blk.MC

variable {σ : Type} [IndCtx σ]

/-- `findM?` with a test that reads only: some answer, the state unchanged. -/
theorem findM_ok {α : Type} (p : α → AM σ Bool) (s : σ) :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, p a s = .ok (b, s)) → ∃ r, l.findM? p s = .ok (r, s)
  | [], _ => ⟨none, rfl⟩
  | a :: l, hl => by
    obtain ⟨b, hb⟩ := hl a (by simp)
    simp only [List.findM?]
    rw [am_bind_ok hb]
    cases b with
    | true => exact ⟨some a, rfl⟩
    | false => exact findM_ok p s l (fun a' ha' => hl a' (by simp [ha']))

/-- `findM?` with a test that reads only, false before `j` and true at `j`: the `j`-th element. -/
theorem findM_first {α : Type} (p : α → AM σ Bool) (s : σ) :
    ∀ (l : List α) (j : Nat) (hj : j < l.length), (∀ i (hi : i < j), p (l[i]'(by omega)) s = .ok (false, s)) →
      p l[j] s = .ok (true, s) → l.findM? p s = .ok (some l[j], s)
  | a :: l, 0, _, _, hp => by
    simp only [List.getElem_cons_zero] at hp ⊢
    simp only [List.findM?]
    rw [am_bind_ok hp]; rfl
  | a :: l, j + 1, hj, hpre, hp => by
    have h0 := hpre 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.getElem_cons_succ] at hp ⊢
    simp only [List.findM?]
    rw [am_bind_ok h0]
    exact findM_first p s l j (by simp at hj; omega) (fun i hi => by
      have := hpre (i + 1) (by omega); simpa only [List.getElem_cons_succ] using this) hp

theorem addWord_ok {a b : Nat} {s : σ} (h : a + b < 2 ^ 64) : (addWord a b : AM σ Nat) s = .ok (a + b, s) := by
  unfold addWord
  simp only [show ¬ 2 ^ 64 ≤ a + b by omega, ↓reduceIte]; rfl

theorem view_ok {s : σ} {h : Handle} {w : NodeE} (hv : (IndCtx.store s).viewE? h = some w) :
    (view (σ := σ) h) s = .ok (w, s) := by
  show (match (IndCtx.store s).viewE? h with
    | some v => pure v
    | none => fail (.internal "arena: dangling expression handle") : AM σ NodeE) s = _
  rw [hv]; rfl

/-- **`blockCounts` at a member whose telescope ends in a sort**. -/
theorem bc_sort {s : σ} (hwf : (IndCtx.store s).WF) {nPd k nC nR : Nat} {cvT : CValH}
    {r : Option (Nat × Nat)} (hv : ((IndCtx.store s).viewE? cvT.type).isSome) (h32 : cvT.type < 2 ^ 32)
    {u : Handle} (hres : (IndCtx.store s).viewE? (piBindP (IndCtx.store s) cvT.type).2 = some (.sort u))
    (hle : nPd ≤ (piBindP (IndCtx.store s) cvT.type).1.length) :
    blockCounts nPd k nC nR cvT r s =
      .ok (.ok (nPd, (piBindP (IndCtx.store s) cvT.type).1.length - nPd), s) := by
  unfold blockCounts
  rw [am_bind_ok (piBinders_core hwf hv h32)]
  generalize piBindP (IndCtx.store s) cvT.type = pr at hres hle ⊢
  rcases pr with ⟨bs, res⟩
  dsimp only at hres hle ⊢
  rw [am_bind_ok (view_ok hres)]
  simp only [hle, ↓reduceIte]
  rfl

/-- **`blockCounts` at a member whose telescope does not end in a sort**, with a recursor whose counts fit. -/
theorem bc_rec {s : σ} (hwf : (IndCtx.store s).WF) {nPd k nC nR : Nat} {cvT : CValH} {mI rP : Nat}
    (hv : ((IndCtx.store s).viewE? cvT.type).isSome) (h32 : cvT.type < 2 ^ 32) {w : NodeE}
    (hres : (IndCtx.store s).viewE? (piBindP (IndCtx.store s) cvT.type).2 = some w) (hns : ∀ u, w ≠ .sort u)
    (hck : nC + k < 2 ^ 64) (hs : nPd + nR + nC < 2 ^ 64) (h1 : nC + k ≤ rP) (h2 : rP ≤ mI)
    (h3 : rP - (nC + k) = nPd ∨ (k < nR ∧ nPd + nR + nC ≤ rP)) :
    blockCounts nPd k nC nR cvT (some (mI, rP)) s = .ok (.ok (nPd, mI - rP), s) := by
  unfold blockCounts
  rw [am_bind_ok (piBinders_core hwf hv h32)]
  generalize piBindP (IndCtx.store s) cvT.type = pr at hres ⊢
  rcases pr with ⟨bs, res⟩
  dsimp only at hres ⊢
  rw [am_bind_ok (view_ok hres)]
  cases w with
  | sort u => exact absurd rfl (hns u)
  | _ =>
    dsimp only
    rw [am_bind_ok (addWord_ok hck)]
    have hc1 : (decide (rP < nC + k) || decide (mI < rP)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases he : rP - (nC + k) = nPd
    · simp only [he, beq_self_eq_true, ↓reduceIte]; rfl
    · rcases h3 with h3 | ⟨hk, hle⟩
      · exact absurd h3 he
      · have hb : (rP - (nC + k) == nPd) = false := by simp [he]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hk]
        rw [am_bind_ok (addWord_ok (by omega))]
        rw [am_bind_ok (addWord_ok hs)]
        simp only [hle, ↓reduceIte]; rfl

/-- The recursor test of `blockMemberCounts`: a read, given the recursor's target. -/
theorem tgt_test {names : List Handle} {m : Nat} {q : CValH × Nat × Nat × Bool × List RecRuleH} {s : σ}
    {t : Nat} (h : recTargetOf names q.2.1 q.1.type s = .ok (t, s)) :
    (do pure ((← recTargetOf names q.2.1 q.1.type) == m) : AM σ Bool) s = .ok (t == m, s) := by
  rw [am_bind_ok h]; rfl

theorem bmc_cons {s : σ} {nPd k nC : Nat} {names : List Handle}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)} {m : Nat} {cvT : CValH} {ts : List CValH}
    {q : Option (CValH × Nat × Nat × Bool × List RecRuleH)} {c : Nat × Nat} {ns' : List Nat}
    (hq : rs.findM? (fun q => (do pure ((← recTargetOf names q.2.1 q.1.type) == m) : AM σ Bool)) s =
      .ok (q, s))
    (hbc : blockCounts nPd k nC rs.length cvT (q.map fun q => (q.2.1, q.2.2.1)) s = .ok (.ok c, s))
    (hrest : blockMemberCounts nPd k nC names rs (m + 1) ts s = .ok (.ok ns', s)) :
    blockMemberCounts nPd k nC names rs m (cvT :: ts) s = .ok (.ok (c.2 :: ns'), s) := by
  rw [blockMemberCounts.eq_2]
  rw [am_bind_ok hq]
  cases q with
  | none =>
    simp only [Option.map_none] at hbc
    dsimp only
    rw [am_bind_ok hbc]
    dsimp only
    rw [am_bind_ok hrest]; rfl
  | some q =>
    simp only [Option.map_some] at hbc
    dsimp only
    rw [am_bind_ok hbc]
    dsimp only
    rw [am_bind_ok hrest]; rfl

/-- The loop's model step: the invariant at member `m` with the values `ns` gives it at `m + 1` with `ns ++ [c]`. -/
theorem bmc_step {s : σ} {nPd k nC : Nat} {names : List Handle}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)} {cvTs : List CValH} {m : Nat} (hm : m < cvTs.length)
    {ns : List Nat} {q : Option (CValH × Nat × Nat × Bool × List RecRuleH)} {c : Nat × Nat}
    (hinv : ∀ ns', blockMemberCounts nPd k nC names rs m (cvTs.drop m) s = .ok (.ok ns', s) →
      blockMemberCounts nPd k nC names rs 0 cvTs s = .ok (.ok (ns ++ ns'), s))
    (hq : rs.findM? (fun q => (do pure ((← recTargetOf names q.2.1 q.1.type) == m) : AM σ Bool)) s =
      .ok (q, s))
    (hbc : blockCounts nPd k nC rs.length cvTs[m] (q.map fun q => (q.2.1, q.2.2.1)) s = .ok (.ok c, s)) :
    ∀ ns', blockMemberCounts nPd k nC names rs (m + 1) (cvTs.drop (m + 1)) s = .ok (.ok ns', s) →
      blockMemberCounts nPd k nC names rs 0 cvTs s = .ok (.ok ((ns ++ [c.2]) ++ ns'), s) := by
  intro ns' h
  rw [List.drop_eq_getElem_cons hm] at hinv
  have := hinv (c.2 :: ns') (bmc_cons hq hbc h)
  simpa using this

/-! ### The MS words -/

/-- The MS words after the members `< |ns|`: MS_NIDX[m] := ns[m] there, every other word as it was. -/
def msW (ms : List (BitVec 64)) (ns : List Nat) : List (BitVec 64) :=
  ms.mapIdx fun i w => if i % 5 = 1 ∧ i / 5 < ns.length then setHi32 w (ns.getD (i / 5) 0) else w

theorem msW_length (ms : List (BitVec 64)) (ns : List Nat) : (msW ms ns).length = ms.length := by
  simp [msW]

theorem msW_nil (ms : List (BitVec 64)) : msW ms [] = ms := by
  apply List.ext_getElem (by simp [msW_length])
  intro i h1 h2
  simp [msW]

theorem msW_full {ms : List (BitVec 64)} {ns : List Nat} (h : ms.length = 5 * ns.length) :
    msW ms ns = msSetNIdx ms ns := by
  unfold msW msSetNIdx
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  simp only [List.length_mapIdx] at h1
  by_cases hi : i % 5 = 1
  · have : i / 5 < ns.length := by omega
    simp [hi, this]
  · simp [hi]

theorem msW_getD_other {ms : List (BitVec 64)} {ns : List Nat} {i : Nat} (hi : i % 5 ≠ 1) :
    (msW ms ns).getD i 0#64 = ms.getD i 0#64 := by
  unfold msW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases ms[i]? <;> simp [hi]

theorem msW_getElem {ms : List (BitVec 64)} {ns : List Nat} {i : Nat} (hi : i < (msW ms ns).length) :
    (msW ms ns)[i] = if i % 5 = 1 ∧ i / 5 < ns.length then setHi32 (ms[i]'(by simpa [msW_length] using hi))
      (ns.getD (i / 5) 0) else ms[i]'(by simpa [msW_length] using hi) := by
  simp [msW]

theorem msW_snoc {ms : List (BitVec 64)} {ns : List Nat} (h : 5 * ns.length + 1 < ms.length) (n : Nat) :
    (msW ms ns).set (5 * ns.length + 1) (setHi32 ((msW ms ns).getD (5 * ns.length + 1) 0#64) n) =
      msW ms (ns ++ [n]) := by
  apply List.ext_getElem (by simp [msW_length])
  intro i h1 h2
  rw [List.getElem_set, msW_getElem h2]
  by_cases he : 5 * ns.length + 1 = i
  · subst he
    have h5 : (5 * ns.length + 1) / 5 = ns.length := by omega
    have hg : (msW ms ns).getD (5 * ns.length + 1) 0#64 = ms[5 * ns.length + 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [msW_length] using h),
        Option.getD_some, msW_getElem]
      simp [h5]
    rw [if_pos rfl, hg]
    simp [h5]
  · rw [if_neg he, msW_getElem]
    simp only [List.length_append, List.length_singleton]
    by_cases hc : i % 5 = 1 ∧ i / 5 < ns.length
    · have hc' : i % 5 = 1 ∧ i / 5 < ns.length + 1 := ⟨hc.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      congr 1
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hc.2]
    · have hc' : ¬ (i % 5 = 1 ∧ i / 5 < ns.length + 1) := by omega
      rw [if_neg hc, if_neg hc']

/-- The machine's 32-bit store at byte 4 of a word is `setHi32`. -/
theorem hi_store_eq (w r : BitVec 64) (n : Nat) (h : r.toNat % 2 ^ 32 = n % 2 ^ 32) :
    BitVec.setWidth 32 r ++ w.extractLsb' 0 32 = setHi32 w n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [setHi32, hm]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h32 : i < 32
  · simp [h32]; omega
  · simp [h32]
    have e1 : r.toNat.testBit (i - 32) = (r.toNat % 2 ^ 32).testBit (i - 32) := by
      rw [Nat.testBit_mod_two_pow]; simp; omega
    have e2 : n.testBit (i - 32) = (n % 2 ^ 32).testBit (i - 32) := by
      rw [Nat.testBit_mod_two_pow]; simp; omega
    have h1 : i - 32 < 32 := by omega
    have h2 : i < 64 := by omega
    have h3 : i - 32 < 64 := by omega
    simp only [h1, h2, h3, decide_true, Bool.true_and, BitVec.getLsbD, e1, e2, h]

/-- The rule library's narrow store at byte 4 (`putW`) is `setHi32`. -/
theorem putW_hi (w : BitVec 64) (v : BitVec 32) (n : Nat) (h : v.toNat = n % 2 ^ 32) :
    putW w 4 .W32 v = setHi32 w n := by
  rw [← hi_store_eq w (BitVec.ofNat 64 n) n (by simp only [BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW w 4 .W32 v (by decide)]
  have hw := w.isLt
  rw [BitVec.toNat_append_eq_mul_add]
  simp only [Width.bytes, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_zero, show 8 * 4 = 32 from rfl, show 8 * (4 + 4) = 64 from rfl]
  omega

end ConLecheX86.Prove.F11.Blk.MC

/-! ## The machine: the cut table -/

namespace ConLecheX86.Prove.F11.Blk.MC

open Kraken.X64.Parser X86WP.Loop
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)

variable {σ : Type} [IndCtx σ]

/-- A word list as its first `n` words and the rest, at `a` and `a + 8 n`. -/
theorem words_join (a : BitVec 64) (L : List (BitVec 64)) (n : Nat) (h : n ≤ L.length) :
    ((a ↦₆₄* L.take n) ∗ ((a + BitVec.ofNat 64 (8 * n)) ↦₆₄* L.drop n)) = (a ↦₆₄* L) := by
  conv => rhs; rw [← List.take_append_drop n L]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left h]

/-- The member counts' phase width: every inner measure is below it. -/
abbrev T : Nat := 2 ^ 34

/-- The type handle of member `m` (`MS_TYPE`, the high half of word `5 m`). -/
abbrev hT (x : MCArgs σ) (m : Nat) : Nat := (hi32 x.ms (5 * m)).toNat

/-- The model's invariant at member `m` with the values `ns` of the members before it. -/
def InvM (x : MCArgs σ) (m : Nat) (ns : List Nat) : Prop :=
  ∀ ns', blockMemberCounts x.nPd x.k x.nC x.names x.rsM m (x.cvTs.drop m) x.s = .ok (.ok ns', x.s) →
    blockMemberCounts x.nPd x.k x.nC x.names x.rsM 0 x.cvTs x.s = .ok (.ok (ns ++ ns'), x.s)

variable [XHost]

inductive Cut | entry | loop (m : Nat) (ns : List Nat) | pis (m : Nat) (ns : List Nat) (cur n : Nat)
  | find (m : Nat) (ns : List Nat) (j : Nat)

omit [XHost] in
/-- Moving the MS split one entry on, after the store into word 1 of entry `i`. -/
theorem ms_step (a : BitVec 64) (L : List (BitVec 64)) (i : Nat) (h : 5 * i + 5 ≤ L.length) (v : BitVec 64) :
    ((a ↦₆₄* L.take (5 * i)) ∗ ((a + BitVec.ofNat 64 (40 * i)) ↦₆₄* (L.drop (5 * i)).set 1 v)) =
      ((a ↦₆₄* (L.set (5 * i + 1) v).take (5 * (i + 1))) ∗
        ((a + BitVec.ofNat 64 (40 * i) + 40#64) ↦₆₄* (L.set (5 * i + 1) v).drop (5 * (i + 1)))) := by
  rw [List.set_drop, ← List.take_set_of_le (show 5 * i ≤ 5 * i + 1 by omega) (a := v),
    show 40 * i = 8 * (5 * i) by omega, words_join _ _ _ (by simp; omega)]
  have e : a + BitVec.ofNat 64 (8 * (5 * i)) + 40#64 = a + BitVec.ofNat 64 (8 * (5 * (i + 1))) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e, words_join _ _ _ (by simp; omega)]

omit [XHost] in
/-- The RS split: the entries before `j` and from `j` on. -/
theorem rs_join' (b : BitVec 64) (rs : List (BitVec 64)) (j : Nat) (h : 6 * j ≤ rs.length) :
    ((b ↦₆₄* rs.take (6 * j)) ∗ ((b + BitVec.ofNat 64 (48 * j)) ↦₆₄* rs.drop (6 * j))) = (b ↦₆₄* rs) := by
  rw [show 48 * j = 8 * (6 * j) by omega, words_join _ _ _ h]

omit [XHost] in
/-- One RS entry moves from the rest to the done part. -/
theorem rs_step' (b : BitVec 64) (rs : List (BitVec 64)) (j : Nat) (h : 6 * j + 6 ≤ rs.length) :
    ((b ↦₆₄* rs.take (6 * j)) ∗ ((b + BitVec.ofNat 64 (48 * j)) ↦₆₄* rs.drop (6 * j))) =
      ((b ↦₆₄* rs.take (6 * (j + 1))) ∗ ((b + BitVec.ofNat 64 (48 * j) + 48#64) ↦₆₄* rs.drop (6 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (48 * j) + 48#64 = b + BitVec.ofNat 64 (48 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e, rs_join' b rs j (by omega), rs_join' b rs (j + 1) (by omega)]

omit [XHost] in
theorem tag_pi_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 7 ↔ ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
theorem tag_sort_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 3 ↔ ∃ u, v = .sort u := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

theorem giveup_out {x : MCArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (memberCountsC σ).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem any_frame {A R : SepProp} {m : DataMem} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact any_frame hm

/-- A give-up's memory: every part but the frame `R` dropped into `anyHeap` (PvCtors' `xanyR`). -/
macro "xanyR" h:ident : tactic =>
  `(tactic| (have h1 := any_frame $h; (repeat (replace h1 := any_absorb h1)); exact h1))

set_option hygiene false in
/-- A reject exit (`cl_reject`): a give-up, with the call's `hsaved`, `hdf`, `hkept` and the memory `hm`. -/
macro "xrej" : tactic =>
  `(tactic| (xend; exact giveup_out ConLecheX86.Prove.Exit.GiveUp.reject hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)))

omit [XHost] in
/-- **The recursor arm of the model at member `m`**: the search finds recursor `j` (the first whose target is `m`),
`blockCounts` takes its counts, so the invariant moves on with the value `mI - rP`. -/
theorem find_model {x : MCArgs σ} (hok : MCOK x) {mi j : Nat} {ns : List Nat} (hmlt : mi < x.k)
    (hinv : InvM x mi ns) {w : NodeE}
    (hw : (IndCtx.store x.s).viewE? (piBindP (IndCtx.store x.s) (hT x mi)).snd = some w)
    (hws : ∀ u, w ≠ .sort u) (hjR : j < x.rsM.length)
    (hnot : ∀ i, i < j → (lo32 x.rs (6 * i + 2)).toNat ≠ mi) (htg : (lo32 x.rs (6 * j + 2)).toNat = mi)
    (h1 : x.nC + x.k ≤ x.rsM[j].2.2.1) (h2 : x.rsM[j].2.2.1 ≤ x.rsM[j].2.1)
    (h3 : x.rsM[j].2.2.1 - (x.nC + x.k) = x.nPd ∨ (x.k < x.nR ∧ x.nPd + x.nR + x.nC ≤ x.rsM[j].2.2.1)) :
    InvM x (mi + 1) (ns ++ [x.rsM[j].2.1 - x.rsM[j].2.2.1]) := by
  have hmi : mi < x.cvTs.length := by rw [hok.cvTs_len]; exact hmlt
  obtain ⟨hty, hview⟩ := hok.types mi hmi
  have hT32 : hT x mi < 2 ^ 32 := (hi32 x.ms (5 * mi)).isLt
  have hcvt32 : x.cvTs[mi].type < 2 ^ 32 := by rw [← hty]; exact hT32
  have hres' : (IndCtx.store x.s).viewE? (piBindP (IndCtx.store x.s) x.cvTs[mi].type).2 = some w := by
    rw [← hty]; exact hw
  have hk16 := hok.k_lt
  have hnR16 := hok.nR_lt
  have hnpdlt : x.nPd < 2 ^ 32 := (hi32 x.hdr 1).isLt
  have hnC : x.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hq := findM_first (fun q => (do pure ((← recTargetOf x.names q.2.1 q.1.type) == mi) : AM σ Bool))
    x.s x.rsM j hjR (fun i hi => (tgt_test (hok.recs i (by omega)).2.2).trans
      (by rw [show ((lo32 x.rs (6 * i + 2)).toNat == mi) = false by simpa using hnot i hi]))
    ((tgt_test (hok.recs j hjR).2.2).trans
      (by rw [show ((lo32 x.rs (6 * j + 2)).toNat == mi) = true by simpa using htg]))
  have hbc := bc_rec (k := x.k) (nC := x.nC) (nPd := x.nPd) (nR := x.rsM.length) hok.wf hview hcvt32 hres' hws
    (by omega) (by rw [hok.rsM_len]; omega) h1 h2 (by rw [hok.rsM_len]; exact h3)
  exact bmc_step hmi hinv hq hbc

set_option hygiene false in
macro "xfound" : tactic =>
  `(tactic| (
    have hb : BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 2 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    have hc2 : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64))).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32))) = false := by
      assumption
    have h2 : x.rsM[j].2.2.1 ≤ x.rsM[j].2.1 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hmI, hrP] at hc2; omega
    have htg : (lo32 x.rs (6 * j + 2)).toNat = mi := by
      have := congrArg BitVec.toNat hb
      rw [getD_drop'] at this
      simp only [BitVec.toNat_setWidth, hr10] at this
      simp only [lo32, BitVec.toNat_setWidth]; omega
    have hinv' := find_model hok hmlt hinv hw hws hjR hnot htg h1 h2 h3
    have hsub : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64)) -
        BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32))).toNat =
        x.rsM[j].2.1 - x.rsM[j].2.2.1 := by
      rw [BitVec.toNat_sub, hmI, hrP]; omega
    have hW := putW_hi ((List.drop (5 * mi) (msW x.ms ns)).getD 1 0#64)
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64)) -
        BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32))))
      (x.rsM[j].2.1 - x.rsM[j].2.2.1) (by rw [BitVec.toNat_setWidth, hsub])
    xcut (.loop (mi + 1) (ns ++ [x.rsM[j].2.1 - x.rsM[j].2.2.1]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, ?_, by omega,
        by simp [hnsl], ?_, ?_, ?_, hinv'⟩
      · show (s.regs.r10.toBitVec + 1#64).toNat = mi + 1
        rw [BitVec.toNat_add, hr10]; simp only [BitVec.toNat_ofNat]; omega
      · show s.regs.r8.toBitVec + 40#64 = x.msA + BitVec.ofNat 64 (40 * (mi + 1))
        rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show RdOK (s.regs.r8.toBitVec + BitVec.ofNat 64 40) (8 * (x.ms.length - 5 * (mi + 1)))
        exact hr8r.sub 40 _ (by omega)
      · show WrOK (s.regs.r8.toBitVec + BitVec.ofNat 64 40) (8 * (x.ms.length - 5 * (mi + 1)))
        exact hr8w.sub 40 _ (by omega)
    · rw [hW, getD_drop'] at hm
      have e := ms_step x.msA (msW x.ms ns) mi (by rw [msW_length]; omega)
        (setHi32 ((msW x.ms ns).getD (5 * mi + 1) 0#64) (x.rsM[j].2.1 - x.rsM[j].2.2.1))
      have hs := msW_snoc (ms := x.ms) (ns := ns) (by omega) (x.rsM[j].2.1 - x.rsM[j].2.2.1)
      rw [hnsl] at hs
      rw [hs, ← hr8] at e
      have er := rs_join' x.rsA x.rs j (by omega)
      rw [← hrsi] at er
      rw [er] at hm
      rw [← e]
      xsep hm
    · show (x.k - (mi + 1)) * (4 * T) < (x.k - mi - 1) * (4 * T) + 1 + (x.nR - j)
      rw [show x.k - (mi + 1) = x.k - mi - 1 by omega]; omega))

end ConLecheX86.Prove.F11.Blk.MC

namespace ConLecheX86.Prove.F11.Blk.MC

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

variable {σ : Type} [IndCtx σ] [XHost]

end ConLecheX86.Prove.F11.Blk.MC

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ] [X86WP.XHost]

end ConLecheX86.Prove.F11.Blk
