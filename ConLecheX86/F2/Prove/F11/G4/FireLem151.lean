-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.M4b.RecCheck
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.M4b.Proof.Frame
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env.Halves (halves join32 halves_join length_join32 u32At_join32 words_halves
  extract_lo extract_hi)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.G4.FireLem151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

theorem setWidth32_eq_extract (w : BitVec 64) : BitVec.setWidth 32 w = w.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem setWidth32_shr_eq_extract (w : BitVec 64) :
    BitVec.setWidth 32 (w >>> 32) = w.extractLsb' 32 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

/-- **A 64-bit read-only cell is its two 32-bit halves** — the read-only twin of the rule library's
`X86WP.Heap.pointsTo64_halves`; the same proof, with
`pointsTo32RO_eq` / `pointsToBytesRO_append` in place of the writable ones. -/
theorem pointsTo64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (X86WP.Heap.pointsToWords64RO a ws) =
      ((X86WP.Heap.pointsToWords64RO a (ws.take j)) ∗
        ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ (ws.getD j 0#64)) ∗
        (X86WP.Heap.pointsToWords64RO (a + BitVec.ofNat 64 (8 * (j + 1))) (ws.drop (j + 1)))) := by
  have e8 : 8 * j + 8 = 8 * (j + 1) := by omega
  have e : a + BitVec.ofNat 64 (8 * j) + 8#64 = a + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, AuxFire151.addr_norm, e8]
  rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, e]

/-- Four parts, the second brought to the front. -/
private theorem perm4_lo (A B C D : SepProp) : (A ∗ ((B ∗ C) ∗ D)) = (B ∗ (A ∗ (C ∗ D))) := by
  rw [sepConj_assoc, sepConj_left_comm A B (C ∗ D)]

/-- Four parts, the third brought to the front. -/
private theorem perm4_hi (A B C D : SepProp) : (A ∗ ((B ∗ C) ∗ D)) = (C ∗ (A ∗ (B ∗ D))) := by
  rw [sepConj_assoc, sepConj_left_comm B C D, sepConj_left_comm A C (B ∗ D)]

/-- **One u32 of a read-only word list, as an equation**: the 32-bit cell at `a + 4 i`, whose value is the
list's `u32At ws i`, beside a remainder. The remainder is existential: both users of this lemma
(`ro_u32_take`, `ro_u32_give`) only need that one exists. -/
theorem wordsRO_u32_split (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i / 2 < ws.length) :
    ∃ Rest : SepProp, (X86WP.Heap.pointsToWords64RO a ws) =
      ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ u32At ws i) ∗ Rest := by
  have hw := wordsRO_cell a ws (i / 2) hi
  rw [pointsTo64RO_halves] at hw
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  ·
    have en : 8 * (i / 2) = 4 * i := by omega
    have ev : (ws.getD (i / 2) 0#64).extractLsb' 0 32 = u32At ws i := by
      rw [← setWidth32_eq_extract]; simp only [u32At, h2, ↓reduceIte]
    rw [perm4_lo, en, ev] at hw
    exact ⟨_, hw⟩
  ·
    have en : 8 * (i / 2) + 4 = 4 * i := by omega
    have ea : a + BitVec.ofNat 64 (8 * (i / 2)) + 4#64 = a + BitVec.ofNat 64 (4 * i) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, AuxFire151.addr_norm, en]
    have ev : (ws.getD (i / 2) 0#64).extractLsb' 32 32 = u32At ws i := by
      rw [← setWidth32_shr_eq_extract]; simp only [u32At, h2, Nat.one_ne_zero, ↓reduceIte]
    rw [perm4_hi, ea, ev] at hw
    exact ⟨_, hw⟩

section Monad

variable {σ : Type}

/-- **A local copy** of `ConLecheX86.Link.Ind.AM.bind_apply`.
The original sits in a section that also assumes `[IndLaw σ]` — the law of the inductive tier — which these
pure lemmas neither have nor need; hence the copy rather than an import. -/
theorem am_bind_apply {α β : Type} (x : AM σ α) (f : α → AM σ β) (s : σ) :
    (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl

theorem am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  rw [am_bind_apply] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem am_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  have he : ((a, s) : α × σ) = (b, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- A do-block's first step, forwards (the converse of `am_bind_ok`). -/
theorem bind_step {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α}
    (h : x s = .ok (a, s₁)) : (x >>= f) s = f a s₁ := by
  rw [am_bind_apply, h]; rfl

end Monad

section Model

variable {σ : Type} [IndCtx σ]

/-- `viewLs` is a pure read: it answers the store's level list and moves nothing. -/
theorem viewLs_ok {l : Handle} {us : List Handle} {s : σ}
    (h : (IndCtx.store s).viewLs? l = some us) :
    (viewLs l : AM σ (List Handle)) s = .ok (us, s) := by
  show (getStore >>= fun st => match st.viewLs? l with
    | some v => pure v | none => failDanglingLs) s = _
  rw [bind_step (show (getStore : AM σ Store) s = .ok (IndCtx.store s, s) from rfl), h]
  rfl

theorem viewLs_ok_tier (T : TierI) {l : Handle} {us : List Handle} {s : RState}
    (h : s.store.viewLs? l = some us) : @viewLs RState T.I l s = .ok (us, s) :=
  @viewLs_ok RState T.I l us s (by rw [T.store_eq]; exact h)

/-- No pin: nothing is made and nothing moves. -/
theorem apl_nil (rP : Nat) (s : σ) :
    (abstractPrefixListF2 rP [] : AM σ (List Handle)) s = .ok ([], s) := rfl

/-- One step of the model's own recursion, as an equation. -/
theorem apl_cons (rP : Nat) (d : Handle) (ds : List Handle) :
    (abstractPrefixListF2 rP (d :: ds) : AM σ (List Handle)) =
      (do let x ← abstractPrefixF2 rP 0 d; let xs ← abstractPrefixListF2 rP ds; pure (x :: xs)) := rfl

/-- **The pin list grown at the BACK.** The model's recursion runs front to back, the text's loop makes one
pin per turn: this is the step the loop's cut needs, `as` pins made and `d` the next domain. -/
theorem apl_snoc (rP : Nat) (as : List Handle) (d : Handle) (σ0 σ1 σ2 : σ) (xs : List Handle) (x : Handle)
    (h1 : (abstractPrefixListF2 rP as : AM σ (List Handle)) σ0 = .ok (xs, σ1))
    (h2 : (abstractPrefixF2 rP 0 d : AM σ Handle) σ1 = .ok (x, σ2)) :
    (abstractPrefixListF2 rP (as ++ [d]) : AM σ (List Handle)) σ0 = .ok (xs ++ [x], σ2) := by
  induction as generalizing σ0 xs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := am_pure_ok h1
    rw [List.nil_append, List.nil_append, apl_cons, bind_step h2, bind_step (apl_nil rP σ2)]
    rfl
  | cons a as ih =>
    rw [apl_cons] at h1
    obtain ⟨a', s0, ha, hrest⟩ := am_bind_ok h1
    obtain ⟨xs0, s1, hxs, hpure⟩ := am_bind_ok hrest
    obtain ⟨rfl, rfl⟩ := am_pure_ok hpure
    rw [List.cons_append, apl_cons, bind_step ha, bind_step (ih s0 xs0 hxs)]
    rfl

/-- **The model's whole run of `ib_aux_rule_fire`**: the
level list read, then the pins, then the `.nested` record. -/
theorem auxRuleFire_ok (M : TargetMajor) (rP : Nat) (σ0 σ1 : σ) (us xs : List Handle)
    (hv : (viewLs M.lvls : AM σ (List Handle)) σ0 = .ok (us, σ0))
    (hp : (abstractPrefixListF2 rP M.ds : AM σ (List Handle)) σ0 = .ok (xs, σ1)) :
    (auxRuleFireF2 M rP : AM σ RecRuleFireH) σ0 = .ok (RecRuleFireH.nested us xs, σ1) := by
  show ((viewLs M.lvls) >>= fun lvls => (abstractPrefixListF2 rP M.ds) >>= fun pins =>
    pure (RecRuleFireH.nested lvls pins)) σ0 = _
  rw [bind_step hv, bind_step hp]
  rfl

end Model

section Record

open ConLecheX86.F2.Prove.F11.G4.AuxFire151

/-! ### Two list helpers -/

/-- An index inside the left part of an append. -/
theorem getD_app_l {α : Type} (l r : List α) (d : α) (i : Nat) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- An index at or past the left part of an append. -/
theorem getD_app_r {α : Type} (l r : List α) (d : α) (i : Nat) (h : l.length ≤ i) :
    (l ++ r).getD i d = r.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- An index inside a mapped list. -/
theorem getD_map {α β : Type} (f : α → β) (l : List α) (d : β) (j : Nat) (hj : j < l.length) :
    (l.map f).getD j d = f l[j] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some]

variable (T : TierI)

/-- The pin part starts at an even cell. -/
theorem qOf_even (y : IArgs T FireArgs) : qOf T y % 2 = 0 := by
  show (2 + 2 * ((nL T y + 1) / 2)) % 2 = 0
  omega

/-- The record holds at least the two header cells. -/
theorem qOf_ge2 (y : IArgs T FireArgs) : 2 ≤ qOf T y := by
  show 2 ≤ 2 + 2 * ((nL T y + 1) / 2)
  omega

/-- A level's cell lies before the pin part (the pad cell, when there is one, is the last of the level part). -/
theorem lev_lt_qOf (y : IArgs T FireArgs) (j : Nat) (hj : j < nL T y) : 2 + j < qOf T y := by
  show 2 + j < 2 + 2 * ((nL T y + 1) / 2)
  omega

theorem hd2_length (y : IArgs T FireArgs) : (hd2 T y).length = 2 := rfl

theorem csEnd_length (y : IArgs T FireArgs) (xs : List Handle) :
    (csEnd T y xs).length = qOf T y + 1 + xs.length + (if xs.length % 2 = 0 then 1 else 0) := by
  simp only [csEnd, List.length_append, csPin_length]
  split <;> simp

/-- **The record is an even number of u32 cells**, so `join32` pairs them all: `csEnd` appends the final
`0#32` exactly when the number of pins is even, and `qOf T y` is even. -/
theorem csEnd_length_even (y : IArgs T FireArgs) (xs : List Handle) :
    (csEnd T y xs).length % 2 = 0 := by
  have hq := qOf_even T y
  rw [csEnd_length]
  split <;> omega

/-- Cell 0: `CREC_FIRE_NESTED`. -/
theorem csEnd_getD_0 (y : IArgs T FireArgs) (xs : List Handle) :
    (csEnd T y xs).getD 0 0#32 = 1#32 := by
  have hq := qOf_ge2 T y
  rw [csEnd, getD_app_l _ _ _ 0 (by rw [csPin_length]; omega), csPin,
    getD_app_l _ _ _ 0 (by rw [csPad_length]; omega), csPad,
    getD_app_l _ _ _ 0 (by rw [hd2_length]; omega)]
  rfl

/-- Cell 1: the number of levels. -/
theorem csEnd_getD_1 (y : IArgs T FireArgs) (xs : List Handle) :
    (csEnd T y xs).getD 1 0#32 = BitVec.ofNat 32 (nL T y) := by
  have hq := qOf_ge2 T y
  rw [csEnd, getD_app_l _ _ _ 1 (by rw [csPin_length]; omega), csPin,
    getD_app_l _ _ _ 1 (by rw [csPad_length]; omega), csPad,
    getD_app_l _ _ _ 1 (by rw [hd2_length]; omega)]
  rfl

/-- Cell `2 + j`: the `j`-th level handle. -/
theorem csEnd_getD_lev (y : IArgs T FireArgs) (xs : List Handle) (j : Nat) (hj : j < nL T y) :
    (csEnd T y xs).getD (2 + j) 0#32 = BitVec.ofNat 32 ((lvs T y)[j]'hj) := by
  have hq := lev_lt_qOf T y j hj
  have hm : ((lvs T y).map (BitVec.ofNat 32)).length = nL T y := by rw [List.length_map]
  rw [csEnd, getD_app_l _ _ _ (2 + j) (by rw [csPin_length]; omega), csPin,
    getD_app_l _ _ _ (2 + j) (by rw [csPad_length]; omega), csPad,
    getD_app_r _ _ _ (2 + j) (by rw [hd2_length]; omega), hd2_length,
    show 2 + j - 2 = j from by omega, levCells,
    getD_app_l _ _ _ j (by rw [hm]; exact hj), getD_map _ _ _ j hj]

/-- Cell `qOf T y`: the number of pins. -/
theorem csEnd_getD_cnt (y : IArgs T FireArgs) (xs : List Handle) :
    (csEnd T y xs).getD (qOf T y) 0#32 = BitVec.ofNat 32 (nP T y) := by
  rw [csEnd, getD_app_l _ _ _ (qOf T y) (by rw [csPin_length]; omega), csPin,
    getD_app_r _ _ _ (qOf T y) (by rw [csPad_length]; omega), csPad_length, Nat.sub_self]
  rfl

/-- Cell `qOf T y + 1 + j`: the `j`-th pin. -/
theorem csEnd_getD_pin (y : IArgs T FireArgs) (xs : List Handle) (j : Nat) (hj : j < xs.length) :
    (csEnd T y xs).getD (qOf T y + 1 + j) 0#32 = BitVec.ofNat 32 (xs[j]'hj) := by
  rw [csEnd, getD_app_l _ _ _ (qOf T y + 1 + j) (by rw [csPin_length]; omega), csPin,
    getD_app_r _ _ _ (qOf T y + 1 + j) (by rw [csPad_length]; omega), csPad_length,
    show qOf T y + 1 + j - qOf T y = j + 1 from by omega, List.getD_cons_succ,
    getD_map _ _ _ j hj]

/-! ### The cells as the contract's words -/

theorem rec_words (y : IArgs T FireArgs) (xs : List Handle) (a : BitVec 64) :
    X86WP.Heap.pointsToWords32 a (csEnd T y xs) =
      X86WP.Heap.pointsToWords64 a (join32 (csEnd T y xs)) := by
  rw [words_halves, halves_join _ (csEnd_length_even T y xs)]

theorem u32At_csEnd (y : IArgs T FireArgs) (xs : List Handle) (i : Nat)
    (hi : i < (csEnd T y xs).length) :
    u32At (join32 (csEnd T y xs)) i = (csEnd T y xs).getD i 0#32 := by
  have hj := u32At_join32 (csEnd T y xs) (csEnd_length_even T y xs) i hi
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · simp only [u32At, h2, ↓reduceIte]
    show BitVec.setWidth 32 ((join32 (csEnd T y xs)).getD (i / 2) 0#64) = (csEnd T y xs).getD i 0#32
    rw [setWidth32_eq_extract]
    simpa only [h2, Nat.mul_zero, BitVec.ofNat_eq_ofNat] using hj
  · simp only [u32At, h2, Nat.one_ne_zero, ↓reduceIte]
    show BitVec.setWidth 32 ((join32 (csEnd T y xs)).getD (i / 2) 0#64 >>> 32)
      = (csEnd T y xs).getD i 0#32
    rw [setWidth32_shr_eq_extract]
    simpa only [h2, Nat.mul_one, BitVec.ofNat_eq_ofNat] using hj

theorem join32_csEnd_length (y : IArgs T FireArgs) (xs : List Handle) :
    (join32 (csEnd T y xs)).length = (qOf T y + 1 + xs.length + 1) / 2 := by
  have hq := qOf_even T y
  rw [length_join32 _ (csEnd_length_even T y xs), csEnd_length]
  split <;> omega

theorem fire_at (y : IArgs T FireArgs) (xs : List Handle)
    (hxs : xs.length = nP T y) (hL : nL T y < 2 ^ 32)
    (hlv : ∀ j (hj : j < nL T y), (lvs T y)[j]'hj < 2 ^ 32)
    (hps : ∀ j (hj : j < xs.length), xs[j]'hj < 2 ^ 32)
    (hP : nP T y < 2 ^ 32) :
    FireAt (.nested (lvs T y) xs) (join32 (csEnd T y xs)) := by
  have hq2 := qOf_ge2 T y
  have hlen := csEnd_length T y xs
  have hb : ∀ i : Nat, i < qOf T y + 1 + xs.length → i < (csEnd T y xs).length := by
    intro i hi; rw [hlen]; split <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show lo32 (join32 (csEnd T y xs)) 0 = 1#32
    rw [show lo32 (join32 (csEnd T y xs)) 0 = u32At (join32 (csEnd T y xs)) 0 from rfl,
      u32At_csEnd T y xs 0 (hb 0 (by omega)), csEnd_getD_0]
  · show (hi32 (join32 (csEnd T y xs)) 0).toNat = (lvs T y).length
    rw [show hi32 (join32 (csEnd T y xs)) 0 = u32At (join32 (csEnd T y xs)) 1 from rfl,
      u32At_csEnd T y xs 1 (hb 1 (by omega)), csEnd_getD_1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hL]
  · intro j hj
    rw [u32At_csEnd T y xs (2 + j) (hb _ (by have := lev_lt_qOf T y j hj; omega)),
      csEnd_getD_lev T y xs j hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlv j hj)]
  · rw [u32At_csEnd T y xs (qOf T y) (hb _ (by omega)), csEnd_getD_cnt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hP, hxs]
  · intro j hj
    rw [u32At_csEnd T y xs (qOf T y + 1 + j) (hb _ (by omega)), csEnd_getD_pin T y xs j hj,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hps j hj)]
  · exact join32_csEnd_length T y xs

theorem fire_bytes_nat (L P : Nat) :
    8 * ((2 + 2 * ((L + 1) / 2) + 1 + P + 1) / 2) =
      8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) := by
  omega

/-- **The contract's record size is the number of bytes the text allocates**. -/
theorem fire_bytes_eq (y : IArgs T FireArgs) (xs : List Handle) (h : xs.length = nP T y) :
    fireBytes (.nested (lvs T y) xs) = nbOf T y := by
  show 8 * ((2 + 2 * (((lvs T y).length + 1) / 2) + 1 + xs.length + 1) / 2) = _
  rw [h]
  exact fire_bytes_nat _ _

end Record

end ConLecheX86.F2.Prove.F11.G4.FireLem151
