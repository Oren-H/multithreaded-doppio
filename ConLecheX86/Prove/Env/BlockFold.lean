import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.Env.LitRes
import ConLecheX86.M4a.Arms

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env.LitRes (litWord)

namespace ConLecheX86.Prove.Env.Block

/-! ## The machine fold -/

/-- The name of the CREC at word `o` of ENV: c1's low half. -/
def nameAt (ews : List (BitVec 64)) (o : Nat) : Nat := fld (ews.getD (o + 1) 0) 0 32

/-- The word offsets of `n` CRECs from word `o`: each the previous one plus its size word. -/
def chainOffs (ews : List (BitVec 64)) : Nat → Nat → List Nat
  | _, 0 => []
  | o, n + 1 => o :: chainOffs ews (o + crecSize ews o) n

/-- The arena words with the name word of `h` (the low half of word `h + 2`) set to `v`. -/
def setNW (ws : List (BitVec 64)) (h v : Nat) : List (BitVec 64) :=
  ws.set (h + 2) (putW (ws.getD (h + 2) 0#64) 0 .W32 (BitVec.ofNat 32 v))

theorem nameAt_def (ews : List (BitVec 64)) (o : Nat) : nameAt ews o = fld (ews.getD (o + 1) 0) 0 32 := rfl

/-- The unfolding of `setNW` (for users in other modules). -/
theorem setNW_def (ws : List (BitVec 64)) (h v : Nat) :
    setNW ws h v = ws.set (h + 2) (putW (ws.getD (h + 2) 0#64) 0 .W32 (BitVec.ofNat 32 v)) := rfl

/-- One CREC on the machine: its name word := its word offset, then `env_lit_res`'s word at `S + 704`. -/
def stepM (ews : List (BitVec 64)) (hs : List (BitVec 32)) (p : List (BitVec 64) × BitVec 64) (o : Nat) :
    List (BitVec 64) × BitVec 64 :=
  (setNW p.1 (nameAt ews o) o, litWord p.2 (setNW p.1 (nameAt ews o) o) hs (nameAt ews o))

/-- The arena words and the word at `S + 704` after the CRECs at `offs`, in order. -/
def foldM (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 64)) (lr : BitVec 64)
    (offs : List Nat) : List (BitVec 64) × BitVec 64 :=
  offs.foldl (stepM ews hs) (ws, lr)

theorem chainOffs_length (ews : List (BitVec 64)) (o n : Nat) : (chainOffs ews o n).length = n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [chainOffs, ih]

theorem chainOffs_succ (ews : List (BitVec 64)) (o n : Nat) :
    chainOffs ews o (n + 1) = o :: chainOffs ews (o + crecSize ews o) n := rfl

/-- The chain's element `i + 1` is element `i` plus its size word. -/
theorem chainOffs_get_succ (ews : List (BitVec 64)) (o n i : Nat) (hi : i + 1 < n) :
    (chainOffs ews o n)[i + 1]? =
      ((chainOffs ews o n)[i]?).map (fun p => p + crecSize ews p) := by
  induction n generalizing o i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n => simp [chainOffs]
    | succ i =>
      rw [chainOffs_succ, List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih _ _ (by omega)

theorem chainOffs_get_zero (ews : List (BitVec 64)) (o n : Nat) (hn : 0 < n) :
    (chainOffs ews o n)[0]? = some o := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- The tail of the chain after `i` steps is the chain from element `i`. -/
theorem chainOffs_drop (ews : List (BitVec 64)) (o n i : Nat) (hi : i < n) :
    ∃ p, (chainOffs ews o n)[i]? = some p ∧ (chainOffs ews o n).drop i = chainOffs ews p (n - i) := by
  induction i generalizing o n with
  | zero => exact ⟨o, chainOffs_get_zero ews o n hi, by simp⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨p, hp, hd⟩ := ih (o + crecSize ews o) n (by omega)
      refine ⟨p, ?_, ?_⟩
      · rw [chainOffs_succ, List.getElem?_cons_succ]; exact hp
      · rw [chainOffs_succ, List.drop_succ_cons, hd, show n + 1 - (i + 1) = n - i by omega]

theorem getD_eq' {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] :=
  (List.getElem_eq_getD 0).symm

/-- The machine's 32-bit load of a word's low half, as a number. -/
theorem lo32_toNat (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = fld w 0 32 := by
  unfold ConLecheX86.Prove.Store.fld
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt w.toNat (show 0 < 2 ^ 32 by decide); omega)

/-- The machine's 32-bit load of a word's high half, as a number. -/
theorem hi32_toNat (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = fld w 32 32 := by
  unfold ConLecheX86.Prove.Store.fld
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (w.toNat / 2 ^ 32) (show 0 < 2 ^ 32 by decide); omega)

theorem setNW_length (ws : List (BitVec 64)) (h v : Nat) : (setNW ws h v).length = ws.length := by
  simp [setNW]

theorem foldM_length (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 64)) (lr : BitVec 64)
    (offs : List Nat) : (foldM ews hs ws lr offs).1.length = ws.length := by
  induction offs generalizing ws lr with
  | nil => rfl
  | cons o offs ih =>
    simp only [foldM, List.foldl_cons] at ih ⊢
    rw [ih]; simp [stepM, setNW_length]

theorem foldM_append (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 64)) (lr : BitVec 64)
    (offs : List Nat) (o : Nat) :
    foldM ews hs ws lr (offs ++ [o]) = stepM ews hs (foldM ews hs ws lr offs) o := by
  simp [foldM, List.foldl_append]

theorem chainOffs_zero (ews : List (BitVec 64)) (o : Nat) : chainOffs ews o 0 = [] := rfl

theorem chainOffs_getD_zero (ews : List (BitVec 64)) (o n : Nat) (hn : 0 < n) :
    (chainOffs ews o n).getD 0 0 = o := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- The step of the walk: element `i + 1` of the chain is element `i` plus its size word. -/
theorem chainOffs_getD_succ (ews : List (BitVec 64)) (o n i : Nat) (hi : i + 1 < n) :
    (chainOffs ews o n).getD (i + 1) 0 =
      (chainOffs ews o n).getD i 0 + crecSize ews ((chainOffs ews o n).getD i 0) := by
  have h := chainOffs_get_succ ews o n i hi
  have hl : i < (chainOffs ews o n).length := by rw [chainOffs_length]; omega
  have hl' : i + 1 < (chainOffs ews o n).length := by rw [chainOffs_length]; omega
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl'] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [getD_eq' hl, getD_eq' hl', h]

/-- The CRECs done after one more step: the next element appended. -/
theorem take_succ_getD (l : List Nat) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi, getD_eq' hi]; rfl

/-! ## The model fold -/

/-- **M4a's `installH` on the store and the table**: the push, then the two literal bits when the name is one
of the ten literal names (at the view after the push). -/
def instStep (wk : Wk) (p : Store × EnvT) (c : CInfoH) : Store × EnvT :=
  ((if litNameH wk c.cv.name then
      (p.2.pushConst p.1 c).1.setLitRes (natLitH (p.2.pushConst p.1 c).1 (EnvV.ofT (p.2.pushConst p.1 c).2 wk) wk)
        (litFlagsH (p.2.pushConst p.1 c).1 (EnvV.ofT (p.2.pushConst p.1 c).2 wk) wk)
    else (p.2.pushConst p.1 c).1), (p.2.pushConst p.1 c).2)

/-- The store and the table after the installs of `L`, in order. -/
def instAll (wk : Wk) (L : List CInfoH) (p : Store × EnvT) : Store × EnvT := L.foldl (instStep wk) p

/-- One `installH` is `instStep` on the store and the table, the rest of the state kept. -/
theorem installH_eq (C : CoreI) (c : CInfoH) (σ : DS C) :
    Arms.installH C c σ = .ok ((), { σ with
      core := C.withStore σ.core (instStep σ.wk (C.store σ.core, σ.env) c).1
      env := (instStep σ.wk (C.store σ.core, σ.env) c).2 }) := by
  unfold Arms.installH
  simp only [instStep]

/-- The fold of installs from a state whose core is `withStore` of a store `st` and whose table is `E`. -/
theorem foldlM_installH_from (C : CoreI) (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st)
    (hww : ∀ (s : C.CS) (a b : Store), C.withStore (C.withStore s a) b = C.withStore s b)
    (L : List CInfoH) (σ : DS C) (st : Store) (E : EnvT) :
    L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match Arms.installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) { σ with core := C.withStore σ.core st, env := E } =
      .ok { σ with
        core := C.withStore σ.core (instAll σ.wk L (st, E)).1
        env := (instAll σ.wk L (st, E)).2 } := by
  induction L generalizing st E with
  | nil => rfl
  | cons c L ih =>
    simp only [List.foldlM, installH_eq, hsw, hww]
    exact ih _ _

/-- **The model's fold of installs** (M4b's `indArmH`, `L.foldlM installH`) over a nonempty block is `instAll`,
the rest of the state kept, for a core whose store accessor reads what `withStore` wrote and whose second
`withStore` replaces the first (M4a's `CoreSpec.store_with`, `.with_with`). (An empty block leaves the state as
it is: `List.foldlM_nil`.) -/
theorem foldlM_installH (C : CoreI) (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st)
    (hww : ∀ (s : C.CS) (a b : Store), C.withStore (C.withStore s a) b = C.withStore s b)
    (c : CInfoH) (L : List CInfoH) (σ : DS C) :
    (c :: L).foldlM (m := Except Exit) (fun (s : DS C) c =>
        match Arms.installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) σ =
      .ok { σ with
        core := C.withStore σ.core (instAll σ.wk (c :: L) (C.store σ.core, σ.env)).1
        env := (instAll σ.wk (c :: L) (C.store σ.core, σ.env)).2 } := by
  simp only [List.foldlM, installH_eq]
  exact foldlM_installH_from C hsw hww L σ _ _

end ConLecheX86.Prove.Env.Block
