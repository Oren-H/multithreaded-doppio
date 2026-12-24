module

public import ConLecheX86.F2.Models.Head.Machine
public import ConLecheX86.F2.Models.Head.Area
import ConLecheX86.M1.LinkBase

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-! ## The words -/

namespace Area

variable {A : Area}

theorem h_lt (A : Area) (i : Nat) : A.h i < 2 ^ 32 := (A.hp.getD i 0#32).isLt
theorem p_lt (A : Area) (i : Nat) : A.p i < 2 ^ 32 := (A.hp.getD (nSlots + i) 0#32).isLt

theorem Wf.copy (hw : A.Wf) (i j : Nat) : (A.copy i j).Wf := (hw.setH i _).setP i _

theorem h_copy (hw : A.Wf) {i j k : Nat} (hi : i < nSlots) (hk : k < nSlots) : (A.copy i j).h k = if i = k then A.h j else A.h k := by
  unfold Area.copy
  rw [Area.h_setP hk, Area.h_setH hw hi (h_lt A j)]

theorem p_copy (hw : A.Wf) {i j k : Nat} (hi : i < nSlots) : (A.copy i j).p k = if i = k then A.p j else A.p k := by
  unfold Area.copy
  rw [Area.p_setP (hw.setH i _) hi (p_lt A j), Area.p_setH hi]

/-- **The block `i .. i + n - 1` of `A'` is the block `j .. j + n - 1` of `A`**, both words; every other slot, the records and the next place are `A`'s. -/
structure Copied (A A' : Area) (i j n : Nat) : Prop where
  h : ∀ m, m < n → A'.h (i + m) = A.h (j + m)
  p : ∀ m, m < n → A'.p (i + m) = A.p (j + m)
  hOut : ∀ k, k < nSlots → k < i ∨ i + n ≤ k → A'.h k = A.h k
  pOut : ∀ k, k < nSlots → k < i ∨ i + n ≤ k → A'.p k = A.p k
  rc : A'.rc = A.rc
  nx : A'.nx = A.nx
  wf : A'.Wf

theorem Copied.refl (hw : A.Wf) (i j : Nat) : Copied A A i j 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, hw⟩

/-- A block that stands where it is wanted. -/
theorem Copied.same (hw : A.Wf) (i n : Nat) : Copied A A i i n :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, hw⟩

/-- **Downwards**: right when the target is not above the source without being clear of it. -/
theorem copied_down : ∀ (n : Nat) {A : Area} (_ : A.Wf) {i j : Nat}, i + n ≤ nSlots → j + n ≤ nSlots → j ≤ i ∨ i + n ≤ j →
    Copied A (A.copyDown (i + n) (j + n) n) i j n
  | 0, _, hw, i, j, _, _, _ => Copied.refl hw i j
  | n + 1, A, hw, i, j, hi, hj, ho => by
    have hin : i + n < nSlots := by omega
    have ih := copied_down n (A := A.copy (i + n) (j + n)) (hw.copy _ _) (i := i) (j := j) (by omega) (by omega) (by omega)
    show Copied A ((A.copy (i + n) (j + n)).copyDown (i + n) (j + n) n) i j (n + 1)
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun k hk h => ?_, fun k hk h => ?_, ih.rc, ih.nx, ih.wf⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · rw [ih.h m hm, h_copy hw hin (by omega), ite_eq_right (by omega)]
      · rw [ih.hOut _ (by omega) (.inr (Nat.le_refl _)), h_copy hw hin (by omega), ite_eq_left rfl]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · rw [ih.p m hm, p_copy hw hin, ite_eq_right (by omega)]
      · rw [ih.pOut _ (by omega) (.inr (Nat.le_refl _)), p_copy hw hin, ite_eq_left rfl]
    · rw [ih.hOut k hk (by omega), h_copy hw hin hk, ite_eq_right (by omega)]
    · rw [ih.pOut k hk (by omega), p_copy hw hin, ite_eq_right (by omega)]

/-- **Upwards**: right when the target is not below the source's end without being at or below its start. -/
theorem copied_up : ∀ (n : Nat) {A : Area} (_ : A.Wf) {i j : Nat}, i + n ≤ nSlots → j + n ≤ nSlots → i ≤ j ∨ j + n ≤ i →
    Copied A (A.copyUp i j n) i j n
  | 0, _, hw, i, j, _, _, _ => Copied.refl hw i j
  | n + 1, A, hw, i, j, hi, hj, ho => by
    have hin : i < nSlots := by omega
    have ih := copied_up n (A := A.copy i j) (hw.copy _ _) (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega)
    show Copied A ((A.copy i j).copyUp (i + 1) (j + 1) n) i j (n + 1)
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun k hk h => ?_, fun k hk h => ?_, ih.rc, ih.nx, ih.wf⟩
    · rcases m with _ | m
      · show ((A.copy i j).copyUp (i + 1) (j + 1) n).h i = A.h j
        rw [ih.hOut i hin (.inl (Nat.lt_succ_self _)), h_copy hw hin hin, ite_eq_left rfl]
      · rw [show i + (m + 1) = i + 1 + m by omega, show j + (m + 1) = j + 1 + m by omega, ih.h m (by omega), h_copy hw hin (by omega),
          ite_eq_right (by omega)]
    · rcases m with _ | m
      · show ((A.copy i j).copyUp (i + 1) (j + 1) n).p i = A.p j
        rw [ih.pOut i hin (.inl (Nat.lt_succ_self _)), p_copy hw hin, ite_eq_left rfl]
      · rw [show i + (m + 1) = i + 1 + m by omega, show j + (m + 1) = j + 1 + m by omega, ih.p m (by omega), p_copy hw hin, ite_eq_right (by omega)]
    · rw [ih.hOut k hk (by omega), h_copy hw hin hk, ite_eq_right (by omega)]
    · rw [ih.pOut k hk (by omega), p_copy hw hin, ite_eq_right (by omega)]

/-- **The handles `xs` stand at `i - 1, i - 2, ..`**; every other slot, the second words, the records and the next place are `A`'s. -/
structure Filled (A A' : Area) (i : Nat) (xs : List Handle) : Prop where
  h : ∀ m (hm : m < xs.length), A'.h (i - 1 - m) = xs[m]
  hOut : ∀ k, k < nSlots → k < i - xs.length ∨ i ≤ k → A'.h k = A.h k
  p : ∀ k, A'.p k = A.p k
  rc : A'.rc = A.rc
  nx : A'.nx = A.nx
  wf : A'.Wf

theorem filled : ∀ (xs : List Handle) {A : Area} (_ : A.Wf) {i : Nat}, xs.length ≤ i → i ≤ nSlots → (∀ x ∈ xs, x < 2 ^ 32) → Filled A (A.fillDown i xs) i xs
  | [], _, hw, _, _, _, _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ => rfl, rfl, rfl, hw⟩
  | x :: xs, A, hw, i, hl, hi, hx => by
    rw [List.length_cons] at hl
    have hin : i - 1 < nSlots := by omega
    have hx0 := hx x (List.mem_cons_self ..)
    have ih := filled xs (A := A.setH (i - 1) x) (hw.setH _ _) (i := i - 1) (by omega) (by omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    show Filled A ((A.setH (i - 1) x).fillDown (i - 1) xs) i (x :: xs)
    refine ⟨fun m hm => ?_, fun k hk h => ?_, fun k => ?_, ih.rc, ih.nx, ih.wf⟩
    · rcases m with _ | m
      · rw [Nat.sub_zero, ih.hOut _ hin (.inr (Nat.le_refl _)), Area.h_setH hw hin hx0, ite_eq_left rfl]; rfl
      · rw [show i - 1 - (m + 1) = i - 1 - 1 - m by omega, ih.h m (by simpa using hm)]; rfl
    · rw [List.length_cons] at h
      rw [ih.hOut k hk (by omega), Area.h_setH hw hin hx0, ite_eq_right (by omega)]
    · rw [ih.p k, Area.p_setH hin]

end Area

/-! ## The readings -/

section Rel

variable {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {st : Store} {A A' : Area} {lo bt hi : Nat}

/-- **Writes to slots below the bound change no reading at or above it.** -/
theorem Keep.slots {P : Nat → Prop} (hrc : A'.rc = A.rc) (hnx : A'.nx = A.nx)
    (hs : ∀ i, i < Area.nSlots → lo ≤ i ∨ P i → A'.h i = A.h i ∧ A'.p i = A.p i) : Keep Gd Lv st A lo P st A' where
  ext := Store.Ext.refl _
  made := fun h => ⟨h.lo, by rw [hnx]; exact h.hi, h.al⟩
  rt := fun _ => by unfold Area.rt Area.r; rw [hrc]
  rtop := fun _ => by unfold Area.rtop Area.r; rw [hrc]
  rl := fun _ => by unfold Area.rl Area.r; rw [hrc]
  rh := fun _ => .inl (by unfold Area.rh Area.r; rw [hrc])
  h := fun hi hr => .inl (hs _ (by cases hr <;> assumption) hi).1
  p := fun hi hr _ _ => (hs _ (by cases hr <;> assumption) hi).2

/-- **A slot that holds another one's two words stands for what that one stands for**, wherever the two lie. -/
theorem SlotR.at (hG : GdInst Gd) (hL : LvExt Lv) {st' : Store} {P : Nat → Prop} (k : Keep Gd Lv st A lo P st' A') {i j : Nat} {X : Expr}
    (hin : i < Area.nSlots) (e1 : A'.h i = A.h j) (e2 : A.h j = 0 → A'.p i = A.p j) (h : SlotR Gd Lv st A lo bt hi j X) : SlotR Gd Lv st' A' lo bt hi i X := by
  cases h with
  | node _ h0 h1 hg => exact .node hin (by rw [e1]; exact h0) (by rw [e1]; exact decodeE_ext k.ext h1) hg
  | rcd _ h0 hq hp hr => exact .rcd hin (by rw [e1]; exact h0) (by rw [e2 h0]; exact hq) (by rw [e2 h0]; exact hp) (by rw [e2 h0]; exact hr.keep hG hL k)

/-- An environment from its slots: the variable `k` at `e - 1 - k`. -/
theorem EnvR.of_slots : ∀ (V : List Expr) {e : Nat}, lo + V.length ≤ e → (∀ k (hk : k < V.length), SlotR Gd Lv st A lo bt hi (e - 1 - k) V[k]) →
    EnvR Gd Lv st A lo bt hi e V
  | [], _, _, _ => .nil
  | X :: V, e, hl, h => by
    rw [List.length_cons] at hl
    refine .cons (e := e - 1) (by omega) (by omega) (h 0 (Nat.succ_pos _)) (EnvR.of_slots V (by omega) (fun k hk => ?_))
    have := h (k + 1) (by simpa using hk)
    rwa [show e - 1 - (k + 1) = e - 1 - 1 - k by omega] at this

/-- The arguments from their slots. -/
theorem ArgsR.of_slots : ∀ (S : List Expr) {a sb : Nat}, a + S.length = sb → (∀ k (hk : k < S.length), SlotR Gd Lv st A lo bt hi (a + k) S[k]) →
    ArgsR Gd Lv st A lo bt hi sb a S
  | [], a, sb, hl, _ => by rw [← hl]; exact .nil
  | X :: S, a, sb, hl, h => by
    rw [List.length_cons] at hl
    refine .cons (by omega) (h 0 (Nat.succ_pos _)) (ArgsR.of_slots S (by omega) (fun k hk => ?_))
    have := h (k + 1) (by simpa using hk)
    rwa [show a + (k + 1) = a + 1 + k by omega] at this

/-- The arguments' slots. -/
theorem ArgsR.slots {sb : Nat} : ∀ {S : List Expr} {a : Nat}, ArgsR Gd Lv st A lo bt hi sb a S →
    a + S.length = sb ∧ ∀ k (hk : k < S.length), SlotR Gd Lv st A lo bt hi (a + k) S[k]
  | [], _, h => by cases h; exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | X :: S, a, h => by
    cases h with
    | cons hlt hs hr =>
      obtain ⟨h1, h2⟩ := ArgsR.slots hr
      refine ⟨by rw [List.length_cons]; omega, fun k hk => ?_⟩
      rcases k with _ | k
      · exact hs
      · have := h2 k (by simpa using hk)
        rwa [show a + 1 + k = a + (k + 1) by omega] at this

/-- What the arguments stand for is one list. -/
theorem ArgsR.det (hR : RelOK Gd Lv) {sb a : Nat} {S S' : List Expr} {lo' bt' hi' : Nat} (h : ArgsR Gd Lv st A lo bt hi sb a S)
    (h' : ArgsR Gd Lv st A lo' bt' hi' sb a S') : S = S' := by
  obtain ⟨h1, h2⟩ := h.slots
  obtain ⟨h1', h2'⟩ := h'.slots
  exact List.ext_getElem (by omega) fun k hk hk' => (h2 k hk).det hR (h2' k hk')

end Rel

/-! ## The fields of a constructor's application -/

private theorem view_run {h : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? h = some v) : (Red.view h : RM NodeE) σ = .ok (v, σ) := by
  unfold Red.view Red.readS
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hv]
  rfl

/-- **`putFields` writes the last `n` arguments of an application**, the last one uppermost. -/
theorem putFields_run {σ : RState} : ∀ (n : Nat) {A : Area} {i : Nat} {m : Handle} {H : Expr} {xs : List Expr},
    σ.store.decodeE m = some (Expr.mkAppN H xs) → n ≤ xs.length →
    ∃ hs : List Handle, putFields A i m n σ = .ok (A.fillDown i hs, σ) ∧ hs.length = n ∧
      ∀ k (hk : k < hs.length), σ.store.decodeE hs[k] = xs[xs.length - 1 - k]?
  | 0, _, _, _, _, _, _, _ => ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, A, i, m, H, xs, hm, hn => by
    obtain ⟨ys, y, rfl⟩ : ∃ ys y, xs = ys ++ [y] := by
      have hne : xs ≠ [] := by intro h; rw [h] at hn; exact absurd hn (Nat.not_succ_le_zero _)
      exact ⟨xs.dropLast, xs.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    rw [mkAppN_snoc] at hm
    obtain ⟨f, x, hv, -, -, hf, hx⟩ := decodeE_app_inv hm
    rw [List.length_append, List.length_singleton] at hn
    obtain ⟨hs, h1, h2, h3⟩ := putFields_run n (A := A.setH (i - 1) x) (i := i - 1) hf (by omega)
    refine ⟨x :: hs, ?_, by rw [List.length_cons, h2], fun k hk => ?_⟩
    · show ((Red.view m : RM NodeE) >>= _) σ = _
      rw [runBind (view_run hv)]
      exact h1
    · rw [List.length_append, List.length_singleton]
      rcases k with _ | k
      · rw [show ys.length + 1 - 1 - 0 = ys.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        exact hx
      · have hk' : k < hs.length := by simpa using hk
        rw [show ys.length + 1 - 1 - (k + 1) = ys.length - 1 - k by omega, List.getElem?_append_left (by omega)]
        exact h3 k hk'

/-! ## The slots of a fired rule -/

section Fire

variable {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {st : Store} {A : Area} {bt ro : Nat}

/-- The area that `rFire` leaves: the `n` arguments behind the major just below `b`, the first `p` arguments from `b` on, the fields `hs` below `b + q`. -/
def Area.fired (A : Area) (a sb b p q n : Nat) (hs : List Handle) : Area :=
  (if b = a then A.copyDown b sb n else (A.copyDown b sb n).copyUp b a p).fillDown (b + q) hs

/-- **The state behind a fired rule.** The arguments are `xs` (up to the major) and `rest`; the rule takes the first `p` of `xs` and the fields `fs`, the last
one first, whose handles are `hs`. In the area that `rFire` leaves, the new environment's values are `fs`, then the first `p` arguments, the last one first,
and the arguments are `rest`; no slot at or above the old end of the arguments has changed. -/
theorem fire_slots (hG : GdInst Gd) (hL : LvExt Lv) (hw : A.Wf) {a sb p : Nat} {xs rest fs : List Expr} {hs : List Handle}
    (hS : ArgsR Gd Lv st A sb bt ro sb a (xs ++ rest)) (hp : p ≤ xs.length) (hsb : sb ≤ Area.nSlots) (hlen : hs.length = fs.length)
    (hdec : ∀ k (hk : k < hs.length), hs[k] ≠ 0 ∧ hs[k] < 2 ^ 32 ∧ st.decodeE hs[k] = fs[k]?) (hgd : ∀ X ∈ fs, Gd 0 X)
    (hroom : p + fs.length + rest.length ≤ min sb (a + (p + fs.length))) {b : Nat} (hb : b = min (sb - (p + fs.length)) a) :
    let A' := A.fired a sb b p (p + fs.length) rest.length hs
    ArgsR Gd Lv st A' b bt ro b (b - rest.length) rest ∧ EnvR Gd Lv st A' b bt ro (b + (p + fs.length)) (fs ++ (xs.take p).reverse) ∧
      A'.Wf ∧ A'.rc = A.rc ∧ A'.nx = A.nx ∧ (∀ i, i < Area.nSlots → sb ≤ i → A'.h i = A.h i ∧ A'.p i = A.p i) := by
  intro A'
  obtain ⟨hend, hsl⟩ := hS.slots
  rw [List.length_append] at hend
  have h1 : b + (p + fs.length) ≤ sb := by omega
  have h2 : rest.length ≤ b := by omega
  have h3 : b ≤ a := by omega
  have c1 : Area.Copied A (A.copyDown b sb rest.length) (b - rest.length) (a + xs.length) rest.length := by
    have := Area.copied_down rest.length hw (i := b - rest.length) (j := a + xs.length) (by omega) (by omega) (by omega)
    rwa [show b - rest.length + rest.length = b by omega, show a + xs.length + rest.length = sb by omega] at this
  have c2 : Area.Copied (A.copyDown b sb rest.length)
      (if b = a then A.copyDown b sb rest.length else (A.copyDown b sb rest.length).copyUp b a p) b a p := by
    by_cases hba : b = a
    · rw [ite_eq_left hba, hba]; rw [hba] at c1; exact Area.Copied.same c1.wf a p
    · rw [ite_eq_right hba]; exact Area.copied_up p c1.wf (by omega) (by omega) (.inl h3)
  have c3 : Area.Filled _ A' (b + (p + fs.length)) hs := Area.filled hs c2.wf (by omega) (by omega) (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact (hdec k hk).2.1)
  have hhi : ∀ i, i < Area.nSlots → sb ≤ i → A'.h i = A.h i ∧ A'.p i = A.p i := fun i hi hs' =>
    ⟨by rw [c3.hOut i hi (by omega), c2.hOut i hi (by omega), c1.hOut i hi (by omega)],
     by rw [c3.p i, c2.pOut i hi (by omega), c1.pOut i hi (by omega)]⟩
  have hrc : A'.rc = A.rc := by rw [c3.rc, c2.rc, c1.rc]
  have hnx : A'.nx = A.nx := by rw [c3.nx, c2.nx, c1.nx]
  have hk : Keep Gd Lv st A sb (fun _ => False) st A' := Keep.slots hrc hnx (fun i hi h => hhi i hi (h.resolve_right id))
  refine ⟨?_, ?_, c3.wf, hrc, hnx, hhi⟩
  · refine ArgsR.of_slots rest (by omega) (fun k hkr => ?_)
    have hs1 := hsl (xs.length + k) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at hs1
    simp only [Nat.add_sub_cancel_left] at hs1
    have hin : b - rest.length + k < Area.nSlots := by omega
    refine (SlotR.at hG hL hk hin (j := a + (xs.length + k)) ?_ (fun _ => ?_) hs1).mono (by omega)
    · rw [c3.hOut _ hin (by omega), c2.hOut _ hin (by omega), c1.h k hkr, Nat.add_assoc]
    · rw [c3.p, c2.pOut _ hin (by omega), c1.p k hkr, Nat.add_assoc]
  · refine EnvR.of_slots _ (by rw [List.length_append, List.length_reverse, List.length_take]; omega) (fun k hkv => ?_)
    rw [List.length_append, List.length_reverse, List.length_take] at hkv
    by_cases hkf : k < fs.length
    · have hkh : k < hs.length := by omega
      obtain ⟨d0, d1, d2⟩ := hdec k hkh
      have e := c3.h k hkh
      rw [List.getElem_append_left hkf]
      refine .node (by omega) (by rw [e]; exact d0) (by rw [e, d2]; exact List.getElem?_eq_getElem hkf) (hgd _ (List.getElem_mem hkf))
    · have hin : b + (p + fs.length) - 1 - k < Area.nSlots := by omega
      have hkp : p - 1 - (k - fs.length) < p := by omega
      have hs1 := hsl (p - 1 - (k - fs.length)) (by rw [List.length_append]; omega)
      rw [List.getElem_append_left (by omega)] at hs1
      have ev : (fs ++ (xs.take p).reverse)[k]'(by rw [List.length_append, List.length_reverse, List.length_take]; omega) =
          xs[p - 1 - (k - fs.length)]'(by omega) := by
        rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_take]
        congr 1; rw [List.length_take]; omega
      rw [ev]
      refine (SlotR.at hG hL hk hin (j := a + (p - 1 - (k - fs.length))) ?_ (fun _ => ?_) hs1).mono (by omega)
      · rw [c3.hOut _ hin (by omega), show b + (p + fs.length) - 1 - k = b + (p - 1 - (k - fs.length)) by omega, c2.h _ hkp,
          c1.hOut _ (by omega) (by omega)]
      · rw [c3.p, show b + (p + fs.length) - 1 - k = b + (p - 1 - (k - fs.length)) by omega, c2.p _ hkp, c1.pOut _ (by omega) (by omega)]

end Fire

/-- **`rFire` with room and a step left** leaves the area `Area.fired` with the last `nf` arguments of the major as its fields, and goes to the body. -/
theorem rFire_run {s : MS} {σ : RState} {m p nf : Nat} {body major : Handle} {H : Expr} {ys : List Expr}
    (hd : σ.store.decodeE major = some (Expr.mkAppN H ys)) (hn : nf ≤ ys.length) (hc : s.c ≠ 0) (hb : σ.store.lbr body ≤ p + nf)
    (hr : p + nf + (s.sb - (s.a + m)) ≤ min s.sb (s.a + (p + nf))) :
    ∃ hs : List Handle, hs.length = nf ∧ (∀ k (hk : k < hs.length), σ.store.decodeE hs[k] = ys[ys.length - 1 - k]?) ∧
      rFire s m p body major nf σ =
        .ok ((.disp, { s with
          A := s.A.fired s.a s.sb (min (s.sb - (p + nf)) s.a) p (p + nf) (s.sb - (s.a + m)) hs, t := body,
          e := min (s.sb - (p + nf)) s.a + (p + nf), a := min (s.sb - (p + nf)) s.a - (s.sb - (s.a + m)),
          sb := min (s.sb - (p + nf)) s.a, c := s.c - 1 }), σ) := by
  obtain ⟨hs, h1, h2, h3⟩ := putFields_run nf
    (A := if min (s.sb - (p + nf)) s.a = s.a then s.A.copyDown (min (s.sb - (p + nf)) s.a) s.sb (s.sb - (s.a + m))
      else (s.A.copyDown (min (s.sb - (p + nf)) s.a) s.sb (s.sb - (s.a + m))).copyUp (min (s.sb - (p + nf)) s.a) s.a p)
    (i := min (s.sb - (p + nf)) s.a + (p + nf)) hd hn
  refine ⟨hs, h2, h3, ?_⟩
  unfold rFire
  rw [runBind (show lbrM body σ = .ok (σ.store.lbr body, σ) from rfl)]
  simp only []
  rw [ite_eq_right (by omega), runBind h1]
  rfl

/-- **`rFire` without room or without a step** hands the state over as it is. -/
theorem rFire_hand {s : MS} {σ : RState} {m p nf : Nat} {body major : Handle}
    (hr : p + nf < σ.store.lbr body ∨ min s.sb (s.a + (p + nf)) < p + nf + (s.sb - (s.a + m)) ∨ s.c = 0) : rFire s m p body major nf σ = .ok ((.hand, s), σ) := by
  unfold rFire
  rw [runBind (show lbrM body σ = .ok (σ.store.lbr body, σ) from rfl)]
  simp only []
  rw [ite_eq_left hr]
  rfl

/-- **The area with the two arguments alone.** -/
theorem MS.twoArgs_facts (s : MS) {A : Area} (hA : A.Wf) (hn : s.a + 1 < Area.nSlots) {x y : Handle} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (s.twoArgs A x y).Wf ∧ (s.twoArgs A x y).nx = Area.recLo ∧ (s.twoArgs A x y).h s.a = x ∧ (s.twoArgs A x y).h (s.a + 1) = y := by
  have w0 : ({ A with nx := Area.recLo } : Area).Wf := ⟨hA.hp, hA.rc, Nat.le_refl _, by show Area.recLo ≤ _; decide, by show Area.recLo % 16 = 0; decide⟩
  unfold MS.twoArgs
  refine ⟨(w0.setH _ _).setH _ _, rfl, ?_, ?_⟩
  · rw [Area.h_setH (w0.setH _ _) hn hy, ite_eq_right (by omega), Area.h_setH w0 (by omega) hx, ite_eq_left rfl]
  · rw [Area.h_setH (w0.setH _ _) hn hy, ite_eq_left rfl]

end ConLecheX86.Link.Head
