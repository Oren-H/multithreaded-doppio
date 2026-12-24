import ConLecheX86.F2.Prove.F7.Moved.WalkC
import ConLecheX86.F2.Prove.F7.Moved.MoveC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.Ctx (CtxTab CtxPlaces cwd tyAt tyCount)

namespace ConLecheX86.F2.Prove.F7.Moved

/-! ## The second look -/

section Look

variable {st : Store}

theorem andW_ok {r : MqW} {k : Nat → Nat → MqW} (h : (andW r k).ok = true) : r.ok = true ∧ andW r k = k r.x r.left := by
  unfold andW at h ⊢
  cases hr : r.ok with
  | true => exact ⟨rfl, by simp⟩
  | false => rw [hr] at h; simp only [Bool.false_eq_true, ite_false] at h; rw [hr] at h; exact nomatch h

theorem andW_go {r : MqW} {k : Nat → Nat → MqW} (h : r.ok = true) : andW r k = k r.x r.left := by unfold andW; rw [ite_eq_left h]
theorem andW_no {r : MqW} {k : Nat → Nat → MqW} (h : r.ok = false) : andW r k = r := by unfold andW; rw [ite_eq_right (by rw [h]; decide)]

/-- A node's walk, by its kind: nothing to look at; nothing left; children one behind the other; one child; a variable. -/
theorem wk_ind (hwf : st.WF) {P : Nat → Prop} (off : ∀ e, LiveE st e → st.hasFV e = false → P e)
    (two : ∀ e a b, LiveE st e → LiveE st a → LiveE st b → st.hasFV e = true → (∀ y x n, wk st y e x (n + 1) = andW (wk st y a x n) (wk st y b)) → P a → P b → P e)
    (three : ∀ e a b c, LiveE st e → LiveE st a → LiveE st b → LiveE st c → st.hasFV e = true →
      (∀ y x n, wk st y e x (n + 1) = andW (wk st y a x n) fun x n => andW (wk st y b x n) (wk st y c)) → P a → P b → P c → P e)
    (one : ∀ e a, LiveE st e → LiveE st a → st.hasFV e = true → (∀ y x n, wk st y e x (n + 1) = wk st y a x n) → P a → P e)
    (var : ∀ e i a, LiveE st e → st.hasFV e = true → st.viewE? e = some (.fvar i a) → P e)
    (none : ∀ e, LiveE st e → st.hasFV e = true → (∀ y x n, wk st y e x (n + 1) = ⟨false, x, n⟩) → P e) : ∀ e, LiveE st e → P e := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro hl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have hk := kids hwf hv
  cases hf : st.hasFV e with
  | false => exact off e hl hf
  | true =>
  cases v with
  | app a b =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    exact two e b a hl h4 h2 hf (fun y x n => (wk_two hwf hf hv (.inl rfl)).1) (ih _ h3 h4) (ih _ h1 h2)
  | lam a b =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    exact two e a b hl h2 h4 hf (fun y x n => (wk_two hwf hf hv (.inr (.inl rfl))).1) (ih _ h1 h2) (ih _ h3 h4)
  | forallE a b =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    exact two e a b hl h2 h4 hf (fun y x n => (wk_two hwf hf hv (.inr (.inr rfl))).1) (ih _ h1 h2) (ih _ h3 h4)
  | letE a b c =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hk
    exact three e a b c hl h2 h4 h6 hf (fun y x n => wk_let hwf hf hv) (ih _ h1 h2) (ih _ h3 h4) (ih _ h5 h6)
  | proj s i a => obtain ⟨h1, h2⟩ := hk; exact one e a hl h2 hf (fun y x n => wk_proj hwf hf hv) (ih _ h1 h2)
  | fvar i a => exact var e i a hl hf hv
  | bvar _ | sort _ | const _ _ | natLit _ | strLit _ =>
    refine none e hl hf fun y x n => ?_
    unfold wk
    rw [Store.mqWalk, ite_eq_right (by rw [hf]; decide)]
    simp only [hv]

/-- The variable that is met stays. -/
theorem wk_keep (hwf : st.WF) : ∀ e, LiveE st e → ∀ y x n, x ≠ 0 → (wk st y e x n).x = x := by
  have two : ∀ {r : MqW} {k : Nat → Nat → MqW} {x : Nat}, r.x = x → (∀ n, (k x n).x = x) → (andW r k).x = x := by
    intro r k x h1 h2
    cases hr : r.ok with
    | true => rw [andW_go hr, h1]; exact h2 _
    | false => rw [andW_no hr]; exact h1
  refine wk_ind hwf ?_ ?_ ?_ ?_ ?_ ?_
  · intro e _ hf y x n _; rw [wk_off hf]
  · intro e a b _ _ _ hf hw ha hb y x n hx
    cases n with
    | zero => rw [wk_zero hf]
    | succ n => rw [hw]; exact two (ha y x n hx) fun m => hb y x m hx
  · intro e a b c _ _ _ _ hf hw ha hb hc y x n hx
    cases n with
    | zero => rw [wk_zero hf]
    | succ n => rw [hw]; exact two (ha y x n hx) fun m => two (hb y x m hx) fun m => hc y x m hx
  · intro e a _ _ hf hw ha y x n hx
    cases n with
    | zero => rw [wk_zero hf]
    | succ n => rw [hw]; exact ha y x n hx
  · intro e i a _ hf hv y x n hx
    cases n with
    | zero => rw [wk_zero hf]
    | succ n =>
      rw [wk_fvar hf hv]
      repeat' split
      all_goals first | rfl | skip
      rename_i h; rcases h with h | h
      · exact absurd h hx
      · exact h.symm
  · intro e _ hf hw y x n _
    cases n with
    | zero => rw [wk_zero hf]
    | succ n => rw [hw]

/-- What the look from `z` says beside the look from `X`, where a look that was fine (`r0`) met `X` alone. -/
structure Same (X : Nat) (r0 r r' : MqW) : Prop where
  ok : r.ok = r'.ok
  left : r.left = r'.left
  fine : r.ok = true → r.left = r0.left ∧ (r.x = 0 ∨ r.x = X)
  fix : r'.x = X

/-- **The look begins with the variable that is known already**: `X` is the one variable that the first look met. -/
theorem wk_from (hwf : st.WF) {X : Nat} (hX : X ≠ 0) : ∀ e, LiveE st e → ∀ x0 n, (wk st 0 e x0 n).ok = true → (wk st 0 e x0 n).x = 0 ∨ (wk st 0 e x0 n).x = X →
    ∀ y z, z = 0 ∨ z = X → Same X (wk st 0 e x0 n) (wk st y e z n) (wk st y e X n) := by
  have mid : ∀ {e x n}, LiveE st e → (wk st 0 e x n).x = 0 ∨ (wk st 0 e x n).x = X → x = 0 ∨ x = X := by
    intro e x n hl h
    by_cases h0 : x = 0
    · exact .inl h0
    · rw [wk_keep hwf e hl 0 x n h0] at h; exact h
  have two : ∀ {r0 r r' : MqW} {k0 k : Nat → Nat → MqW}, Same X r0 r r' → r0.ok = true →
      (∀ z, z = 0 ∨ z = X → r0.x = 0 ∨ r0.x = X → Same X (k0 r0.x r0.left) (k z r0.left) (k X r0.left)) → (r0.x = 0 ∨ r0.x = X) → Same X (andW r0 k0) (andW r k) (andW r' k) := by
    intro r0 r r' k0 k h h0 hk hx
    cases hr : r.ok with
    | true =>
      obtain ⟨hl, hz⟩ := h.fine hr
      rw [andW_go h0, andW_go hr, andW_go (h.ok.symm.trans hr), h.fix, ← h.left, hl]
      exact hk r.x hz hx
    | false =>
      rw [andW_no hr, andW_no (h.ok.symm.trans hr)]
      exact ⟨h.ok, h.left, fun h1 => (Bool.false_ne_true (hr.symm.trans h1)).elim, h.fix⟩
  refine wk_ind hwf ?_ ?_ ?_ ?_ ?_ ?_
  · intro e _ hf x0 n _ _ y z hz
    rw [wk_off hf, wk_off hf, wk_off hf]
    exact ⟨rfl, rfl, fun _ => ⟨rfl, hz⟩, rfl⟩
  · intro e a b _ hla hlb hf hw ha hb x0 n h0 hx y z hz
    cases n with
    | zero => rw [wk_zero hf] at h0; exact nomatch h0
    | succ n =>
      rw [hw] at h0 hx ⊢
      rw [hw, hw]
      obtain ⟨h1, h2⟩ := andW_ok h0
      rw [h2] at h0 hx
      have hx1 := mid hlb hx
      exact two (ha x0 n h1 hx1 y z hz) h1 (fun z hz _ => hb _ _ h0 hx y z hz) hx1
  · intro e a b c _ hla hlb hlc hf hw ha hb hc x0 n h0 hx y z hz
    cases n with
    | zero => rw [wk_zero hf] at h0; exact nomatch h0
    | succ n =>
      rw [hw] at h0 hx ⊢
      rw [hw, hw]
      obtain ⟨h1, h2⟩ := andW_ok h0
      rw [h2] at h0 hx
      obtain ⟨h3, h4⟩ := andW_ok h0
      rw [h4] at h0 hx
      have hx2 := mid hlc hx
      have hx1 := mid hlb hx2
      exact two (ha x0 n h1 hx1 y z hz) h1 (fun z hz _ => two (hb _ _ h3 hx2 y z hz) h3 (fun z hz _ => hc _ _ h0 hx y z hz) hx2) hx1
  · intro e a _ _ hf hw ha x0 n h0 hx y z hz
    cases n with
    | zero => rw [wk_zero hf] at h0; exact nomatch h0
    | succ n => rw [hw] at h0 hx ⊢; rw [hw, hw]; exact ha x0 n h0 hx y z hz
  · intro e i a hl hf hv x0 n h0 hx y z hz
    have he : e ≠ 0 := Nat.ne_of_gt (ConLecheX86.Link.viewE_pos hwf hv)
    cases n with
    | zero => rw [wk_zero hf] at h0; exact nomatch h0
    | succ n =>
      rw [wk_fvar hf hv] at h0 hx ⊢
      rw [wk_fvar hf hv, wk_fvar hf hv]
      by_cases h1 : e = 0 ∨ st.hasFV a = true ∨ i < nameBase
      · rw [ite_eq_left h1] at h0; exact nomatch h0
      rw [ite_eq_right h1] at h0 hx ⊢
      by_cases h2 : e = y
      · have h3 : e = y ∨ st.hasFV a = true ∨ i < nameBase := .inl h2
        rw [ite_eq_left h3, ite_eq_left h3]
        exact ⟨rfl, rfl, (fun h => nomatch h), rfl⟩
      have h3 : ¬ (e = y ∨ st.hasFV a = true ∨ i < nameBase) := fun h => h.elim h2 fun h => h1 (.inr h)
      rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h4 : i < mqName
      · rw [ite_eq_left h4, ite_eq_left h4, ite_eq_left h4]
        exact ⟨rfl, rfl, fun _ => ⟨rfl, hz⟩, rfl⟩
      rw [ite_eq_right h4] at h0 hx ⊢
      rw [ite_eq_right h4, ite_eq_right h4]
      by_cases h5 : x0 = 0 ∨ x0 = e
      · rw [ite_eq_left h5] at hx ⊢
        have h6 : X = e := (hx.resolve_left he).symm
        subst h6
        rw [ite_eq_left hz, ite_eq_left (.inr rfl)]
        exact ⟨rfl, rfl, fun _ => ⟨rfl, .inr rfl⟩, rfl⟩
      · rw [ite_eq_right h5] at h0; exact nomatch h0
  · intro e _ hf hw x0 n h0
    cases n with
    | zero => rw [wk_zero hf] at h0; exact nomatch h0
    | succ n => rw [hw] at h0; exact nomatch h0

theorem look_eq (y a b n : Nat) : st.mqLook y a b n = andW (wk st y a 0 n) (wk st y b) := rfl

/-- **The second look**, from the variable that the first one found. -/
theorem look_from (hwf : st.WF) {a b n X : Nat} (hla : LiveE st a) (hlb : LiveE st b) (hX : X ≠ 0) (h0 : (st.mqLook 0 a b n).ok = true) (hx : (st.mqLook 0 a b n).x = X) (y : Nat) :
    (st.mqLook y a b n).ok = (andW (wk st y a X n) (wk st y b)).ok ∧ ((wk st y a X n).ok = true → (wk st y a X n).x = X) ∧
      ((andW (wk st y a X n) (wk st y b)).ok = true → (andW (wk st y a X n) (wk st y b)).x = X) := by
  rw [look_eq] at h0 hx ⊢
  obtain ⟨h1, h2⟩ := andW_ok h0
  rw [h2] at h0 hx
  have hx1 : (wk st 0 a 0 n).x = 0 ∨ (wk st 0 a 0 n).x = X := by
    by_cases h : (wk st 0 a 0 n).x = 0
    · exact .inl h
    · rw [wk_keep hwf b hlb 0 _ _ h] at hx; exact .inr hx
  have s1 := wk_from hwf hX a hla 0 n h1 hx1 y 0 (.inl rfl)
  refine ⟨?_, fun _ => s1.fix, fun h => ?_⟩
  · cases hr : (wk st y a 0 n).ok with
    | true =>
      obtain ⟨hl, hz⟩ := s1.fine hr
      have s2 := wk_from hwf hX b hlb _ _ h0 (.inr hx) y _ hz
      rw [andW_go hr, andW_go (s1.ok.symm.trans hr), s1.fix, ← s1.left, hl]
      exact s2.ok
    | false => rw [andW_no hr, andW_no (s1.ok.symm.trans hr)]; exact s1.ok
  · obtain ⟨h3, h4⟩ := andW_ok h
    rw [h4, s1.fix]
    exact wk_keep hwf b hlb y X _ hX

end Look

/-! ## The first variable of a type -/

section First

variable {σ : RState} {us ws : List (BitVec 32)} {top : BitVec 64}

/-- **The first variable of the type of `x`**, out of the table's words: `x` stands at the place `p`, its node says so, and the table's second word there is the least place of the type. -/
theorem first_some (hwf : σ.store.WF) (hT : CtxTab σ.store σ.opened σ.lows top ws) (hP : CtxPlaces σ.opened us) {p : Nat} {x : Handle} (hp : σ.opened[p]? = some x) (hx : x ≠ 0) :
    ∃ T i x', σ.store.viewE? x = some (.fvar i T) ∧ (us.getD (x + 5) 0#32).toNat = p ∧ p < σ.opened.length ∧ cwd ws p 0 = x ∧ cwd ws p 1 ≤ p ∧ cwd ws (cwd ws p 1) 0 = x' ∧ x' ≠ 0 ∧
      σ.store.viewE? x' = some (.fvar nameBase T) ∧ σ.opened[cwd ws p 1]? = some x' ∧ σ.mqFirst x = some (p, cwd ws p 1, x') := by
  obtain ⟨T, hv⟩ := hT.name p x hp hx
  have hpl := hP p x hp hx
  have hvt : ∀ {v i T}, σ.store.viewE? v = some (.fvar i T) → σ.store.varTy v = some T := fun h => by unfold Store.varTy; rw [h]
  have hty : tyAt σ.store σ.opened p = some T := by
    unfold tyAt; rw [hp]
    show (if x = 0 then none else σ.store.varTy x) = _
    rw [ite_eq_right hx]; exact hvt hv
  obtain ⟨hq, hqt, hql⟩ := hT.first p T hty
  obtain ⟨x', hx', h0'⟩ : ∃ x', σ.opened[cwd ws p 1]? = some x' ∧ x' ≠ 0 := by
    unfold tyAt at hqt
    cases h : σ.opened[cwd ws p 1]? with
    | none => rw [h] at hqt; exact nomatch hqt
    | some v =>
      refine ⟨v, rfl, fun h0 => ?_⟩
      rw [h, h0] at hqt; exact nomatch hqt
  obtain ⟨T', hv'⟩ := hT.name _ x' hx' h0'
  have hT' : T' = T := by
    unfold tyAt at hqt
    rw [hx'] at hqt
    have h1 : (if x' = 0 then none else σ.store.varTy x') = some T := hqt
    rw [ite_eq_right h0', hvt hv'] at h1
    exact Option.some.inj h1
  subst hT'
  have hbelow : ∀ q', q' < cwd ws p 1 → ∀ v, σ.opened[q']? = some v → σ.store.varTy v ≠ some T' := fun q' hq' v hv0 h1 => by
    refine hql q' hq' ?_
    unfold tyAt; rw [hv0]
    show (if v = 0 then none else σ.store.varTy v) = _
    rw [ite_eq_right fun h0 => by rw [h0, ConLecheX86.F2.Prove.Ctx.varTy_zero hwf] at h1; exact nomatch h1]; exact h1
  have hcnt : tyCount σ.store σ.opened (cwd ws p 1) T' = 0 := by
    unfold tyCount
    rw [List.countP_eq_zero]
    intro v hv0
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv0
    rw [List.getElem?_take] at hj
    split at hj
    · rename_i hlt
      simp only [decide_eq_true_eq, not_and]
      exact fun _ => hbelow j hlt v hj
    · exact nomatch hj
  rw [hcnt] at hv'
  have hlen : p < σ.opened.length := (List.getElem?_eq_some_iff.mp hp).1
  have hlenq : cwd ws p 1 < σ.opened.length := Nat.lt_of_le_of_lt hq hlen
  have hidx : σ.opened.idxOf? x = some p := by
    rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem]
    refine ⟨hlen, ?_, fun j hj => ?_⟩
    · have := (List.getElem?_eq_some_iff.mp hp).2
      rw [this]; exact beq_self_eq_true _
    · intro h1
      have h2 := eq_of_beq h1
      have h3 := hP j x (List.getElem?_eq_some_iff.mpr ⟨by omega, h2⟩) hx
      omega
  have hfind : σ.opened.findIdx? (fun v => decide (σ.store.varTy v = some T')) = some (cwd ws p 1) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hlenq, ?_, fun j hj => ?_⟩
    · rw [(List.getElem?_eq_some_iff.mp hx').2]; exact decide_eq_true (hvt hv')
    · have h1 : j < σ.opened.length := by omega
      simpa using hbelow j hj _ (List.getElem?_eq_getElem h1)
  refine ⟨T', _, x', hv, hpl, hlen, hT.node p x hp, hq, hT.node _ x' hx', h0', hv', hx', ?_⟩
  unfold RState.mqFirst
  rw [hidx, hvt hv]
  simp only [hfind, hx', Option.getD_some]

/-- A variable that stands nowhere. -/
theorem first_none {x : Handle} (h : ∀ p : Nat, σ.opened[p]? ≠ some x) : σ.mqFirst x = none := by
  have h1 : σ.opened.idxOf? x = none := by
    rw [List.idxOf?, List.findIdx?_eq_none_iff]
    intro v hv
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hv
    cases hb : (v == x) with
    | false => rfl
    | true => rw [eq_of_beq hb] at hp; exact absurd hp (h p)
  unfold RState.mqFirst; rw [h1]

/-- **One name given is a nest of its own.** -/
theorem nest_one (hT : CtxTab σ.store σ.opened σ.lows top ws) (hl : ∀ (p : Nat) (v : Handle) (l : Nat), σ.opened[p]? = some v → v ≠ 0 → σ.lows[p]? = some l → l ≤ v) {p : Nat} {x : Handle}
    (hp : σ.opened[p]? = some x) (hx : x ≠ 0) : NestAt σ p [x] := by
  have hlen : p < σ.opened.length := (List.getElem?_eq_some_iff.mp hp).1
  have hle := hT.le
  have one : ∀ {i : Nat} {v : Handle}, [x][i]? = some v → i = 0 ∧ v = x := fun {i v} h => by
    cases i with
    | zero => exact ⟨rfl, (Option.some.inj h).symm⟩
    | succ i => exact nomatch h
  refine ⟨fun _ => by show p + 1 ≤ _; omega, fun i v h => ?_, fun i v h _ => ?_, fun i v h hf => ?_, fun i hi _ => ?_⟩
  · rw [(one h).2]; exact hx
  · rw [(one h).1, (one h).2]; exact hp
  · have := (one h).1; omega
  · have h0 : i = 0 := Nat.lt_one_iff.1 hi
    subst h0
    exact ⟨_, hT.low p x hp hx, fun j v h _ => by rw [(one h).2]; exact hl p x _ hp hx (hT.low p x hp hx)⟩

end First

/-! ## The model's answers -/

section Move

/-- The state with other single words. -/
def setW (σ : RState) (w : HmWords) : RState := { σ with hm := { σ.hm with w := w } }

variable {σ : RState} {d : Nat} {a b : Handle}

theorem move_none (h : σ.mqStands σ.hm.w.mqPlace.toNat = false) : mqMoveH d a b σ = .ok (none, setW σ { σ.hm.w with mqPlace := -1 }) := by
  unfold mqMoveH
  show (if _ then _ else _ : RM (Option MqAsk)) σ = _
  rw [ite_eq_left h]; rfl

theorem move_deep (h : σ.mqStands σ.hm.w.mqPlace.toNat = true) (hd : d ≤ σ.hm.w.mqPlace.toNat) : mqMoveH d a b σ = .ok (none, σ) := by
  unfold mqMoveH
  show (if _ then _ else _ : RM (Option MqAsk)) σ = _
  rw [ite_eq_right (by rw [h]; decide), ite_eq_left hd]; rfl

/-- The credit that a question brings. -/
abbrev cred (σ : RState) : BitVec 64 := σ.hm.w.mqCred + 32#64

theorem move_shut (h : σ.mqStands σ.hm.w.mqPlace.toNat = true) (hd : ¬ d ≤ σ.hm.w.mqPlace.toNat)
    (hg : σ.store.top < σ.hm.w.mqGate.toNat ∨ σ.store.cap < σ.store.top + mqRoom ∨ σ.store.lbr a ≠ 0 ∨ σ.store.lbr b ≠ 0 ∨ 2 ^ 29 < d) :
    mqMoveH d a b σ = .ok (none, setW σ { σ.hm.w with mqCred := cred σ }) := by
  unfold mqMoveH
  show (if _ then _ else _ : RM (Option MqAsk)) σ = _
  rw [ite_eq_right (by rw [h]; decide), ite_eq_right hd]
  show (if _ then _ else _ : RM (Option MqAsk)) _ = _
  rw [ite_eq_left hg]; rfl

/-- A try: what the first look says, the credit it spent, and what follows. -/
theorem move_try (h : σ.mqStands σ.hm.w.mqPlace.toNat = true) (hd : ¬ d ≤ σ.hm.w.mqPlace.toNat)
    (hg : ¬ (σ.store.top < σ.hm.w.mqGate.toNat ∨ σ.store.cap < σ.store.top + mqRoom ∨ σ.store.lbr a ≠ 0 ∨ σ.store.lbr b ≠ 0 ∨ 2 ^ 29 < d)) {n : Nat} (hn : n = min (cred σ).toNat mqMost)
    {r : MqW} (hr : r = σ.store.mqLook 0 a b n) : mqMoveH d a b σ =
      let w := { σ.hm.w with mqCred := cred σ - BitVec.ofNat 64 (n - r.left) }
      let shut := { w with mqGate := BitVec.ofNat 64 (σ.store.top + mqAgain) }
      if r.ok = false then .ok (none, setW σ shut) else if r.x = 0 then .ok (none, setW σ w) else
        match σ.mqFirst r.x with
        | none => .ok (none, setW σ shut)
        | some (p, q, x') => if (σ.store.mqLook x' a b n).ok = false then .ok (none, setW σ shut) else .ok (some ⟨p, q, r.x, x'⟩, setW σ w) := by
  subst hr hn
  unfold mqMoveH
  show (if _ then _ else _ : RM (Option MqAsk)) σ = _
  rw [ite_eq_right (by rw [h]; decide), ite_eq_right hd]
  show (if _ then _ else _ : RM (Option MqAsk)) _ = _
  rw [ite_eq_right hg]
  show (if _ then _ else _ : RM (Option MqAsk)) _ = _
  dsimp only
  show (if (σ.store.mqLook 0 a b (min (cred σ).toNat mqMost)).ok = false then _ else _ : RM (Option MqAsk)) _ = _
  by_cases h1 : (σ.store.mqLook 0 a b (min (cred σ).toNat mqMost)).ok = false
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  show (if (σ.store.mqLook 0 a b (min (cred σ).toNat mqMost)).x = 0 then _ else _ : RM (Option MqAsk)) _ = _
  by_cases h2 : (σ.store.mqLook 0 a b (min (cred σ).toNat mqMost)).x = 0
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  cases hf : σ.mqFirst (σ.store.mqLook 0 a b (min (cred σ).toNat mqMost)).x with
  | none =>
    have hf' : σ.mqFirst (σ.store.mqLook 0 a b (min (σ.hm.w.mqCred + BitVec.ofNat 64 mqNodes).toNat mqMost)).x = none := hf
    simp only [hf']; rfl
  | some w =>
    obtain ⟨p, q, x'⟩ := w
    have hf' : σ.mqFirst (σ.store.mqLook 0 a b (min (σ.hm.w.mqCred + BitVec.ofNat 64 mqNodes).toNat mqMost)).x = some (p, q, x') := hf
    simp only [hf']
    show (if (σ.store.mqLook x' a b (min (cred σ).toNat mqMost)).ok = false then _ else _ : RM (Option MqAsk)) _ = _
    by_cases h3 : (σ.store.mqLook x' a b (min (cred σ).toNat mqMost)).ok = false
    · rw [ite_eq_left h3, ite_eq_left h3]; rfl
    · rw [ite_eq_right h3, ite_eq_right h3]; rfl

end Move

end ConLecheX86.F2.Prove.F7.Moved
