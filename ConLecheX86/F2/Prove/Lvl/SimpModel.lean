-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M3k.Levels
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Lvl.LvlHit
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.SimpM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

/-! ## Binds of `RM` -/

theorem bind_ok {α β : Type} {m : RM α} {f : α → RM β} {σ σ₁ σ₂ : RState} {a : α} {b : β}
    (h₁ : m σ = .ok (a, σ₁)) (h₂ : f a σ₁ = .ok (b, σ₂)) : (m >>= f) σ = .ok (b, σ₂) := by
  show StateT.bind m f σ = _
  simp only [StateT.bind, h₁]; exact h₂

theorem bind_inv {α β : Type} {m : RM α} {f : α → RM β} {σ σ₂ : RState} {b : β}
    (h : (m >>= f) σ = .ok (b, σ₂)) : ∃ a σ₁, m σ = .ok (a, σ₁) ∧ f a σ₁ = .ok (b, σ₂) := by
  change StateT.bind m f σ = _ at h
  simp only [StateT.bind] at h
  cases hm : m σ with
  | error e => rw [hm] at h; cases h
  | ok p => obtain ⟨a, σ₁⟩ := p; rw [hm] at h; exact ⟨a, σ₁, rfl, h⟩

theorem get_bind {β : Type} (f : RState → RM β) (σ : RState) :
    StateT.bind (StateT.get : RM RState) f σ = f σ σ := rfl

/-! ## The `succ` interns after a walk -/

/-- `k` interns of `succ`, innermost first: `c`, `succ c`, `succ (succ c)`, ... -/
noncomputable def sucN : Nat → Handle → RM Handle
  | 0, c => pure c
  | k + 1, c => do
    let c' ← sucN k c
    internLHF2 (.succ c')

/-- `succ` applied `k` times. -/
def lsuccN : Nat → Level → Level
  | 0, l => l
  | k + 1, l => .succ (lsuccN k l)

theorem lsuccN_succ (k : Nat) (l : Level) : lsuccN k (.succ l) = lsuccN (k + 1) l := by
  induction k with
  | zero => rfl
  | succ k ih => show Level.succ (lsuccN k (.succ l)) = .succ (lsuccN (k + 1) l); rw [ih]

theorem sucN_zero (c : Handle) (σ : RState) : sucN 0 c σ = .ok (c, σ) := rfl

theorem sucN_tail {k : Nat} {c : Handle} {σ σ₁ σ₂ : RState} {c₁ h : Handle} (h₁ : sucN k c σ = .ok (c₁, σ₁))
    (h₂ : internLHF2 (.succ c₁) σ₁ = .ok (h, σ₂)) : sucN (k + 1) c σ = .ok (h, σ₂) :=
  bind_ok h₁ h₂

/-- The first intern first (the machine's wrap loop). -/
theorem sucN_head : ∀ {k : Nat} {c c' h : Handle} {σ σ' σ₂ : RState},
    internLHF2 (.succ c) σ = .ok (c', σ') → sucN k c' σ' = .ok (h, σ₂) → sucN (k + 1) c σ = .ok (h, σ₂)
  | 0, c, c', h, σ, σ', σ₂, h₁, h₂ => by
    have e : h = c' ∧ σ₂ = σ' := by
      simp only [sucN_zero, Except.ok.injEq, Prod.mk.injEq] at h₂; exact ⟨h₂.1.symm, h₂.2.symm⟩
    obtain ⟨rfl, rfl⟩ := e
    exact sucN_tail (sucN_zero c σ) h₁
  | k + 1, c, c', h, σ, σ', σ₂, h₁, h₂ => by
    obtain ⟨c₁, σ₁, hk, hi⟩ := bind_inv h₂
    exact sucN_tail (sucN_head h₁ hk) hi

/-- The first intern of a run of `k + 1` (the inverse of `sucN_head`). -/
theorem sucN_head_inv : ∀ {k : Nat} {c h : Handle} {σ σ₂ : RState}, sucN (k + 1) c σ = .ok (h, σ₂) →
    ∃ c' σ', internLHF2 (.succ c) σ = .ok (c', σ') ∧ sucN k c' σ' = .ok (h, σ₂)
  | 0, c, h, σ, σ₂, H => by
    obtain ⟨a, σ₁, h₁, h₂⟩ := bind_inv H
    have e : a = c ∧ σ₁ = σ := by
      simp only [sucN_zero, Except.ok.injEq, Prod.mk.injEq] at h₁; exact ⟨h₁.1.symm, h₁.2.symm⟩
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, σ₂, h₂, rfl⟩
  | k + 1, c, h, σ, σ₂, H => by
    obtain ⟨a, σ₁, h₁, h₂⟩ := bind_inv H
    obtain ⟨c', σ', hi, hs⟩ := sucN_head_inv h₁
    exact ⟨c', σ', hi, sucN_tail hs h₂⟩

/-! ## `Level.combining` (read through `rfl`) -/

theorem lcomb_zero_l (b : Level) : Level.combining .zero b = b := rfl

theorem lcomb_zero_r {a : Level} (ha : a ≠ .zero) : Level.combining a .zero = a := by
  cases a <;> first | exact absurd rfl ha | rfl

theorem lcomb_succ (a b : Level) : Level.combining (.succ a) (.succ b) = .succ (Level.combining a b) := rfl

theorem lcomb_max {a b : Level} (ha : a ≠ .zero) (hb : b ≠ .zero)
    (hs : ¬ ((∃ x, a = .succ x) ∧ (∃ y, b = .succ y))) : Level.combining a b = .max a b := by
  cases a <;> cases b <;> first
    | exact absurd rfl ha | exact absurd rfl hb | exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hs | rfl

/-! ## A level's decode from its node's view -/

theorem dec_zero {st : Store} {h : Handle} {l : Level} (hd : st.decodeL h = some l)
    (hv : st.viewL? h = some .zero) : l = .zero := by
  have hi := decodeL_inv hd
  cases l with
  | zero => rfl
  | succ _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | max _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | imax _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | param _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'

theorem dec_nz {st : Store} {h : Handle} {l : Level} {v : NodeL} (hd : st.decodeL h = some l)
    (hv : st.viewL? h = some v) (hn : v ≠ .zero) : l ≠ .zero := by
  rintro rfl
  have hi : st.viewL? h = some .zero := decodeL_inv hd
  rw [hv] at hi; cases hi; exact hn rfl

theorem dec_succ {st : Store} {h c : Handle} {l : Level} (hd : st.decodeL h = some l)
    (hv : st.viewL? h = some (.succ c)) : ∃ l', l = .succ l' ∧ c < h ∧ st.decodeL c = some l' := by
  have hi := decodeL_inv hd
  cases l with
  | zero => have hi : st.viewL? h = some .zero := hi; rw [hv] at hi; cases hi
  | succ l' =>
    obtain ⟨a, hv', ha, hda⟩ := hi
    rw [hv] at hv'; cases hv'
    exact ⟨l', rfl, ha, hda⟩
  | max _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | imax _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | param _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'

theorem dec_nsucc {st : Store} {h : Handle} {l : Level} {v : NodeL} (hd : st.decodeL h = some l)
    (hv : st.viewL? h = some v) (hn : ∀ c, v ≠ .succ c) : ∀ l', l ≠ .succ l' := by
  rintro l' rfl
  obtain ⟨a, hv', -⟩ := decodeL_inv hd
  rw [hv] at hv'; cases hv'; exact hn a rfl

/-! ## The tag byte of a level node -/

theorem tag_16 {v : NodeL} (h : BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.l v)) = 16#8) : v = .zero := by
  cases v <;> simp only [ConLecheX86.Prove.Store.tagOf] at h <;> first | rfl | exact absurd h (by decide)

theorem tag_n16 {v : NodeL} (h : (BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.l v)) == 16#8) = false) :
    v ≠ .zero := by
  rintro rfl; exact absurd h (by decide)

theorem tag_17 {v : NodeL} (h : BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.l v)) = 17#8) :
    ∃ c, v = .succ c := by
  cases v <;> simp only [ConLecheX86.Prove.Store.tagOf] at h <;> first | exact ⟨_, rfl⟩ | exact absurd h (by decide)

theorem tag_n17 {v : NodeL} (h : (BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.l v)) == 17#8) = false) :
    ∀ c, v ≠ .succ c := by
  rintro c rfl; simp only [ConLecheX86.Prove.Store.tagOf] at h; exact absurd h (by decide)

/-! ## The `succ` chain -/

/-- `u` reaches `x` by `k` `succ` views. -/
def SChain (st : Store) : Nat → Handle → Handle → Prop
  | 0, u, x => u = x
  | k + 1, u, x => ∃ c, st.viewL? u = some (.succ c) ∧ SChain st k c x

theorem SChain.snoc {st : Store} : ∀ {k : Nat} {u x y : Handle}, SChain st k u x →
    st.viewL? x = some (.succ y) → SChain st (k + 1) u y
  | 0, u, x, y, h, hv => by
    have e : u = x := h
    subst e; exact ⟨y, hv, rfl⟩
  | k + 1, u, x, y, ⟨c, hc, h⟩, hv => ⟨c, hc, SChain.snoc h hv⟩

theorem SChain.ext {st st' : Store} (hx : st.Ext st') : ∀ {k : Nat} {u x : Handle}, SChain st k u x →
    SChain st' k u x
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨c, hc, h⟩ => ⟨c, hx.viewL? hc, SChain.ext hx h⟩

/-- The decode along a chain. -/
theorem SChain.decode {st : Store} : ∀ {k : Nat} {u x : Handle} {l : Level}, SChain st k u x →
    st.decodeL u = some l → ∃ lx, st.decodeL x = some lx ∧ l = lsuccN k lx
  | 0, u, x, l, h, hd => by
    have e : u = x := h
    subst e; exact ⟨l, hd, rfl⟩
  | k + 1, u, x, l, ⟨c, hc, h⟩, hd => by
    cases l with
    | succ l' =>
      obtain ⟨c', hv, -, hd'⟩ := decodeL_inv hd
      rw [hc] at hv
      cases hv
      obtain ⟨lx, hx, rfl⟩ := SChain.decode h hd'
      exact ⟨lx, hx, rfl⟩
    | zero => have := decodeL_inv hd; rw [hc] at this; cases this
    | max a b => obtain ⟨_, _, hv, -⟩ := decodeL_inv hd; rw [hc] at hv; cases hv
    | imax a b => obtain ⟨_, _, hv, -⟩ := decodeL_inv hd; rw [hc] at hv; cases hv
    | param n => obtain ⟨_, hv, -⟩ := decodeL_inv hd; rw [hc] at hv; cases hv

/-- **The shortcut**: when the base's walk returns the base, the `k` interns of `succ` are hits that rebuild `u`'s
own chain (hash-consing: `WF.index`), the state unchanged. -/
theorem sucN_chain {σ : RState} (hwf : σ.store.WF) : ∀ {k : Nat} {u x : Handle}, SChain σ.store k u x →
    sucN k x σ = .ok (u, σ)
  | 0, u, x, h => by
    have e : u = x := h
    subst e; rfl
  | k + 1, u, x, ⟨c, hc, h⟩ => by
    have hn := node?_of_viewL hc
    have hi : σ.store.index[Node.l (.succ c)]? = some u := (hwf.index _ _).mpr hn
    exact sucN_tail (sucN_chain hwf h) (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_hit2 hi)

/-! ## `combiningLH` -/

theorem comb_zero_l {σ : RState} {la : Level} {a b : Handle} {vb : NodeL}
    (hva : σ.store.viewL? a = some .zero) (hvb : σ.store.viewL? b = some vb) :
    combiningLHF2 la a b σ = .ok (b, σ) := by
  rw [combiningLH_runF2]; simp only [hva, hvb]; rfl

theorem comb_zero_r {σ : RState} {la : Level} {a b : Handle} {va : NodeL}
    (hva : σ.store.viewL? a = some va) (hna : va ≠ .zero) (hvb : σ.store.viewL? b = some .zero) :
    combiningLHF2 la a b σ = .ok (a, σ) := by
  rw [combiningLH_runF2]; simp only [hva, hvb]
  cases va <;> first | exact absurd rfl hna | rfl

theorem comb_succ {σ σ₁ σ₂ : RState} {la : Level} {a b x y c h : Handle}
    (hva : σ.store.viewL? a = some (.succ x)) (hvb : σ.store.viewL? b = some (.succ y))
    (hc : combiningLHF2 la x y σ = .ok (c, σ₁)) (hi : internLHF2 (.succ c) σ₁ = .ok (h, σ₂)) :
    combiningLHF2 (.succ la) a b σ = .ok (h, σ₂) := by
  rw [combiningLH_runF2]; simp only [hva, hvb]
  exact bind_ok hc hi

theorem comb_max {σ : RState} {la : Level} {a b : Handle} {va vb : NodeL}
    (hva : σ.store.viewL? a = some va) (hvb : σ.store.viewL? b = some vb) (hna : va ≠ .zero)
    (hnb : vb ≠ .zero) (hns : ¬ ((∃ x, va = .succ x) ∧ (∃ y, vb = .succ y))) :
    combiningLHF2 la a b σ = internLHF2 (.max a b) σ := by
  rw [combiningLH_runF2]; simp only [hva, hvb]
  cases va <;> cases vb <;> first
    | exact absurd rfl hna | exact absurd rfl hnb
    | exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hns | rfl

theorem combLH_eq {σ : RState} {a b : Handle} {la : Level} (h : σ.store.decodeL a = some la) :
    ConLecheX86.F2.Prove.Lvl.LvlC.combLH a b σ = combiningLHF2 la a b σ := by
  unfold ConLecheX86.F2.Prove.Lvl.LvlC.combLH
  simp only [bind, get, getThe, MonadStateOf.get]
  rw [get_bind]
  simp only [h]

/-! ## `simpWalkLH` and `simpCallLH` -/

theorem walk_zero {σ : RState} {x : Handle} (hv : σ.store.viewL? x = some .zero) :
    simpWalkLHF2 .zero x σ = .ok (x, σ) := by
  rw [simpWalkLHF2]
  simp only [bind, get, getThe, MonadStateOf.get]
  rw [get_bind]
  simp only [hv]
  rfl

theorem walk_param {σ : RState} {x : Handle} {n : Name} {p : Handle} (hv : σ.store.viewL? x = some (.param p)) :
    simpWalkLHF2 (.param n) x σ = .ok (x, σ) := by
  rw [simpWalkLHF2]
  simp only [bind, get, getThe, MonadStateOf.get]
  rw [get_bind]
  simp only [hv]
  rfl

theorem walk_succ {σ σ₁ σ₂ : RState} {l : Level} {u c r h : Handle} (hv : σ.store.viewL? u = some (.succ c))
    (h₁ : simpWalkLHF2 l c σ = .ok (r, σ₁)) (h₂ : internLHF2 (.succ r) σ₁ = .ok (h, σ₂)) :
    simpWalkLHF2 (.succ l) u σ = .ok (h, σ₂) := by
  rw [simpWalkLHF2]
  simp only [bind, get, getThe, MonadStateOf.get]
  rw [get_bind]
  simp only [hv]
  exact bind_ok h₁ h₂

/-- **The peel**: the walk of the chain's top is the walk of its base, then `k` interns of `succ`. -/
theorem walk_chain {σ : RState} : ∀ {k : Nat} {u x : Handle} {lx : Level} {r h : Handle} {σ₁ σ₂ : RState},
    SChain σ.store k u x → simpWalkLHF2 lx x σ = .ok (r, σ₁) → sucN k r σ₁ = .ok (h, σ₂) →
    simpWalkLHF2 (lsuccN k lx) u σ = .ok (h, σ₂)
  | 0, u, x, lx, r, h, σ₁, σ₂, hc, hw, hs => by
    have e : u = x := hc
    subst e
    simp only [sucN_zero, Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact hw
  | k + 1, u, x, lx, r, h, σ₁, σ₂, ⟨c, hcv, hc⟩, hw, hs => by
    obtain ⟨h', σ', hk, hi⟩ := bind_inv hs
    exact walk_succ hcv (walk_chain hc hw hk) hi

theorem walk_max {σ σ₁ σ₂ σ₃ : RState} {la lb : Level} {x a b sa sb c : Handle}
    (hv : σ.store.viewL? x = some (.max a b)) (h₁ : simpCallLHF2 la a σ = .ok (sa, σ₁))
    (h₂ : simpCallLHF2 lb b σ₁ = .ok (sb, σ₂)) (h₃ : combiningLHF2 (Level.simplify la) sa sb σ₂ = .ok (c, σ₃)) :
    simpWalkLHF2 (.max la lb) x σ = .ok (c, σ₃) := by
  rw [simpWalkLHF2]
  simp only [bind, get, getThe, MonadStateOf.get]
  rw [get_bind]
  simp only [hv]
  exact bind_ok h₁ (bind_ok h₂ h₃)

/-- The tail of the `imax` arm, after both calls. -/
noncomputable def imaxTail (la lb : Level) (sa sb : Handle) : RM Handle :=
  let ls := Level.simplify la
  if ls = .zero || ls = .succ .zero then pure sb
  else
    match Level.simplify lb with
    | .zero => pure sb
    | .succ _ => combiningLHF2 ls sa sb
    | _ => internLHF2 (.imax sa sb)

theorem walk_imax {σ σ₁ σ₂ σ₃ : RState} {la lb : Level} {x a b sa sb c : Handle}
    (hv : σ.store.viewL? x = some (.imax a b)) (h₁ : simpCallLHF2 la a σ = .ok (sa, σ₁))
    (h₂ : simpCallLHF2 lb b σ₁ = .ok (sb, σ₂)) (h₃ : imaxTail la lb sa sb σ₂ = .ok (c, σ₃)) :
    simpWalkLHF2 (.imax la lb) x σ = .ok (c, σ₃) := by
  rw [simpWalkLHF2]
  simp only [bind, get, getThe, MonadStateOf.get]
  rw [get_bind]
  simp only [hv]
  exact bind_ok h₁ (bind_ok h₂ h₃)

theorem imaxTail_01 {σ : RState} {la lb : Level} {sa sb : Handle}
    (h : Level.simplify la = .zero ∨ Level.simplify la = .succ .zero) : imaxTail la lb sa sb σ = .ok (sb, σ) := by
  unfold imaxTail
  have : (decide (Level.simplify la = .zero) || decide (Level.simplify la = .succ .zero)) = true := by
    rcases h with h | h <;> simp [h]
  simp only [this, ↓reduceIte]; rfl

theorem imaxTail_n01 {la lb : Level} {sa sb : Handle}
    (h0 : Level.simplify la ≠ .zero) (h1 : Level.simplify la ≠ .succ .zero) :
    imaxTail la lb sa sb = match Level.simplify lb with
      | .zero => pure sb
      | .succ _ => combiningLHF2 (Level.simplify la) sa sb
      | _ => internLHF2 (.imax sa sb) := by
  unfold imaxTail
  have : (decide (Level.simplify la = .zero) || decide (Level.simplify la = .succ .zero)) = false := by
    simp [h0, h1]
  simp only [this, Bool.false_eq_true, ↓reduceIte]

theorem call_hit {σ : RState} {l : Level} {u r : Handle} (h : σ.lsimp.get? u = some r) :
    simpCallLHF2 l u σ = .ok (r, σ) := by
  rw [simpCallLH_runF2]; simp only [h]

theorem call_miss {σ σ₁ : RState} {l : Level} {u r : Handle} (h : σ.lsimp.get? u = none)
    (hw : simpWalkLHF2 l u σ = .ok (r, σ₁)) :
    simpCallLHF2 l u σ = .ok (r, { σ₁ with lsimp := σ₁.lsimp.put u r }) := by
  rw [simpCallLH_runF2]; simp only [h, hw]

theorem simplifyLH_eq {σ : RState} {u : Handle} {l : Level} (h : σ.store.decodeL u = some l) :
    simplifyLHF2 u σ = simpCallLHF2 l u σ := by
  unfold simplifyLHF2
  simp only [bind, get, getThe, MonadStateOf.get]
  rw [get_bind]
  simp only [h]

end ConLecheX86.F2.Prove.Lvl.SimpM
