module

public import ConLecheX86.F2.Models.Head.Falls

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

/-! ## Two runs from one state -/

/-- Where `x` answers, `y` answers in the same state. -/
def RR {α : Type} (R : α → α → RState → Prop) (x y : RM α) (σ : RState) : Prop :=
  ∀ v σ', x σ = .ok (v, σ') → ∃ v', y σ = .ok (v', σ') ∧ R v v' σ'

namespace RR

variable {α β : Type} {R : β → β → RState → Prop} {σ : RState}

theorem pure {a b : β} (h : R a b σ) : RR R (pure a) (pure b) σ := by
  intro v σ' hr
  obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
  exact ⟨b, rfl, h⟩

theorem throw {e : Stop} {y : RM β} : RR R (throw e) y σ := fun _ _ h => absurd h RM.throw_ok

/-- The same first part. -/
theorem same {x : RM α} {f g : α → RM β} (h : ∀ v σ₁, x σ = .ok (v, σ₁) → RR R (f v) (g v) σ₁) : RR R (x >>= f) (x >>= g) σ := by
  intro v σ' hr
  obtain ⟨a, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨v', h3, h4⟩ := h a σ₁ h1 v σ' h2
  exact ⟨v', RM.bind_ok.mpr ⟨a, σ₁, h1, h3⟩, h4⟩

/-- First parts whose answers are related. -/
theorem bind {Q : α → α → RState → Prop} {x y : RM α} {f g : α → RM β} (hx : RR Q x y σ)
    (h : ∀ v v' σ₁, x σ = .ok (v, σ₁) → Q v v' σ₁ → RR R (f v) (g v') σ₁) : RR R (x >>= f) (y >>= g) σ := by
  intro v σ' hr
  obtain ⟨a, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨a', h3, h4⟩ := hx a σ₁ h1
  obtain ⟨v', h5, h6⟩ := h a a' σ₁ h1 h4 v σ' h2
  exact ⟨v', RM.bind_ok.mpr ⟨a', σ₁, h3, h5⟩, h6⟩

theorem ite {c : Prop} [Decidable c] {a b a' b' : RM β} (h1 : c → RR R a a' σ) (h2 : ¬ c → RR R b b' σ) : RR R (if c then a else b) (if c then a' else b') σ := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h, ite_eq_right h]; exact h2 h

/-- Tests with one value. -/
theorem ite' {c c' : Prop} [Decidable c] [Decidable c'] {a b a' b' : RM β} (hc : c ↔ c') (h1 : c → RR R a a' σ) (h2 : ¬ c → RR R b b' σ) :
    RR R (if c then a else b) (if c' then a' else b') σ := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]; exact h1 h
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.mpr h'))]; exact h2 h

theorem mono {R' : β → β → RState → Prop} {x y : RM β} (h : RR R x y σ) (hR : ∀ v v' σ', x σ = .ok (v, σ') → R v v' σ' → R' v v' σ') : RR R' x y σ := by
  intro v σ' hr
  obtain ⟨v', h1, h2⟩ := h v σ' hr
  exact ⟨v', h1, hR v v' σ' hr h2⟩

theorem refl {x : RM β} (h : ∀ v σ', x σ = .ok (v, σ') → R v v σ') : RR R x x σ := fun v σ' hr => ⟨v, hr, h v σ' hr⟩

end RR

/-! ## The words after a write, in two areas at once -/

namespace Area

def rix (o k : Nat) : Nat := (o - recLo) / 4 + k

theorem r_setR_ne {A : Area} {o k v o' k' : Nat} (h : rix o k ≠ rix o' k') : (A.setR o k v).r o' k' = A.r o' k' := by
  simp only [r, setR, getD_set_u32]
  rw [ite_eq_right (fun h' => h h'.1)]

theorem r_setR_eq {A : Area} {o k v : Nat} (hl : rix o k < A.rc.length) : (A.setR o k v).r o k = v % 2 ^ 32 := by
  simp only [r, setR, getD_set_u32]
  rw [ite_eq_left ⟨trivial, hl⟩, BitVec.toNat_ofNat]

theorem r_setR_both {A₁ A₂ : Area} (hl : A₂.rc.length = A₁.rc.length) {o k v o' k' : Nat} (h : A₂.r o' k' = A₁.r o' k') :
    (A₂.setR o k v).r o' k' = (A₁.setR o k v).r o' k' := by
  simp only [r, setR, getD_set_u32, hl] at h ⊢
  split
  · rfl
  · exact h

theorem rix_ne {o o' k k' : Nat} (h1 : recLo ≤ o) (h2 : o % 16 = 0) (h3 : recLo ≤ o') (h4 : o' % 16 = 0) (h5 : o ≠ o') (hk : k < 4) (hk' : k' < 4) : rix o k ≠ rix o' k' := by
  unfold rix; simp only [recLo] at h1 h3 ⊢; omega

theorem rix_ne' {o k k' : Nat} (h : k ≠ k') : rix o k ≠ rix o k' := by unfold rix; omega

theorem Wf.rix_lt {A : Area} (hw : A.Wf) {o k : Nat} (h : o ≤ recHi) (hk : k < 4) : rix o k < A.rc.length := by
  rw [hw.rc]; unfold rix; simp only [recHi, recLo] at h ⊢; omega

/-- The four words at the next place, whatever they are. -/
def rec4 (A : Area) (a b c d : Nat) : Area := { (((A.setR A.nx 0 a).setR A.nx 1 b).setR A.nx 2 c).setR A.nx 3 d with nx := A.nx + 16 }

theorem newRec_eq (A : Area) (t e L : Nat) : A.newRec t e L = A.rec4 t (off e) 0 L := rfl
theorem newFrame_eq (A : Area) (mode K a sb : Nat) : A.newFrame mode K a sb = A.rec4 mode K (off a) (off sb) := rfl

theorem rec4_hp (A : Area) (a b c d : Nat) : (A.rec4 a b c d).hp = A.hp := rfl

theorem Wf.rec4 {A : Area} (hw : A.Wf) (hr : A.room = true) (a b c d : Nat) : (A.rec4 a b c d).Wf := by
  have h : A.nx ≤ recHi := by simpa [room] using hr
  have h1 := hw.rc; have h2 := hw.lo; have h3 := hw.al
  exact ⟨hw.hp, by show ((((A.rc.set _ _).set _ _).set _ _).set _ _).length = _; simp only [List.length_set]; exact h1, by show recLo ≤ A.nx + 16; omega, by show A.nx + 16 ≤ recHi + 16; omega,
    by show (A.nx + 16) % 16 = 0; omega⟩

theorem rec4_old {A : Area} (hw : A.Wf) {a b c d o k : Nat} (ho : A.Made o) (hk : k < 4) : (A.rec4 a b c d).r o k = A.r o k := by
  have hne : A.nx ≠ o := by have := ho.hi; omega
  show ((((A.setR A.nx 0 a).setR A.nx 1 b).setR A.nx 2 c).setR A.nx 3 d).r o k = _
  rw [r_setR_ne (rix_ne hw.lo hw.al ho.lo ho.al hne (by omega) hk), r_setR_ne (rix_ne hw.lo hw.al ho.lo ho.al hne (by omega) hk),
    r_setR_ne (rix_ne hw.lo hw.al ho.lo ho.al hne (by omega) hk), r_setR_ne (rix_ne hw.lo hw.al ho.lo ho.al hne (by omega) hk)]

theorem rec4_new {A : Area} (hw : A.Wf) (hr : A.room = true) (a b c d : Nat) : (A.rec4 a b c d).r A.nx 0 = a % 2 ^ 32 ∧ (A.rec4 a b c d).r A.nx 1 = b % 2 ^ 32 ∧
    (A.rec4 a b c d).r A.nx 2 = c % 2 ^ 32 ∧ (A.rec4 a b c d).r A.nx 3 = d % 2 ^ 32 := by
  have h : A.nx ≤ recHi := by simpa [room] using hr
  have hl : ∀ k, k < 4 → rix A.nx k < A.rc.length := fun k hk => hw.rix_lt h hk
  have e : ∀ k, (A.rec4 a b c d).r A.nx k = ((((A.setR A.nx 0 a).setR A.nx 1 b).setR A.nx 2 c).setR A.nx 3 d).r A.nx k := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
  · rw [r_setR_ne (rix_ne' (by omega)), r_setR_ne (rix_ne' (by omega)), r_setR_ne (rix_ne' (by omega)), r_setR_eq (hl 0 (by omega))]
  · rw [r_setR_ne (rix_ne' (by omega)), r_setR_ne (rix_ne' (by omega)), r_setR_eq (by simp only [setR, List.length_set]; exact hl 1 (by omega))]
  · rw [r_setR_ne (rix_ne' (by omega)), r_setR_eq (by simp only [setR, List.length_set]; exact hl 2 (by omega))]
  · rw [r_setR_eq (by simp only [setR, List.length_set]; exact hl 3 (by omega))]

theorem made_rec4 {A : Area} (hw : A.Wf) {a b c d o : Nat} (h : (A.rec4 a b c d).Made o) : A.Made o ∨ o = A.nx := by
  have h1 := h.lo; have h2 := h.al
  have h3 : o + 16 ≤ A.nx + 16 := h.hi
  have h4 := hw.al
  by_cases e : o = A.nx
  · exact .inr e
  · exact .inl ⟨h1, by omega, h2⟩

theorem Made.rec4 {A : Area} {a b c d o : Nat} (h : A.Made o) : (A.rec4 a b c d).Made o := ⟨h.lo, by have := h.hi; show o + 16 ≤ A.nx + 16; omega, h.al⟩
theorem made_rec4_nx {A : Area} (hw : A.Wf) (a b c d : Nat) : (A.rec4 a b c d).Made A.nx := ⟨hw.lo, Nat.le_refl _, hw.al⟩

end Area

/-! ## The relation -/

/-- The slots of the variables of `t` under the top `e` are in `E`. -/
def Cov (st : Store) (E : Nat → Prop) (t : Handle) (e : Nat) : Prop := ∀ j, j < st.lbr t → E (e - 1 - j)

/-- **Two areas that a run cannot tell apart.** -/
structure Sim (st : Store) (E O : Nat → Prop) (A₁ A₂ : Area) : Prop where
  wf₁ : A₁.Wf
  wf₂ : A₂.Wf
  nx : A₂.nx = A₁.nx
  made : ∀ {o k}, A₁.Made o → k < 4 → A₂.r o k = A₁.r o k
  slot : ∀ {i}, E i → i < Area.nSlots ∧ A₂.h i = A₁.h i ∧ (A₁.h i = 0 → A₂.p i = A₁.p i ∧ O (A₁.p i))
  place : ∀ {o}, O o → A₁.Made o ∧ (st.decodeE (A₁.rt o)).isSome ∧ Cov st E (A₁.rt o) (Area.ix (A₁.rtop o))

theorem Cov.mono {st : Store} {E E' : Nat → Prop} {t : Handle} {e : Nat} (h : Cov st E t e) (hE : ∀ i, E i → E' i) : Cov st E' t e := fun j hj => hE _ (h j hj)

theorem Cov.ext {st st' : Store} {E : Nat → Prop} {t : Handle} {e : Nat} (h : Cov st E t e) (hx : st.Ext st') (hd : (st.decodeE t).isSome) : Cov st' E t e := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hd
  intro j hj
  rw [lbr_ext hx hT] at hj
  exact h j hj

theorem isSome_ext {st st' : Store} {t : Handle} (hx : st.Ext st') (hd : (st.decodeE t).isSome) : (st'.decodeE t).isSome := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeE_ext hx hT]; rfl

namespace Sim

variable {st st' : Store} {E O : Nat → Prop} {A₁ A₂ : Area}

theorem ext (h : Sim st E O A₁ A₂) (hx : st.Ext st') : Sim st' E O A₁ A₂ :=
  { h with place := fun ho => ⟨(h.place ho).1, isSome_ext hx (h.place ho).2.1, (h.place ho).2.2.ext hx (h.place ho).2.1⟩ }

theorem room (h : Sim st E O A₁ A₂) : A₂.room = A₁.room := by simp only [Area.room, h.nx]

theorem rcLen (h : Sim st E O A₁ A₂) : A₂.rc.length = A₁.rc.length := h.wf₂.rc.trans h.wf₁.rc.symm

/-- No slot and no record named: what a round starts with. -/
theorem start {A₁ A₂ : Area} (h1 : A₁.hp.length = 2048) (h2 : A₁.rc.length = 4140) (h3 : A₂.hp.length = 2048) (h4 : A₂.rc.length = 4140) :
    Sim st (fun _ => False) (fun _ => False) { A₁ with nx := Area.recLo } { A₂ with nx := Area.recLo } where
  wf₁ := ⟨h1, h2, Nat.le_refl _, by show Area.recLo ≤ _; decide, by show Area.recLo % 16 = 0; decide⟩
  wf₂ := ⟨h3, h4, Nat.le_refl _, by show Area.recLo ≤ _; decide, by show Area.recLo % 16 = 0; decide⟩
  nx := rfl
  made := fun h => by have h1 := h.lo; have h2 : _ + 16 ≤ Area.recLo := h.hi; omega
  slot := fun h => h.elim
  place := fun h => h.elim

/-- **A handle into a slot.** -/
theorem setH (h : Sim st E O A₁ A₂) {k v : Nat} (hk : k < Area.nSlots) (h0 : v ≠ 0) (hv : v < 2 ^ 32) :
    Sim st (fun i => E i ∨ i = k) O (A₁.setH k v) (A₂.setH k v) where
  wf₁ := h.wf₁.setH _ _
  wf₂ := h.wf₂.setH _ _
  nx := h.nx
  made := fun ho hk => h.made ⟨ho.lo, ho.hi, ho.al⟩ hk
  slot := fun {i} hi => by
    rw [Area.h_setH h.wf₁ hk hv, Area.h_setH h.wf₂ hk hv, Area.p_setH hk, Area.p_setH hk]
    by_cases e : k = i
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]; exact ⟨hk, rfl, fun h => absurd h h0⟩
    · rw [ite_eq_right e, ite_eq_right e]
      exact h.slot (hi.resolve_right fun h => e h.symm)
  place := fun ho => ⟨⟨(h.place ho).1.lo, (h.place ho).1.hi, (h.place ho).1.al⟩, (h.place ho).2.1, (h.place ho).2.2.mono fun _ => .inl⟩

/-- **A slot's two words into another one.** -/
theorem copy (h : Sim st E O A₁ A₂) {k j : Nat} (hk : k < Area.nSlots) (hj : E j) : Sim st (fun i => E i ∨ i = k) O (A₁.copy k j) (A₂.copy k j) where
  wf₁ := (h.wf₁.setH _ _).setP _ _
  wf₂ := (h.wf₂.setH _ _).setP _ _
  nx := h.nx
  made := fun ho hk => h.made ⟨ho.lo, ho.hi, ho.al⟩ hk
  slot := fun {i} hi => by
    have hin : i < Area.nSlots := by rcases hi with hi | rfl; · exact (h.slot hi).1
                                     exact hk
    have e : ∀ {A : Area}, A.Wf → (A.copy k j).h i = (if k = i then A.h j else A.h i) ∧ (A.copy k j).p i = (if k = i then A.p j else A.p i) := by
      intro A hw
      have h1 : A.h j < 2 ^ 32 := (A.hp.getD j 0#32).isLt
      have h2 : A.p j < 2 ^ 32 := (A.hp.getD (Area.nSlots + j) 0#32).isLt
      unfold Area.copy
      exact ⟨by rw [Area.h_setP hin, Area.h_setH hw hk h1], by rw [Area.p_setP (hw.setH _ _) hk h2, Area.p_setH hk]⟩
    rw [(e h.wf₁).1, (e h.wf₁).2, (e h.wf₂).1, (e h.wf₂).2]
    by_cases e : k = i
    · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e, ite_eq_left e]; exact ⟨hin, (h.slot hj).2⟩
    · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e, ite_eq_right e]; exact h.slot (hi.resolve_right fun h => e h.symm)
  place := fun ho => ⟨⟨(h.place ho).1.lo, (h.place ho).1.hi, (h.place ho).1.al⟩, (h.place ho).2.1, (h.place ho).2.2.mono fun _ => .inl⟩

/-- **A slot that waits for a new record.** -/
theorem push (h : Sim st E O A₁ A₂) (hr : A₁.room = true) {k t e L : Nat} (hk : k < Area.nSlots) (hd : (st.decodeE t).isSome) (ht : t < 2 ^ 32)
    (he : Area.off e < 2 ^ 32) (hc : Cov st E t e) :
    Sim st (fun i => E i ∨ i = k) (fun o => O o ∨ o = A₁.nx) ((A₁.newRec t e L).setRec k A₁.nx) ((A₂.newRec t e L).setRec k A₂.nx) := by
  have hr₂ : A₂.room = true := h.room.trans hr
  rw [Area.newRec_eq, Area.newRec_eq, h.nx]
  have w₁ := h.wf₁.rec4 hr t (Area.off e) 0 L
  have w₂ := h.wf₂.rec4 hr₂ t (Area.off e) 0 L
  have n₁ := Area.rec4_new h.wf₁ hr t (Area.off e) 0 L
  have n₂ := Area.rec4_new h.wf₂ hr₂ t (Area.off e) 0 L
  rw [h.nx] at n₂
  have hnx : A₁.nx < 2 ^ 32 := by have := h.wf₁.hi; simp only [Area.recHi] at this; omega
  refine ⟨(w₁.setH _ _).setP _ _, (w₂.setH _ _).setP _ _, congrArg (· + 16) h.nx, fun {o k'} ho hk' => ?_, fun {i} hi => ?_, fun {o} ho => ?_⟩
  · show (A₂.rec4 _ _ _ _).r o k' = (A₁.rec4 _ _ _ _).r o k'
    rcases Area.made_rec4 (a := t) (b := Area.off e) (c := 0) (d := L) h.wf₁ (o := o) ⟨ho.lo, ho.hi, ho.al⟩ with ho | rfl
    · rw [Area.rec4_old h.wf₁ ho hk', Area.rec4_old h.wf₂ ⟨ho.lo, by rw [h.nx]; exact ho.hi, ho.al⟩ hk']; exact h.made ho hk'
    · rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [n₁.1, n₂.1]
      · rw [n₁.2.1, n₂.2.1]
      · rw [n₁.2.2.1, n₂.2.2.1]
      · rw [n₁.2.2.2, n₂.2.2.2]
  · have hin : i < Area.nSlots := by rcases hi with hi | rfl; · exact (h.slot hi).1
                                     exact hk
    have e : ∀ {A : Area}, A.Wf → (A.setRec k A₁.nx).h i = (if k = i then 0 else A.h i) ∧ (A.setRec k A₁.nx).p i = (if k = i then A₁.nx else A.p i) := by
      intro A hw
      unfold Area.setRec
      exact ⟨by rw [Area.h_setP hin, Area.h_setH hw hk (by omega)], by rw [Area.p_setP (hw.setH _ _) hk hnx, Area.p_setH hk]⟩
    rw [(e w₁).1, (e w₁).2, (e w₂).1, (e w₂).2]
    by_cases e : k = i
    · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e, ite_eq_left e]; exact ⟨hin, rfl, fun _ => ⟨rfl, .inr rfl⟩⟩
    · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e, ite_eq_right e]
      obtain ⟨-, g1, g2⟩ := h.slot (hi.resolve_right fun h => e h.symm)
      exact ⟨hin, g1, fun g => ⟨(g2 g).1, .inl (g2 g).2⟩⟩
  · rcases ho with ho | rfl
    · obtain ⟨g1, g2, g3⟩ := h.place ho
      have e0 : ((A₁.rec4 t (Area.off e) 0 L).setRec k A₁.nx).rt o = A₁.rt o := Area.rec4_old h.wf₁ g1 (by omega)
      have e1 : ((A₁.rec4 t (Area.off e) 0 L).setRec k A₁.nx).rtop o = A₁.rtop o := Area.rec4_old h.wf₁ g1 (by omega)
      have g1' := g1.rec4 (a := t) (b := Area.off e) (c := 0) (d := L)
      rw [e0, e1]
      exact ⟨⟨g1'.lo, g1'.hi, g1'.al⟩, g2, g3.mono fun _ => .inl⟩
    · have e0 : ((A₁.rec4 t (Area.off e) 0 L).setRec k A₁.nx).rt A₁.nx = t := n₁.1.trans (Nat.mod_eq_of_lt ht)
      have e1 : ((A₁.rec4 t (Area.off e) 0 L).setRec k A₁.nx).rtop A₁.nx = Area.off e := n₁.2.1.trans (Nat.mod_eq_of_lt he)
      have g1' := Area.made_rec4_nx h.wf₁ t (Area.off e) 0 L
      rw [e0, e1, Area.ix_off]
      exact ⟨⟨g1'.lo, g1'.hi, g1'.al⟩, hd, hc.mono fun _ => .inl⟩

/-- **A frame's record.** -/
theorem frame (h : Sim st E O A₁ A₂) (hr : A₁.room = true) (mode K a sb : Nat) : Sim st E O (A₁.newFrame mode K a sb) (A₂.newFrame mode K a sb) := by
  have hr₂ : A₂.room = true := h.room.trans hr
  rw [Area.newFrame_eq, Area.newFrame_eq]
  have n₁ := Area.rec4_new h.wf₁ hr mode K (Area.off a) (Area.off sb)
  have n₂ := Area.rec4_new h.wf₂ hr₂ mode K (Area.off a) (Area.off sb)
  rw [h.nx] at n₂
  refine ⟨h.wf₁.rec4 hr _ _ _ _, h.wf₂.rec4 hr₂ _ _ _ _, congrArg (· + 16) h.nx, fun {o k'} ho hk' => ?_, fun hi => h.slot hi, fun {o} ho => ?_⟩
  · rcases Area.made_rec4 h.wf₁ ho with ho | rfl
    · rw [Area.rec4_old h.wf₁ ho hk', Area.rec4_old h.wf₂ ⟨ho.lo, by rw [h.nx]; exact ho.hi, ho.al⟩ hk']; exact h.made ho hk'
    · rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [n₁.1, n₂.1]
      · rw [n₁.2.1, n₂.2.1]
      · rw [n₁.2.2.1, n₂.2.2.1]
      · rw [n₁.2.2.2, n₂.2.2.2]
  · obtain ⟨g1, g2, g3⟩ := h.place ho
    have e0 : (A₁.rec4 mode K (Area.off a) (Area.off sb)).rt o = A₁.rt o := Area.rec4_old h.wf₁ g1 (by omega)
    have e1 : (A₁.rec4 mode K (Area.off a) (Area.off sb)).rtop o = A₁.rtop o := Area.rec4_old h.wf₁ g1 (by omega)
    rw [e0, e1]
    exact ⟨g1.rec4, g2, g3⟩

theorem setRh (h : Sim st E O A₁ A₂) {o v : Nat} (hm : A₁.Made o) : Sim st E O (A₁.setR o 2 v) (A₂.setR o 2 v) where
  wf₁ := h.wf₁.setR _ _ _
  wf₂ := h.wf₂.setR _ _ _
  nx := h.nx
  made := fun ho hk => Area.r_setR_both h.rcLen (h.made ⟨ho.lo, ho.hi, ho.al⟩ hk)
  slot := fun hi => h.slot hi
  place := fun {o'} ho => by
    obtain ⟨g1, g2, g3⟩ := h.place ho
    have hne : ∀ k, k < 2 → Area.rix o 2 ≠ Area.rix o' k := fun k hk => by
      by_cases e : o = o'
      · subst e; exact Area.rix_ne' (by omega)
      · exact Area.rix_ne hm.lo hm.al g1.lo g1.al e (by omega) (by omega)
    have e0 : (A₁.setR o 2 v).rt o' = A₁.rt o' := Area.r_setR_ne (hne 0 (by omega))
    have e1 : (A₁.setR o 2 v).rtop o' = A₁.rtop o' := Area.r_setR_ne (hne 1 (by omega))
    rw [e0, e1]
    exact ⟨⟨g1.lo, g1.hi, g1.al⟩, g2, g3⟩

/-- **A record gets its levels**: another term, with no more variables, and no levels to come. -/
theorem setLv (h : Sim st E O A₁ A₂) {o v : Nat} (ho : O o) (hv : v < 2 ^ 32) (hd : (st.decodeE v).isSome) (hl : st.lbr v ≤ st.lbr (A₁.rt o)) :
    Sim st E O ((A₁.setR o 0 v).setR o 3 0) ((A₂.setR o 0 v).setR o 3 0) where
  wf₁ := (h.wf₁.setR _ _ _).setR _ _ _
  wf₂ := (h.wf₂.setR _ _ _).setR _ _ _
  nx := h.nx
  made := fun ho hk => Area.r_setR_both (by simp only [Area.setR, List.length_set]; exact h.rcLen)
    (Area.r_setR_both h.rcLen (h.made ⟨ho.lo, ho.hi, ho.al⟩ hk))
  slot := fun hi => h.slot hi
  place := fun {o'} ho' => by
    have hm := (h.place ho).1
    obtain ⟨g1, g2, g3⟩ := h.place ho'
    have hle : o ≤ Area.recHi := by have := hm.hi; have := h.wf₁.hi; omega
    have e1 : ((A₁.setR o 0 v).setR o 3 0).rtop o' = A₁.rtop o' := by
      show ((A₁.setR o 0 v).setR o 3 0).r o' 1 = _
      by_cases e : o = o'
      · subst e; rw [Area.r_setR_ne (Area.rix_ne' (by omega)), Area.r_setR_ne (Area.rix_ne' (by omega))]; rfl
      · rw [Area.r_setR_ne (Area.rix_ne hm.lo hm.al g1.lo g1.al e (by omega) (by omega)), Area.r_setR_ne (Area.rix_ne hm.lo hm.al g1.lo g1.al e (by omega) (by omega))]; rfl
    rw [e1]
    by_cases e : o = o'
    · subst e
      have e0 : ((A₁.setR o 0 v).setR o 3 0).rt o = v := by
        show ((A₁.setR o 0 v).setR o 3 0).r o 0 = _
        rw [Area.r_setR_ne (Area.rix_ne' (by omega)), Area.r_setR_eq (h.wf₁.rix_lt hle (by omega)), Nat.mod_eq_of_lt hv]
      rw [e0]
      exact ⟨⟨g1.lo, g1.hi, g1.al⟩, hd, fun j hj => g3 j (Nat.lt_of_lt_of_le hj hl)⟩
    · have e0 : ((A₁.setR o 0 v).setR o 3 0).rt o' = A₁.rt o' := by
        show ((A₁.setR o 0 v).setR o 3 0).r o' 0 = _
        rw [Area.r_setR_ne (Area.rix_ne hm.lo hm.al g1.lo g1.al e (by omega) (by omega)), Area.r_setR_ne (Area.rix_ne hm.lo hm.al g1.lo g1.al e (by omega) (by omega))]; rfl
      rw [e0]
      exact ⟨⟨g1.lo, g1.hi, g1.al⟩, g2, g3⟩

/-- The set of the slots may be written otherwise. -/
theorem congr {E' : Nat → Prop} (h : Sim st E O A₁ A₂) (hE : ∀ i, E i ↔ E' i) : Sim st E' O A₁ A₂ := by
  have : E = E' := funext fun i => propext (hE i)
  exact this ▸ h

/-- A slot of the set built. -/
theorem setH' (h : Sim st E O A₁ A₂) {k v : Nat} (hk : E k) (h0 : v ≠ 0) (hv : v < 2 ^ 32) : Sim st E O (A₁.setH k v) (A₂.setH k v) :=
  (h.setH (h.slot hk).1 h0 hv).congr fun _ => ⟨fun h => h.elim id fun e => e ▸ hk, .inl⟩

/-- **A block of slots, downwards**: the source in the set. -/
theorem copyDown : ∀ (n : Nat) {E : Nat → Prop} {A₁ A₂ : Area} {i j : Nat}, Sim st E O A₁ A₂ → n ≤ i → i ≤ Area.nSlots → (∀ m, m < n → E (j - 1 - m)) →
    Sim st (fun k => E k ∨ (i - n ≤ k ∧ k < i)) O (A₁.copyDown i j n) (A₂.copyDown i j n)
  | 0, E, A₁, A₂, i, j, h, _, _, _ => h.congr fun k => ⟨.inl, fun h => h.elim id fun h => by omega⟩
  | n + 1, E, A₁, A₂, i, j, h, hi, hin, hj => by
    have h1 := h.copy (k := i - 1) (j := j - 1) (by omega) (hj 0 (by omega))
    have h2 := copyDown n (i := i - 1) (j := j - 1) h1 (by omega) (by omega) (fun m hm => .inl (by
      have := hj (m + 1) (by omega); rw [show j - 1 - 1 - m = j - 1 - (m + 1) by omega]; exact this))
    exact h2.congr fun k => by
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (by omega)
        · exact .inr (by omega)
      · rintro (h | h)
        · exact .inl (.inl h)
        · by_cases e : k = i - 1
          · exact .inl (.inr e)
          · exact .inr (by omega)

/-- **A block of slots, upwards.** -/
theorem copyUp : ∀ (n : Nat) {E : Nat → Prop} {A₁ A₂ : Area} {i j : Nat}, Sim st E O A₁ A₂ → i + n ≤ Area.nSlots → (∀ m, m < n → E (j + m)) →
    Sim st (fun k => E k ∨ (i ≤ k ∧ k < i + n)) O (A₁.copyUp i j n) (A₂.copyUp i j n)
  | 0, E, A₁, A₂, i, j, h, _, _ => h.congr fun k => ⟨.inl, fun h => h.elim id fun h => by omega⟩
  | n + 1, E, A₁, A₂, i, j, h, hi, hj => by
    have h1 := h.copy (k := i) (j := j) (by omega) (hj 0 (by omega))
    have h2 := copyUp n (i := i + 1) (j := j + 1) h1 (by omega) (fun m hm => .inl (by
      have := hj (m + 1) (by omega); rw [show j + 1 + m = j + (m + 1) by omega]; exact this))
    exact h2.congr fun k => by
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (by omega)
        · exact .inr (by omega)
      · rintro (h | h)
        · exact .inl (.inl h)
        · by_cases e : k = i
          · exact .inl (.inr e)
          · exact .inr (by omega)

/-- **Handles written downwards.** -/
theorem fillDown : ∀ (xs : List Handle) {E : Nat → Prop} {A₁ A₂ : Area} {i : Nat}, Sim st E O A₁ A₂ → xs.length ≤ i → i ≤ Area.nSlots →
    (∀ x ∈ xs, x ≠ 0 ∧ x < 2 ^ 32) → Sim st (fun k => E k ∨ (i - xs.length ≤ k ∧ k < i)) O (A₁.fillDown i xs) (A₂.fillDown i xs)
  | [], E, A₁, A₂, i, h, _, _, _ => h.congr fun k => ⟨.inl, fun h => h.elim id fun h => by simp only [List.length_nil] at h; omega⟩
  | x :: xs, E, A₁, A₂, i, h, hi, hin, hx => by
    simp only [List.length_cons] at hi ⊢
    have h1 := h.setH (k := i - 1) (by omega) (hx x (List.mem_cons_self ..)).1 (hx x (List.mem_cons_self ..)).2
    have h2 := fillDown xs (i := i - 1) h1 (by omega) (by omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    exact h2.congr fun k => by
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (by omega)
        · exact .inr (by omega)
      · rintro (h | h)
        · exact .inl (.inl h)
        · by_cases e : k = i - 1
          · exact .inl (.inr e)
          · exact .inr (by omega)

theorem hEq (h : Sim st E O A₁ A₂) {i : Nat} (hi : E i) : A₂.h i = A₁.h i := (h.slot hi).2.1
theorem pEq (h : Sim st E O A₁ A₂) {i : Nat} (hi : E i) (h0 : A₁.h i = 0) : A₂.p i = A₁.p i := ((h.slot hi).2.2 h0).1
theorem recEq (h : Sim st E O A₁ A₂) {o : Nat} (ho : O o) : A₂.rt o = A₁.rt o ∧ A₂.rtop o = A₁.rtop o ∧ A₂.rh o = A₁.rh o ∧ A₂.rl o = A₁.rl o :=
  have hm := (h.place ho).1
  ⟨h.made hm (by omega), h.made hm (by omega), h.made hm (by omega), h.made hm (by omega)⟩

end Sim

end ConLecheX86.Link.Head
