module

public import ConLecheX86.F2.Models.Head.Safe
public import ConLecheX86.F2.Models.Head.AskOut
public import ConLecheX86.M3b.Runs
public import ConLecheX86.M1.LinkHdr

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

/-! ## The measure -/

/-- The greatest of `f 0 .. f (n - 1)`; `0` for none. -/
def maxTo (f : Nat → Nat) (n : Nat) : Nat := (List.range n).foldl (fun m j => max m (f j)) 0

theorem maxTo_succ (f : Nat → Nat) (n : Nat) : maxTo f (n + 1) = max (maxTo f n) (f n) := by
  simp only [maxTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem maxTo_le {f : Nat → Nat} {n B : Nat} (h : ∀ j, j < n → f j ≤ B) : maxTo f n ≤ B := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [maxTo_succ]
    exact Nat.max_le.mpr ⟨ih (fun j hj => h j (by omega)), h n (by omega)⟩

theorem le_maxTo {f : Nat → Nat} {n j : Nat} (h : j < n) : f j ≤ maxTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxTo_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

/-- What a slot counts: a record two more than its place, a handle one. -/
def slotHi (A : Area) (i : Nat) : Nat := if A.h i = 0 then A.p i + 2 else 1

/-- **The places that the head's variables name**: two more than the highest one; one, if every variable's slot holds a handle; `0`, if there is none. -/
def placeHi' (st : Store) (s : MS) : Nat := maxTo (fun j => slotHi s.A (s.e - 1 - j)) (st.lbr s.t)

/-- The steps and unfoldings left; the frame; the arguments. -/
def Lab.cu (l : Lab) (s : MS) : Nat := match l with | .round | .old | .again | .ret _ => 0 | _ => s.c + s.u
def Lab.md (l : Lab) (s : MS) : Nat := match l with | .round | .old | .again | .ret _ => 0 | _ => s.mode
def Lab.xs (l : Lab) (s : MS) : Nat := match l with | .disp | .ldisp => s.a | .stopT | .handT => s.sb - s.a | _ => 0
def Lab.hi (l : Lab) (st : Store) (s : MS) : Nat := match l with | .disp | .ldisp => placeHi' st s | _ => 0

def wmMeas' (st : Store) (φ : Nat) (l : Lab) (s : MS) : Nat :=
  ((((φ * 2 ^ 16 + l.cu s) * 2 ^ 40 + l.md s) * 2 ^ 4 + l.grp) * 2 ^ 12 + l.xs s) * 2 ^ 40 * 2 ^ 4 + l.hi st s * 2 ^ 4 + 2 * l.sub

/-- What falls, in its order. -/
def Falls (st : Store) (l : Lab) (s : MS) (st' : Store) (l' : Lab) (s' : MS) : Prop :=
  l'.cu s' < l.cu s ∨ (l'.cu s' ≤ l.cu s ∧ (l'.md s' < l.md s ∨ (l'.md s' ≤ l.md s ∧ (l'.grp < l.grp ∨ (l'.grp ≤ l.grp ∧
    (l'.xs s' < l.xs s ∨ (l'.xs s' ≤ l.xs s ∧ (l'.hi st' s' < l.hi st s ∨ (l'.hi st' s' ≤ l.hi st s ∧ l'.sub < l.sub)))))))))

/-- The words are numbers of 32 bits. -/
theorem Area.p_lt_falls (A : Area) (i : Nat) : A.p i < 2 ^ 32 := (A.hp.getD (nSlots + i) 0#32).isLt
theorem Area.r_lt (A : Area) (o k : Nat) : A.r o k < 2 ^ 32 := (A.rc.getD ((o - recLo) / 4 + k) 0#32).isLt

theorem hi_lt (l : Lab) (st : Store) (s : MS) : l.hi st s < 2 ^ 40 := by
  have h : placeHi' st s ≤ 2 ^ 32 + 1 := maxTo_le fun j _ => by
    have := s.A.p_lt_falls (s.e - 1 - j)
    show slotHi _ _ ≤ _
    unfold slotHi; split <;> omega
  unfold Lab.hi; split <;> omega

theorem sub_le (l : Lab) : l.sub ≤ 3 := by unfold Lab.sub; split <;> omega
theorem grp_le (l : Lab) : l.grp ≤ 6 := by unfold Lab.grp; split <;> omega

/-- A frame's place is below the next place. -/
theorem FrR.mode_lt {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (hA : A.Wf) (h : FrR fe st A b mode) : mode < 2 ^ 40 := by
  cases h with
  | none h => omega
  | frame _ hm => have := hm.hi; have := hA.hi; simp only [Area.recHi] at this; omega

/-- **The measure falls** where one of its parts does, in their order, to a state that is `Safe`. -/
theorem meas_of_falls {P : WmP} {st st' : Store} {l l' : Lab} {s s' : MS} {φ φ' : Nat} (hs : Safe P st' l' s') (hφ : φ' ≤ φ) (h : φ' < φ ∨ Falls st l s st' l' s') :
    wmMeas' st' φ' l' s' + 1 < wmMeas' st φ l s := by
  have h1 : l'.cu s' ≤ 8192 := by have := hs.c; have := hs.u; unfold Lab.cu; split <;> omega
  have h2 : l'.md s' < 2 ^ 40 := by have := hs.fr.mode_lt hs.wf; unfold Lab.md; split <;> omega
  have h3 : l'.xs s' ≤ 1024 := by have := hs.a; have := hs.sb; simp only [Area.nSlots] at this; unfold Lab.xs; split <;> omega
  have h4 := hi_lt l' st' s'
  have h5 := sub_le l'
  have h6 := grp_le l'
  unfold wmMeas'
  unfold Falls at h
  generalize l'.cu s' = a1 at *; generalize l'.md s' = a2 at *; generalize l'.xs s' = a3 at *; generalize l'.hi st' s' = a4 at *
  generalize l'.sub = a5 at *; generalize l'.grp = a6 at *
  generalize l.cu s = b1 at *; generalize l.md s = b2 at *; generalize l.xs s = b3 at *; generalize l.hi st s = b4 at *
  generalize l.sub = b5 at *; generalize l.grp = b6 at *
  omega

/-! ## The callees -/

/-- **What is asked of the callees.** -/
structure FnsFall (P : WmP) : Prop where
  /-- the levels do not raise the stored range (`wm_lv`) -/
  lv : ∀ {t L v : Handle} {σ σ' : RState} {T T' : Expr}, P.C.lv t L σ = .ok (v, σ') → σ.store.WF → TabOK P.fe σ.store → σ.store.decodeE t = some T → σ.store.lbr t < satLbr →
    L ≠ 0 → LvS P.fe σ.store L T T' → σ'.store.lbr v ≤ σ.store.lbr t
  /-- a slot is built without a write below the lower bound of its records (`wm_force`) -/
  force : ∀ {A A' : Area} {i lo bt hi : Nat} {v : Handle} {σ σ' : RState} {X : Expr}, P.C.force A i σ = .ok ((v, A'), σ') → σ.store.WF → A.Wf →
    SlotR GdS (LvS P.fe) σ.store A lo bt hi i X → ∀ o k, Area.recLo ≤ o → o % 16 = 0 → o < bt → k < 4 → A'.r o k = A.r o k

/-- They follow from what the two routines are proved to give: every reading and the places below the bound stay; the term with its levels. -/
theorem FnsFall.of_laws {P : WmP}
    (force : ∀ {A : Area} {i : Nat} {σ : RState} {v : Handle × Area} {σ' : RState}, P.C.force A i σ = .ok (v, σ') → ∀ {lo bt hi : Nat} {X : Expr},
      σ.store.WF → A.Wf → SlotR GdS (LvS P.fe) σ.store A lo bt hi i X → Built GdS (LvS P.fe) bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some X)
    (lv : ∀ {t L : Handle} {σ : RState} {v : Handle} {σ' : RState}, P.C.lv t L σ = .ok (v, σ') → ∀ {T T' : Expr}, σ.store.WF → TabOK P.fe σ.store →
      σ.store.decodeE t = some T → σ.store.lbr t < satLbr → L ≠ 0 → LvS P.fe σ.store L T T' →
      σ'.store.WF ∧ σ.store.Ext σ'.store ∧ σ'.store.decl = σ.store.decl ∧ σ'.store.decodeE v = some T') : FnsFall P where
  force := fun h hwf hA hs o k h1 h2 h3 h4 => (force h hwf hA hs).1.low o k h1 h2 h3 h4
  lv := fun {t L v σ σ' T T'} h hwf hT hd hs h0 hL => by
    obtain ⟨hwf', -, -, hd'⟩ := lv h hwf hT hd hs h0 hL
    have hn : NoSat T' := by
      have hn := (noSat_iff hwf hd).mp hs
      rcases hL with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, ks, ls, _, _, _, _, _, rfl⟩
      · exact hn
      · exact (noSat_levels (ks := ks) (ls := ls)).mpr hn
    rw [(lbr_spec hwf' hd').2 ((noSat_iff hwf' hd').mpr hn), (relOK_safe P.fe).range hL, (lbr_spec hwf hd).2 hs]
    exact Nat.le_refl _

/-! ## The steps that take a unit, end a frame, or go towards the end -/

/-- From a label of the group `g`: a step or an unfolding less; or a frame less; or a label nearer to the end. -/
def Drop (g : Nat) (s : MS) (l' : Lab) (s' : MS) : Prop :=
  s'.c + s'.u < s.c + s.u ∨ (s'.c + s'.u ≤ s.c + s.u ∧ (s'.mode < s.mode ∨ (s'.mode ≤ s.mode ∧ l'.grp < g)))

theorem Lab.cu_le (l : Lab) (s : MS) : l.cu s ≤ s.c + s.u := by unfold Lab.cu; split <;> omega
theorem Lab.md_le (l : Lab) (s : MS) : l.md s ≤ s.mode := by unfold Lab.md; split <;> omega

theorem Drop.falls {st st' : Store} {l l' : Lab} {s s' : MS} (hc : l.cu s = s.c + s.u) (hm : l.md s = s.mode) (h : Drop l.grp s l' s') :
    Falls st l s st' l' s' := by
  have h1 := l'.cu_le s'
  have h2 := l'.md_le s'
  unfold Falls; rw [hc, hm]
  unfold Drop at h
  omega

/-- The state after a drop may lose more. -/
theorem Drop.mono {g : Nat} {s s₁ s' : MS} {l' : Lab} (h : Drop g s₁ l' s') (hc : s₁.c + s₁.u ≤ s.c + s.u) (hm : s₁.mode = s.mode) : Drop g s l' s' := by
  unfold Drop at h ⊢; rw [hm] at h; omega

variable {P : WmP} {σ σ' : RState} {s s' : MS} {l' : Lab}

theorem drop_enter {g : Nat} {s₀ : MS} (h : rEnter s σ = .ok ((l', s'), σ'))
    (h0 : s.c + s.u < s₀.c + s₀.u ∨ (s.c + s.u ≤ s₀.c + s₀.u ∧ s.mode < s₀.mode)) : Drop g s₀ l' s' := by
  unfold rEnter at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h <;> (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; unfold Drop; omega)

theorem drop_defnV {s₀ : MS} {g : Nat} {v : Handle} (h : rDefnV s v σ = .ok ((l', s'), σ')) (h0 : s.c + s.u < s₀.c + s₀.u) : Drop g s₀ l' s' := by
  unfold rDefnV at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h <;> (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl h0)

theorem drop_defnX {s₀ : MS} {g : Nat} {x : Handle} (h : rDefnX P s x σ = .ok ((l', s'), σ')) (h0 : s.c + s.u < s₀.c + s₀.u) : Drop g s₀ l' s' := by
  unfold rDefnX at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    split at h
    · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl h0
    · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
      exact drop_defnV h h0
  · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    exact drop_defnV h h0

theorem drop_defn {us x : Handle} {cv : CValH} (h : rDefn P s us cv x σ = .ok ((l', s'), σ')) : Drop 5 s l' s' := by
  unfold rDefn at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
  · split at h
    · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
    · rename_i hu
      obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
      split at h
      · exact drop_defnV h (by show s.c + (s.u - 1) < _; omega)
      · exact drop_defnX h (by show s.c + (s.u - 1) < _; omega)

theorem Drop.lab {g : Nat} (hg : l'.grp < g) : Drop g s l' s := .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, hg⟩⟩

theorem drop_lim (h : rLim P s σ = .ok ((l', s'), σ')) : Drop 4 s l' s' := by
  unfold rLim at h
  obtain ⟨v, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  case h_2 => exact absurd h RM.throw_ok
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  case h_2 => obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  rename_i hc
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · exact drop_defnV h (by show s.c - 1 + s.u < _; omega)
  · exact drop_defnX h (by show s.c - 1 + s.u < _; omega)

theorem drop_clink (h : rClink P s σ = .ok ((l', s'), σ')) : Drop 5 s l' s' := by
  unfold rClink at h
  obtain ⟨v, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  case h_2 => exact absurd h RM.throw_ok
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  · exact drop_defn h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  · split at h
    · split at h <;> (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide))
    · split at h <;> (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide))
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)

theorem AskOut.drop {A : Area} {v : Handle} (h : AskOut s v A l' s') : Drop 6 s l' s' := by
  cases h with
  | lim _ => exact .lab (by decide)
  | go hu => exact .inl (by show s.c + (s.u - 1) < _; omega)
  | hit => exact .lab (by decide)

theorem drop_cval {n : Handle} (h : rCval P s n σ = .ok ((l', s'), σ')) : Drop 6 s l' s' := by
  unfold rCval at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨_, _, o⟩ := rAsk_ok h; exact o.drop
  · exact (AskOut.ofKept (s := s) (A := s.A) h).2.drop

theorem drop_nat {q : Nat} (h : rNat P s q σ = .ok ((l', s'), σ')) : Drop 6 s l' s' := by
  unfold rNat at h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  obtain ⟨⟨x, A⟩, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨⟨y, A'⟩, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h <;> (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩)

theorem drop_const {n : Handle} (h : rConst P s n σ = .ok ((l', s'), σ')) : Drop 6 s l' s' := by
  unfold rConst at h
  split at h
  · exact drop_cval h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  · exact drop_nat h

theorem drop_fire {m p nf : Nat} {body major : Handle} (h : rFire s m p body major nf σ = .ok ((l', s'), σ')) : Drop 4 s l' s' := by
  unfold rFire at h
  simp only at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  · rename_i hc
    obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl (by show s.c - 1 + s.u < _; omega)

theorem drop_recOld {c us : Handle} {ci : CInfoH} {m : Nat} (h : rRecOld P s c us ci m σ = .ok ((l', s'), σ')) : Drop 4 s l' s' := by
  unfold rRecOld at h
  obtain ⟨⟨args, A⟩, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
  · simp only at h
    split at h
    · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨by show s.c - 1 + s.u ≤ _; omega, .inr ⟨Nat.le_refl _, by decide⟩⟩
    · exact drop_enter h (.inl (by show s.c - 1 + s.u < _; omega))

/-- A hit takes a step. -/
theorem drop_hotHit {m : Nat} {p : Handle} (h : rHotHit P s m p σ = .ok (some (l', s'), σ')) : Drop 4 s l' s' := by
  obtain ⟨-, h⟩ := rHotHit_ok h
  obtain ⟨_, _, _, _, _, _, e⟩ := h _ rfl
  obtain ⟨g1, -, g3, -, g5⟩ := (rChain_to e).2.out
  dsimp only at g1 g3 g5
  rcases g5 with ⟨g5, g6, g7⟩ | ⟨g5, g6⟩
  · exact .inr ⟨by omega, .inr ⟨Nat.le_of_eq g3, by rw [g6]; decide⟩⟩
  · exact .inl (by omega)

theorem drop_recY {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} (h : rRecY P s c us cv mI rP isK rules σ = .ok ((l', s'), σ')) :
    Drop 4 s l' s' := by
  unfold rRecY at h
  dsimp only at h
  obtain ⟨⟨x, A⟩, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
  · exact (drop_recOld h).mono (Nat.le_refl _) rfl
  · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    split at h
    · exact (drop_recOld h).mono (Nat.le_refl _) rfl
    · exact (drop_fire h).mono (Nat.le_refl _) rfl

theorem drop_recr (h : rRecr P s σ = .ok ((l', s'), σ')) : Drop 4 s l' s' := by
  unfold rRecr at h
  obtain ⟨v, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  case h_2 => exact absurd h RM.throw_ok
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  case h_2 => exact absurd h RM.throw_ok
  unfold rRec at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  obtain ⟨o, _, h1, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
    obtain ⟨-, _, h2⟩ := rHot_some h1
    exact drop_hotHit h2
  · exact drop_recY h

/-- A lambda's step takes a step in every way out but those of `no` and `full`. -/
theorem drop_lamStep {s₀ : MS} {next : Lab} {no full : MS → RM Next} (h : lamStep next s no full σ = .ok ((l', s'), σ')) (h0 : s.c + s.u < s₀.c + s₀.u)
    (hno : ∀ σ₁, no s σ₁ = .ok ((l', s'), σ') → Drop 6 s₀ l' s')
    (hfull : ∀ A t e a σ₁, full { s with A := A, t := t, e := e, a := a } σ₁ = .ok ((l', s'), σ') → Drop 6 s₀ l' s') : Drop 6 s₀ l' s' := by
  unfold lamStep at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · exact hno _ h
  simp only at h
  obtain ⟨⟨t, e⟩, _, _, h⟩ := RM.bind_ok.mp h
  simp only at h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl h0
  split at h
  · exact hfull _ _ _ _ _ h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl h0

theorem drop_lam (h : rLam s σ = .ok ((l', s'), σ')) : Drop 6 s l' s' := by
  unfold rLam at h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  · have h0 : ({ s with c := s.c - 1 } : MS).c + s.u < s.c + s.u := by show s.c - 1 + _ < _; omega
    refine drop_lamStep h h0 (fun σ₁ h => ?_) (fun A t e a σ₁ h => ?_) <;>
      (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl h0)

theorem drop_let {v b : Handle} (h : rLet s v b σ = .ok ((l', s'), σ')) : Drop 6 s l' s' := by
  unfold rLet at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  · rename_i hc
    simp only at h
    obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
    exact .inl (by show s.c - 1 + s.u < _; have : s.c ≠ 0 := fun h => hc (.inr h); omega)

/-- The levels put into the head at the price of a step. -/
theorem drop_lconv {s₀ : MS} (h : rLconv P s σ = .ok ((l', s'), σ')) (h0 : s.c + s.u < s₀.c + s₀.u) : Drop 6 s₀ l' s' := by
  unfold rLconv at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl h0

theorem drop_pkAns {v : Handle} (h : rPkAns s v σ = .ok ((l', s'), σ')) : Drop 4 s l' s' := by
  unfold rPkAns at h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
  · exact drop_enter h (.inl (by show s.c - 1 + s.u < _; omega))

theorem drop_openRest {S y : Handle} {i e : Nat} (h : rOpenRest P s S i y e σ = .ok ((l', s'), σ')) : Drop 6 s l' s' := by
  have hb : ∀ {A : Area} {σ₁ : RState}, (do
      let (v, A) ← P.C.inst A s.t s.e
      pure (Lab.pk, ({ s with A := A, t := v } : MS)) : RM Next) σ₁ = .ok ((l', s'), σ') → Drop 6 s l' s' := by
    intro A σ₁ h
    obtain ⟨⟨v, A⟩, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
  unfold rOpenRest at h
  simp only at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨args, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨o, _, _, h⟩ := RM.bind_ok.mp h
    cases o with
    | none => exact hb h
    | some j =>
      simp only at h
      split at h
      · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
      · cases hq : args[j]? with
        | none => rw [hq] at h; exact absurd h RM.throw_ok
        | some f => rw [hq] at h; obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl (by show s.c - 1 + s.u < _; omega)
  · exact hb h

theorem drop_projOpen {S x : Handle} {i : Nat} (h : rProjOpen P s S i x σ = .ok ((l', s'), σ')) : Drop 6 s l' s' := by
  unfold rProjOpen at h
  obtain ⟨⟨A, y, e, b⟩, _, _, h⟩ := RM.bind_ok.mp h
  cases b with
  | false => exact drop_openRest (s := { s with A := A }) h
  | true =>
    obtain ⟨t, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨o, _, _, h⟩ := RM.bind_ok.mp h
    cases o with
    | none => exact drop_openRest (s := { s with A := A, t := t }) h
    | some v =>
      have := drop_pkAns (s := { s with A := A, t := t }) h
      unfold Drop at this ⊢; dsimp only at this; omega

theorem drop_pk (h : rPk P s σ = .ok ((l', s'), σ')) : Drop 4 s l' s' := by
  unfold rPk at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  case h_2 => exact absurd h RM.throw_ok
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · exact drop_pkAns h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    split at h
    · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
      exact drop_pkAns h
    · split at h
      · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
      · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl (by show s.c - 1 + s.u < _; omega)
  · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    exact drop_pkAns h

/-! ## A frame's end -/

theorem drop_frBuilt {g : Nat} {s₀ : MS} {v : Handle} (h : rFrBuilt P s v σ = .ok ((l', s'), σ')) (h0 : s.c + s.u ≤ s₀.c + s₀.u)
    (hf : s.A.fMode s.mode < s₀.mode) : Drop g s₀ l' s' := by
  unfold rFrBuilt at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  exact drop_enter h (.inr ⟨h0, hf⟩)

theorem drop_frRes {g : Nat} {r : Option Handle} (h : rFrRes P s r σ = .ok ((l', s'), σ')) (hf : s.A.fMode s.mode < s.mode) : Drop g s l' s' := by
  unfold rFrRes at h
  split at h
  · exact drop_enter h (.inr ⟨Nat.le_refl _, hf⟩)
  · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inl hf⟩

/-- An argument stands for something. -/
theorem ArgsR.at {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {st : Store} {A : Area} {lo bt hi sb a : Nat} {X : List Expr}
    (h : ArgsR Gd Lv st A lo bt hi sb a X) {i : Nat} (h1 : a ≤ i) (h2 : i < sb) : ∃ Y, SlotR Gd Lv st A lo bt hi i Y := by
  induction h with
  | nil => omega
  | @cons a' Y S hlt hs _ ih =>
    by_cases e : a' = i
    · exact ⟨Y, e ▸ hs⟩
    · exact ih (by omega)

/-- The last frame's record. -/
theorem FrR.last {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (h : FrR fe st A b mode) (hm : 1 < mode) : A.Made mode ∧ A.fMode mode < mode := by
  cases h with
  | none h => omega
  | frame _ h _ _ _ _ _ _ _ _ h2 _ => exact ⟨h, h2⟩

/-- `frameK` only reads. -/
theorem frameK_state {q : Handle × Nat × Handle} (h : frameK s σ = .ok (q, σ')) : σ' = σ := by
  unfold frameK at h
  obtain ⟨v, _, h4, h⟩ := RM.bind_ok.mp h
  obtain ⟨-, rfl⟩ := Red.readS_ok.mp h4
  cases v
  case proj S i x => exact (RM.pure_ok.mp h).2
  all_goals exact absurd h RM.throw_ok

/-- `ctorField` only reads. -/
theorem ctorField_state {fe : EnvV} {S c us : Handle} {i n : Nat} {o : Option Nat} (h : ctorField fe S i c us n σ = .ok (o, σ')) : σ' = σ := by
  unfold ctorField at h
  obtain ⟨_, σ₁, h1, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, σ₂, h2, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, σ₃, h3, h⟩ := RM.bind_ok.mp h
  have e : σ₃ = σ := by cases h1; cases h2; cases h3; rfl
  split at h
  · obtain ⟨_, σ₄, h4, h⟩ := RM.bind_ok.mp h
    obtain ⟨_, σ₅, h5, h⟩ := RM.bind_ok.mp h
    have e5 : σ₅ = σ₄ := by cases h5; rfl
    have e4 := (Red.readS_ok.mp h4).2
    split at h <;> exact (RM.pure_ok.mp h).2.trans (e5.trans (e4.trans e))
  · exact (RM.pure_ok.mp h).2.trans e

/-- The argument that `ctorField` names is one of the application's. -/
theorem ctorField_lt {fe : EnvV} {S c us : Handle} {i n j : Nat} (h : ctorField fe S i c us n σ = .ok (some j, σ')) : j < n := by
  unfold ctorField at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    split at h
    · rename_i hc
      obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
      have := hc.2.2.1; have := hc.2.2.2.1; omega
    · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e

/-- A constructor inside a frame or with a wanted field. -/
theorem drop_ctor (hF : FnsFall P) (hs : Safe P σ.store .ctor s) (hwf : σ.store.WF)
    (h : rCtor P s σ = .ok ((l', s'), σ')) : Drop 4 s l' s' := by
  unfold rCtor at h
  obtain ⟨v, σ₁, h1, h⟩ := RM.bind_ok.mp h
  obtain ⟨-, rfl⟩ := Red.readS_ok.mp h1
  obtain ⟨c, us, rfl⟩ : ∃ c us, v = .const c us := by
    cases v
    case const c us => exact ⟨c, us, rfl⟩
    all_goals exact absurd h RM.throw_ok
  simp only at h
  obtain ⟨⟨S, i⟩, σ₂, h2, h⟩ := RM.bind_ok.mp h
  have e2 : σ₂ = σ₁ := by
    split at h2
    · exact (RM.pure_ok.mp h2).2
    · obtain ⟨⟨S', i', x'⟩, σ₃, h3, h2⟩ := RM.bind_ok.mp h2
      exact (RM.pure_ok.mp h2).2.trans (frameK_state h3)
  obtain ⟨o, σ₃, h3, h⟩ := RM.bind_ok.mp h
  rw [(ctorField_state h3).trans e2] at h
  cases o with
  | none => obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .lab (by decide)
  | some j =>
    have hj := ctorField_lt h3
    simp only at h
    split at h
    · obtain ⟨⟨v, A⟩, _, _, h⟩ := RM.bind_ok.mp h
      obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩
    · rename_i hm0
      have hm : 1 < s.mode := by have := hs.at'.2.1; omega
      obtain ⟨hmade, hlt⟩ := hs.fr.last hm
      unfold rFrField at h
      split at h
      · exact drop_frBuilt h (Nat.le_refl _) hlt
      simp only at h
      split at h
      · exact drop_frBuilt h (Nat.le_refl _) hlt
      obtain ⟨σ₄, σ₅, h4, h⟩ := RM.bind_ok.mp h
      cases h4
      split at h
      · obtain ⟨⟨v, A⟩, σ₆, h5, h⟩ := RM.bind_ok.mp h
        obtain ⟨⟨T, T', V, X, _, _, _, _, _, hargs⟩, _, _⟩ := hs.at'
        obtain ⟨Y, hY⟩ := hargs.at (Nat.le_add_right s.a j) (by have := hs.a; omega)
        have hw := hF.force h5 hwf hs.wf hY s.mode 0 hmade.lo hmade.al (by unfold placeLo; split <;> omega) (by omega)
        refine drop_frBuilt h (Nat.le_refl _) ?_
        show A.fMode s.mode < s.mode
        unfold Area.fMode at hlt ⊢
        rw [hw]; exact hlt
      · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr ⟨Nat.le_refl _, .inl hlt⟩

theorem drop_frStop (hs : Safe P σ.store .frStop s) (h : rFrStop P s σ = .ok ((l', s'), σ')) : Drop 1 s l' s' := by
  unfold rFrStop at h
  obtain ⟨⟨S, i, x⟩, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  exact drop_frRes h (hs.fr.last hs.at'.2).2

/-! ## The steps that push an argument, follow a variable, put levels in, give an argument back -/

/-- A closed term's stored range, if it is a true one. -/
theorem lbr_zero {st : Store} {t : Handle} {X : Expr} (hwf : st.WF) (hd : st.decodeE t = some X) (hg : GdS 0 X) (hs : st.lbr t < satLbr) (fe : EnvV) :
    st.lbr t = 0 := by
  rw [(lbr_spec hwf hd).2 hs]
  exact Nat.le_zero.mp (bounded_iff.mp ((relOK_safe fe).bound hg))

/-- The head's range is covered by its environment. -/
theorem head_range {fe : EnvV} {st : Store} {t L : Handle} {T T' : Expr} {n : Nat} (hwf : st.WF) (hd : st.decodeE t = some T) (hs : st.lbr t < satLbr)
    (hL : LvS fe st L T T') (hg : GdS n T') : st.lbr t ≤ n := by
  rw [(lbr_spec hwf hd).2 hs, ← (relOK_safe fe).range hL]
  exact bounded_iff.mp ((relOK_safe fe).bound hg)

theorem falls_app {f x : Handle} {st st' : Store} (h : rApp P s f x σ = .ok ((l', s'), σ')) : Falls st .disp s st' l' s' := by
  unfold rApp at h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact Drop.falls rfl rfl (.lab (by decide))
  rename_i ha
  have hp : ∀ {A : Area} {t : Handle}, Falls st .disp s st' .disp { s with A := A, a := s.a - 1, t := t } := fun {A t} =>
    .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inl (by show s.a - 1 < s.a; omega)⟩⟩⟩
  simp only at h
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact hp
  obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact hp
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact hp
  · obtain ⟨⟨v, A⟩, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact hp

theorem falls_lconv (hF : FnsFall P) {lo : Nat} (hh : HeadR P.fe σ.store lo s.L s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hL0 : s.L ≠ 0) (h : rLconv P s σ = .ok ((l', s'), σ')) :
    Falls σ.store .ldisp s σ'.store l' s' := by
  unfold rLconv at h
  obtain ⟨v, _, h1, h⟩ := RM.bind_ok.mp h
  obtain ⟨e, rfl⟩ := RM.pure_ok.mp h; cases e
  obtain ⟨T, T', V, X, hd, hs, hL, _, _, _⟩ := hh
  have hl := hF.lv h1 hwf hT hd hs hL0 hL
  exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr
    ⟨maxTo_le fun j hj => le_maxTo (f := fun j => slotHi s.A (s.e - 1 - j)) (Nat.lt_of_lt_of_le hj hl), by decide⟩⟩⟩⟩⟩

theorem falls_lapp (hF : FnsFall P) {lo : Nat} {f x : Handle} (hh : HeadR P.fe σ.store lo s.L s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hL0 : s.L ≠ 0)
    (h : rLapp P s f x σ = .ok ((l', s'), σ')) : Falls σ.store .ldisp s σ'.store l' s' := by
  unfold rLapp at h
  split at h
  · exact falls_lconv hF hh hwf hT hL0 h
  rename_i ha
  have hp : ∀ {A : Area} {t : Handle}, Falls σ.store .ldisp s σ'.store .ldisp { s with A := A, a := s.a - 1, t := t } := fun {A t} =>
    .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inl (by show s.a - 1 < s.a; omega)⟩⟩⟩
  have hw : ∀ L, (if s.A.room = true then
      pure (Lab.ldisp, { s with A := (s.A.newRec x s.e L).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }) else rLconv P s : RM Next) σ = .ok ((l', s'), σ') →
      Falls σ.store .ldisp s σ'.store l' s' := by
    intro L h
    split at h
    · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact hp
    · exact falls_lconv hF hh hwf hT hL0 h
  simp only at h
  obtain ⟨_, σ₁, h1, h⟩ := RM.bind_ok.mp h
  rw [show σ₁ = σ by cases h1; rfl] at h
  split at h
  · exact hw _ h
  obtain ⟨_, σ₂, h0', h⟩ := RM.bind_ok.mp h
  rw [show σ₂ = σ by cases h0'; rfl] at h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact hp
  obtain ⟨v, σ₃, h1, h⟩ := RM.bind_ok.mp h
  rw [show σ₃ = σ from (Red.readS_ok.mp h1).2] at h
  split at h
  · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact hp
  · exact hw _ h

theorem falls_llam (hF : FnsFall P) {lo : Nat} (hh : HeadR P.fe σ.store lo s.L s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hL0 : s.L ≠ 0) (h : rLlam P s σ = .ok ((l', s'), σ')) :
    Falls σ.store .ldisp s σ'.store l' s' := by
  unfold rLlam at h
  split at h
  · exact falls_lconv hF hh hwf hT hL0 h
  split at h
  · exact falls_lconv hF hh hwf hT hL0 h
  · have h0 : ({ s with c := s.c - 1 } : MS).c + s.u < s.c + s.u := by show s.c - 1 + _ < _; omega
    refine Drop.falls (l := .ldisp) rfl rfl (drop_lamStep h h0 (fun σ₁ h => drop_lconv h h0) (fun A t e a σ₁ h => ?_))
    obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inl h0

theorem falls_llet (hF : FnsFall P) {lo : Nat} {v b : Handle} (hh : HeadR P.fe σ.store lo s.L s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hL0 : s.L ≠ 0)
    (h : rLlet P s v b σ = .ok ((l', s'), σ')) : Falls σ.store .ldisp s σ'.store l' s' := by
  unfold rLlet at h
  obtain ⟨_, σ₁, h1, h⟩ := RM.bind_ok.mp h
  rw [show σ₁ = σ by cases h1; rfl] at h
  split at h
  · exact falls_lconv hF hh hwf hT hL0 h
  · rename_i hc
    simp only at h
    obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
    exact Drop.falls (l := .ldisp) rfl rfl (.inl (by show s.c - 1 + s.u < _; have : s.c ≠ 0 := fun h => hc (.inr h); omega))

/-- **A variable**: the places that the next head names are below the one its slot names. -/
theorem falls_bvar {lo : Nat} {L : Handle} {j : Nat} {l : Lab} (hl : l = .disp ∨ l = .ldisp) (hh : HeadR P.fe σ.store lo L s) (hwf : σ.store.WF)
    (hv : σ.store.viewE? s.t = some (.bvar j)) (h : rBvar s j σ = .ok ((l', s'), σ')) (hs' : Safe P σ'.store l' s') : Falls σ.store l s σ'.store l' s' := by
  obtain ⟨T, T', V, X, hd, hs, hL, hg, hE, _⟩ := hh
  have hj : j < σ.store.lbr s.t := by
    have hT : σ.store.decodeE s.t = some (.bvar j) := by rw [Store.decodeE.eq_def, hv]
    rw [(lbr_spec hwf hT).2 hs]; exact Nat.lt_succ_self _
  have hjV : j < V.length := Nat.lt_of_lt_of_le hj (head_range hwf hd hs hL hg)
  obtain ⟨Y, hY⟩ : ∃ Y, V[j]? = some Y := ⟨_, List.getElem?_eq_getElem hjV⟩
  obtain ⟨-, -, hS⟩ := hE.get hY
  have hold : slotHi s.A (s.e - 1 - j) ≤ placeHi' σ.store s := le_maxTo (f := fun j => slotHi s.A (s.e - 1 - j)) hj
  have fin : ∀ {l' : Lab} {t L : Handle} {e : Nat}, (l' = .disp ∨ l' = .ldisp) →
      placeHi' σ.store { s with t := t, L := L, e := e } < slotHi s.A (s.e - 1 - j) → Falls σ.store l s σ.store l' { s with t := t, L := L, e := e } := by
    intro l' t L e hl' h
    have h : placeHi' σ.store { s with t := t, L := L, e := e } < placeHi' σ.store s := Nat.lt_of_lt_of_le h hold
    rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl <;>
      exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inl h⟩⟩⟩⟩
  have pos : 1 ≤ slotHi s.A (s.e - 1 - j) := by unfold slotHi; split <;> omega
  have clo : ∀ {t : Handle} {Y : Expr}, σ.store.decodeE t = some Y → GdS 0 Y → Safe P σ.store .disp { s with t := t } →
      Falls σ.store l s σ.store .disp { s with t := t } := by
    intro t Y hY hg hs'
    obtain ⟨_, _, _, _, _, hlt, _⟩ := hs'.at'
    refine fin (L := s.L) (e := s.e) (.inl rfl) ?_
    show maxTo _ (σ.store.lbr t) < _
    rw [lbr_zero hwf hY hg hlt P.fe]
    exact pos
  unfold rBvar at h
  simp only at h
  split at h
  · rename_i h0
    obtain ⟨e, rfl⟩ := RM.pure_ok.mp h; cases e
    cases hS with
    | node _ _ h1 h2 => exact clo h1 h2 hs'
    | rcd _ g _ _ _ => exact absurd g h0
  rename_i h0
  have h0 : s.A.h (s.e - 1 - j) = 0 := by simpa using h0
  cases hS with
  | node _ g _ _ => exact absurd h0 g
  | rcd _ _ _ _ hR =>
    have hsl : slotHi s.A (s.e - 1 - j) = s.A.p (s.e - 1 - j) + 2 := by unfold slotHi; rw [ite_eq_left h0]
    have hgR := hR.good (relOK_safe P.fe).inst
    obtain @⟨_, e₁, T₁, T₂, V₁, hm, g1, g2, g3, g4, g5, g6, g7⟩ := hR
    split at h
    · rename_i h1
      obtain ⟨e, rfl⟩ := RM.pure_ok.mp h; cases e
      exact clo (g7 h1) hgR hs'
    have key : maxTo (fun k => slotHi s.A (Area.ix (s.A.rtop (s.A.p (s.e - 1 - j))) - 1 - k)) (σ.store.lbr (s.A.rt (s.A.p (s.e - 1 - j)))) <
        slotHi s.A (s.e - 1 - j) := by
      rw [hsl]
      refine Nat.lt_succ_of_le (maxTo_le fun k hk => ?_)
      have hkV : k < V₁.length := Nat.lt_of_lt_of_le hk (head_range hwf g1 g2 g3 g6)
      obtain ⟨-, -, hS'⟩ := g5.get (List.getElem?_eq_getElem hkV)
      show slotHi s.A (Area.ix (s.A.rtop (s.A.p (s.e - 1 - j))) - 1 - k) ≤ _
      rw [g4, Area.ix_off]
      unfold slotHi
      cases hS' with
      | node _ g _ _ => rw [ite_eq_right g]; omega
      | rcd _ g _ g' _ => rw [ite_eq_left g]; omega
    split at h
    · obtain ⟨e, rfl⟩ := RM.pure_ok.mp h; cases e
      exact fin (L := s.L) (.inl rfl) key
    · obtain ⟨e, rfl⟩ := RM.pure_ok.mp h; cases e
      exact fin (.inr rfl) key

/-- An argument given back to the head. -/
theorem give_inv {o : Option MS} (h : rGive P s σ = .ok (o, σ')) : (o = none ∧ s.a = s.sb) ∨
    ∃ A t, o = some { s with A := A, t := t, a := s.a + 1 } ∧ s.a ≠ s.sb := by
  unfold rGive at h
  split at h
  · rename_i ha; exact .inl ⟨(RM.pure_ok.mp h).1, ha⟩
  · rename_i ha
    obtain ⟨⟨x, A⟩, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨t, _, _, h⟩ := RM.bind_ok.mp h
    exact .inr ⟨A, t, (RM.pure_ok.mp h).1, ha⟩

/-- **Every step falls.** -/
theorem falls_all (hF : FnsFall P) {l : Lab} (hs : Safe P σ.store l s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store)
    (h : wmStep P l s σ = .ok ((l', s'), σ')) (hs' : Safe P σ'.store l' s') : (l = .round ∨ l = .old) ∨ Falls σ.store l s σ'.store l' s' := by
  have hgive : ∀ {l₁ : Lab} {A : Area} {t : Handle}, (l₁ = .stopT ∨ l₁ = .handT) → s.a ≠ s.sb →
      Falls σ.store l₁ s σ'.store l₁ { s with A := A, t := t, a := s.a + 1 } := by
    intro l₁ A t hl ha
    have := hs.a
    rcases hl with rfl | rfl <;>
      exact .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, .inl (by show s.sb - (s.a + 1) < s.sb - s.a; omega)⟩⟩⟩
  cases l with
  | round => exact .inl (.inl rfl)
  | old => exact .inl (.inr rfl)
  | ret f => exact absurd h RM.throw_ok
  | frHand => exact absurd h RM.throw_ok
  | disp =>
    refine .inr ?_
    obtain ⟨v, _, h1, h⟩ := RM.bind_ok.mp h
    obtain ⟨hv, rfl⟩ := Red.readS_ok.mp h1
    cases v with
    | app f x => exact falls_app h
    | const n us => exact Drop.falls rfl rfl (drop_const h)
    | lam a b => exact Drop.falls rfl rfl (drop_lam h)
    | letE a v b => exact Drop.falls rfl rfl (drop_let h)
    | bvar j => exact falls_bvar (.inl rfl) hs.at' hwf hv h hs'
    | proj S i x =>
      simp only at h
      split at h
      · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact Drop.falls rfl rfl (.lab (by decide))
      · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
        split at h
        · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact Drop.falls rfl rfl (.lab (by decide))
        · exact Drop.falls rfl rfl (drop_projOpen h)
    | _ => obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact Drop.falls rfl rfl (.lab (by decide))
  | ldisp =>
    refine .inr ?_
    obtain ⟨v, _, h1, h⟩ := RM.bind_ok.mp h
    obtain ⟨hv, rfl⟩ := Red.readS_ok.mp h1
    have hh := hs.at'.1
    have hL0 := hs.at'.2
    cases v with
    | app f x => exact falls_lapp hF hh hwf hT hL0 h
    | lam a b => exact falls_llam hF hh hwf hT hL0 h
    | letE a v b => exact falls_llet hF hh hwf hT hL0 h
    | bvar j => exact falls_bvar (.inr rfl) hh hwf hv h hs'
    | _ => exact falls_lconv hF hh hwf hT hL0 h
  | clink => exact .inr (Drop.falls rfl rfl (drop_clink h))
  | lim => exact .inr (Drop.falls rfl rfl (drop_lim h))
  | recr => exact .inr (Drop.falls rfl rfl (drop_recr h))
  | ctor => exact .inr (Drop.falls rfl rfl (drop_ctor hF hs hwf h))
  | pk => exact .inr (Drop.falls rfl rfl (drop_pk h))
  | frStop => exact .inr (Drop.falls rfl rfl (drop_frStop hs h))
  | hand =>
    obtain ⟨⟨v, A⟩, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
    exact .inr (Drop.falls (l := .hand) rfl rfl (.inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩))
  | stopT =>
    obtain ⟨o, _, h1, h⟩ := RM.bind_ok.mp h
    rcases give_inv h1 with ⟨rfl, _⟩ | ⟨A, t, rfl, ha⟩
    · simp only at h
      split at h <;> (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr (Drop.falls rfl rfl (.lab (by decide))))
    · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr (hgive (.inl rfl) ha)
  | handT =>
    obtain ⟨o, _, h1, h⟩ := RM.bind_ok.mp h
    rcases give_inv h1 with ⟨rfl, _⟩ | ⟨A, t, rfl, ha⟩
    · simp only at h
      split at h
      · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
        obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
        obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
        obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
        exact .inr (Drop.falls (l := .handT) rfl rfl (.inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩))
      · split at h <;> (obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr (Drop.falls rfl rfl (.lab (by decide))))
    · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e; exact .inr (hgive (.inr rfl) ha)
  | again =>
    obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h
    refine .inr (.inr ⟨?_, .inr ⟨?_, .inr ⟨?_, .inr ⟨?_, .inr ⟨?_, ?_⟩⟩⟩⟩⟩) <;> split at h <;> obtain ⟨e, _⟩ := RM.pure_ok.mp h <;> cases e <;>
      first
        | exact Nat.le_refl _
        | decide
  | _ =>
    obtain ⟨⟨v, A⟩, _, _, h⟩ := RM.bind_ok.mp h
    obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
    exact .inr (Drop.falls (l := .stop) rfl rfl (.inr ⟨Nat.le_refl _, .inr ⟨Nat.le_refl _, by decide⟩⟩))

/-- **The measure falls at every step**, where a round and an old round have paid. -/
theorem falls_step (hF : FnsFall P) {l : Lab} {φ φ' : Nat} (hs : Safe P σ.store l s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store)
    (h : wmStep P l s σ = .ok ((l', s'), σ')) (hs' : Safe P σ'.store l' s') (hφ : φ' ≤ φ) (hp : l = .round ∨ l = .old → φ' < φ) : wmMeas' σ'.store φ' l' s' + 1 < wmMeas' σ.store φ l s :=
  meas_of_falls hs' hφ ((falls_all hF hs hwf hT h hs').imp hp id)

/-- **The measure falls where a structure that was handed over inside a frame has its answer.** -/
theorem falls_frRes {st : Store} {φ φ' : Nat} {r : Option Handle} (hs : Safe P st .frHand s) (h : rFrRes P s r σ = .ok ((l', s'), σ'))
    (hs' : Safe P σ'.store l' s') (hφ : φ' ≤ φ) : wmMeas' σ'.store φ' l' s' + 1 < wmMeas' st φ .frHand s :=
  meas_of_falls hs' hφ (.inr (Drop.falls rfl rfl (drop_frRes h (hs.fr.last hs.at'.2).2)))

end ConLecheX86.Link.Head
