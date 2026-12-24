module

public import ConLecheX86.M3a.InstRev
public import ConLecheX86.M3a.WalkLinkBase
public import ConLecheX86.M2.ResOK

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- A store property kept by growth. -/
def WalkMono (Q : Store → Prop) : Prop := ∀ st st', Q st → Ext st st' → Q st'

theorem walkMono_true : WalkMono (fun _ => True) := fun _ _ _ _ => trivial

/-- The invariant of a walk with spec `S` and side property `Q`. -/
structure HWalkInv (S : Expr → Nat → Expr) (Q : Store → Prop) (s : WS) : Prop where
  wf : s.st.WF
  q : Q s.st
  memo : MemoOK S s

theorem HWalkInv.empty {S : Expr → Nat → Expr} {Q : Store → Prop} {st : Store} (hwf : st.WF)
    (hq : Q st) : HWalkInv S Q { st := st } :=
  ⟨hwf, hq, MemoOK.empty _ _⟩

theorem HWalkInv.ext {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q) {s : WS}
    (hi : HWalkInv S Q s) {st' : Store} (hwf : st'.WF) (hx : Ext s.st st') :
    HWalkInv S Q { s with st := st' } :=
  ⟨hwf, hQ _ _ hi.q hx, hi.memo.ext hx⟩

/-- The post of one step: invariant, growth (`Kept.Grows`), the decode of the answer. -/
def WalkRes (S : Expr → Nat → Expr) (Q : Store → Prop) (s : WS) (X : Expr) (r : Handle) (s' : WS) :
    Prop :=
  HWalkInv S Q s' ∧ Kept.Grows s.st s'.st ∧ s'.st.decodeE r = some X

theorem WalkRes.refl {S : Expr → Nat → Expr} {Q : Store → Prop} {s : WS} {h : Handle} {X : Expr}
    (hi : HWalkInv S Q s) (hd : s.st.decodeE h = some X) : WalkRes S Q s X h s :=
  ⟨hi, Kept.Grows.refl _, hd⟩

theorem WalkRes.cast {S : Expr → Nat → Expr} {Q : Store → Prop} {s : WS} {X Y : Expr} {r : Handle}
    {s' : WS} (h : X = Y) (hr : WalkRes S Q s X r s') : WalkRes S Q s Y r s' := h ▸ hr

/-- The spec of a walk function `f` (an `enter` or a `go`) at the handle `x`: every cursor, every
state with the invariant where `x` decodes. -/
def WalkStepOK (S : Expr → Nat → Expr) (Q : Store → Prop)
    (f : Handle → Nat → WS → Option (Handle × WS)) (x : Handle) : Prop :=
  ∀ (c : Nat) (s : WS) (X : Expr) (r : Handle) (s' : WS), HWalkInv S Q s → s.st.decodeE x = some X →
    f x c s = some (r, s') → WalkRes S Q s (S X c) r s'

/-- `enter` from `go`, the cut read under the side property. -/
theorem walk_enter_okQ {S : Expr → Nat → Expr} {Q : Store → Prop}
    {cut : Store → Handle → Nat → Bool} {go : Handle → Nat → WS → Option (Handle × WS)}
    (hcut : ∀ (st : Store) (x : Handle) (X : Expr) (c : Nat), Q st → st.WF → st.decodeE x = some X →
      cut st x c = true → S X c = X)
    {x : Handle} (hgo : WalkStepOK S Q go x) :
    WalkStepOK S Q (fun x c s => if cut s.st x c then some (x, s) else go x c s) x := by
  intro c s X r s' hi hd hrun
  simp only at hrun
  split at hrun
  · rename_i hc
    cases hrun
    exact WalkRes.cast (hcut _ _ _ _ hi.q hi.wf hd hc).symm (WalkRes.refl hi hd)
  · exact hgo c s X r s' hi hd hrun

/-- `enter` from `go`: a cut child is its own answer. -/
theorem walk_enter_ok {S : Expr → Nat → Expr} {Q : Store → Prop}
    {cut : Store → Handle → Nat → Bool} {go : Handle → Nat → WS → Option (Handle × WS)}
    (hcut : ∀ (st : Store) (x : Handle) (X : Expr) (c : Nat), st.WF → st.decodeE x = some X →
      cut st x c = true → S X c = X)
    {x : Handle} (hgo : WalkStepOK S Q go x) :
    WalkStepOK S Q (fun x c s => if cut s.st x c then some (x, s) else go x c s) x := by
  intro c s X r s' hi hd hrun
  simp only at hrun
  split at hrun
  · rename_i hc
    cases hrun
    rw [hcut _ _ _ _ hi.wf hd hc]
    exact WalkRes.refl hi hd
  · exact hgo c s X r s' hi hd hrun

/-- `withMemo`: a hit is believed by the memo invariant; a miss records a backed answer. -/
theorem walk_withMemo {S : Expr → Nat → Expr} {Q : Store → Prop} {useMemo : MemoPolicy}
    {h : Handle} {c : Nat} {s : WS} {E : Expr} {descend : WS → Option (Handle × WS)}
    {r : Handle} {s' : WS} (hi : HWalkInv S Q s) (hd : s.st.decodeE h = some E)
    (hdesc : ∀ r s', descend s = some (r, s') → WalkRes S Q s (S E c) r s')
    (hrun : withMemo useMemo h c s descend = some (r, s')) : WalkRes S Q s (S E c) r s' := by
  unfold withMemo at hrun
  split at hrun
  · split at hrun
    · rename_i r₀ hm
      cases hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h c r hm
      rw [hd] at hk
      cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    · split at hrun
      · cases hrun
      · rename_i r₀ s₀ hq
        cases hrun
        obtain ⟨hi₀, hx, hr⟩ := hdesc _ _ hq
        exact ⟨⟨hi₀.wf, hi₀.q, hi₀.memo.record (decodeE_ext hx.ext hd) hr⟩, hx, hr⟩
  · exact hdesc _ _ hrun

/-! ## Interning one node inside a walk -/

theorem walkRes_trans {S : Expr → Nat → Expr} {Q : Store → Prop} {s₀ s s' : WS} {X : Expr}
    {r : Handle} (hx : Kept.Grows s₀.st s.st) (h : WalkRes S Q s X r s') : WalkRes S Q s₀ X r s' :=
  ⟨h.1, Kept.Grows.trans hx h.2.1, h.2.2⟩

theorem walk_intern_of {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q) {s : WS}
    {v : NodeE} {r : Handle} {s' : WS} {X : Expr} (hi : HWalkInv S Q s) (hk : s.st.KidsOK (.e v))
    (hspec : ∀ st', s.st.internE v = some (r, st') → st'.WF ∧ Ext s.st st' ∧ st'.decodeE r = some X)
    (hrun : s.intern v = some (r, s')) : WalkRes S Q s X r s' := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eq hrun
  obtain ⟨hwf', hx, hd⟩ := hspec st' hin
  exact ⟨hi.ext hQ hwf' hx, Kept.intern_grows hi.wf hk hin, hd⟩

theorem walk_intern_bvar {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q) {s : WS} {i : Nat}
    {r : Handle} {s' : WS} (hi : HWalkInv S Q s) (hrun : s.intern (.bvar i) = some (r, s')) :
    WalkRes S Q s (.bvar i) r s' :=
  walk_intern_of (v := .bvar i) hQ hi trivial (fun _ hin => mkBVar_spec hi.wf hin) hrun

/-! ## The compound steps (children through `enter`, the new node always interned) -/

theorem walk_desc_app {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q)
    {enter : Handle → Nat → WS → Option (Handle × WS)} {f a : Handle} {F A : Expr} {c : Nat}
    {s : WS} {r : Handle} {s' : WS}
    (hF : WalkStepOK S Q enter f) (hA : WalkStepOK S Q enter a) (hi : HWalkInv S Q s)
    (hf : s.st.decodeE f = some F) (ha : s.st.decodeE a = some A)
    (hrun : (match enter f c s with
        | none => none
        | some (f', s) =>
        match enter a c s with
        | none => none
        | some (a', s) => s.intern (.app f' a')) = some (r, s')) :
    WalkRes S Q s (.app (S F c) (S A c)) r s' := by
  split at hrun
  · cases hrun
  rename_i f' s₁ hr₁
  obtain ⟨hi₁, hx₁, hf'⟩ := hF c s F f' s₁ hi hf hr₁
  split at hrun
  · cases hrun
  rename_i a' s₂ hr₂
  obtain ⟨hi₂, hx₂, ha'⟩ := hA c s₁ A a' s₂ hi₁ (decodeE_ext hx₁.ext ha) hr₂
  have hf'₂ := decodeE_ext hx₂.ext hf'
  exact walkRes_trans (Kept.Grows.trans hx₁ hx₂)
    (walk_intern_of hQ hi₂ (by simp [Store.KidsOK, hf'₂, ha'])
      (fun _ hin => mkApp_spec hi₂.wf hf'₂ ha' hin) hrun)

theorem walk_desc_lam {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q)
    {enter enterB : Handle → Nat → WS → Option (Handle × WS)} {t b : Handle} {T B : Expr} {c : Nat}
    {s : WS} {r : Handle} {s' : WS}
    (hT : WalkStepOK S Q enter t) (hB : WalkStepOK S Q enterB b) (hi : HWalkInv S Q s)
    (ht : s.st.decodeE t = some T) (hb : s.st.decodeE b = some B)
    (hrun : (match enter t c s with
        | none => none
        | some (t', s) =>
        match enterB b (c + 1) s with
        | none => none
        | some (b', s) => s.intern (.lam t' b')) = some (r, s')) :
    WalkRes S Q s (.lam (S T c) (S B (c + 1))) r s' := by
  split at hrun
  · cases hrun
  rename_i t' s₁ hr₁
  obtain ⟨hi₁, hx₁, ht'⟩ := hT c s T t' s₁ hi ht hr₁
  split at hrun
  · cases hrun
  rename_i b' s₂ hr₂
  obtain ⟨hi₂, hx₂, hb'⟩ := hB (c + 1) s₁ B b' s₂ hi₁ (decodeE_ext hx₁.ext hb) hr₂
  have ht'₂ := decodeE_ext hx₂.ext ht'
  exact walkRes_trans (Kept.Grows.trans hx₁ hx₂)
    (walk_intern_of hQ hi₂ (by simp [Store.KidsOK, ht'₂, hb'])
      (fun _ hin => mkLam_spec hi₂.wf ht'₂ hb' hin) hrun)

theorem walk_desc_forallE {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q)
    {enter enterB : Handle → Nat → WS → Option (Handle × WS)} {t b : Handle} {T B : Expr} {c : Nat}
    {s : WS} {r : Handle} {s' : WS}
    (hT : WalkStepOK S Q enter t) (hB : WalkStepOK S Q enterB b) (hi : HWalkInv S Q s)
    (ht : s.st.decodeE t = some T) (hb : s.st.decodeE b = some B)
    (hrun : (match enter t c s with
        | none => none
        | some (t', s) =>
        match enterB b (c + 1) s with
        | none => none
        | some (b', s) => s.intern (.forallE t' b')) = some (r, s')) :
    WalkRes S Q s (.forallE (S T c) (S B (c + 1))) r s' := by
  split at hrun
  · cases hrun
  rename_i t' s₁ hr₁
  obtain ⟨hi₁, hx₁, ht'⟩ := hT c s T t' s₁ hi ht hr₁
  split at hrun
  · cases hrun
  rename_i b' s₂ hr₂
  obtain ⟨hi₂, hx₂, hb'⟩ := hB (c + 1) s₁ B b' s₂ hi₁ (decodeE_ext hx₁.ext hb) hr₂
  have ht'₂ := decodeE_ext hx₂.ext ht'
  exact walkRes_trans (Kept.Grows.trans hx₁ hx₂)
    (walk_intern_of hQ hi₂ (by simp [Store.KidsOK, ht'₂, hb'])
      (fun _ hin => mkForallE_spec hi₂.wf ht'₂ hb' hin) hrun)

theorem walk_desc_letE {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q)
    {enter enterB : Handle → Nat → WS → Option (Handle × WS)} {t x b : Handle} {T X B : Expr} {c : Nat}
    {s : WS} {r : Handle} {s' : WS}
    (hT : WalkStepOK S Q enter t) (hX : WalkStepOK S Q enter x) (hB : WalkStepOK S Q enterB b)
    (hi : HWalkInv S Q s)
    (ht : s.st.decodeE t = some T) (hx : s.st.decodeE x = some X) (hb : s.st.decodeE b = some B)
    (hrun : (match enter t c s with
        | none => none
        | some (t', s) =>
        match enter x c s with
        | none => none
        | some (x', s) =>
        match enterB b (c + 1) s with
        | none => none
        | some (b', s) => s.intern (.letE t' x' b')) = some (r, s')) :
    WalkRes S Q s (.letE (S T c) (S X c) (S B (c + 1))) r s' := by
  split at hrun
  · cases hrun
  rename_i t' s₁ hr₁
  obtain ⟨hi₁, hx₁, ht'⟩ := hT c s T t' s₁ hi ht hr₁
  split at hrun
  · cases hrun
  rename_i x' s₂ hr₂
  obtain ⟨hi₂, hx₂, hx'⟩ := hX c s₁ X x' s₂ hi₁ (decodeE_ext hx₁.ext hx) hr₂
  split at hrun
  · cases hrun
  rename_i b' s₃ hr₃
  have hx₁₂ := Kept.Grows.trans hx₁ hx₂
  obtain ⟨hi₃, hx₃, hb'⟩ := hB (c + 1) s₂ B b' s₃ hi₂ (decodeE_ext hx₁₂.ext hb) hr₃
  have ht'₃ := decodeE_ext (Kept.Grows.trans hx₂ hx₃).ext ht'
  have hx'₃ := decodeE_ext hx₃.ext hx'
  exact walkRes_trans (Kept.Grows.trans hx₁₂ hx₃)
    (walk_intern_of hQ hi₃ (by simp [Store.KidsOK, ht'₃, hx'₃, hb'])
      (fun _ hin => mkLetE_spec hi₃.wf ht'₃ hx'₃ hb' hin) hrun)

theorem walk_desc_proj {S : Expr → Nat → Expr} {Q : Store → Prop} (hQ : WalkMono Q)
    {enter : Handle → Nat → WS → Option (Handle × WS)} {sn e : Handle} {i : Nat} {N : Name}
    {E : Expr} {c : Nat} {s : WS} {r : Handle} {s' : WS}
    (hE : WalkStepOK S Q enter e) (hi : HWalkInv S Q s)
    (hn : s.st.decodeN sn = some N) (he : s.st.decodeE e = some E)
    (hrun : (match enter e c s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')) = some (r, s')) :
    WalkRes S Q s (.proj N i (S E c)) r s' := by
  split at hrun
  · cases hrun
  rename_i e' s₁ hr₁
  obtain ⟨hi₁, hx₁, he'⟩ := hE c s E e' s₁ hi he hr₁
  have hn₁ := decodeN_ext hx₁.ext hn
  exact walkRes_trans hx₁
    (walk_intern_of hQ hi₁ (by simp [Store.KidsOK, hn₁, he'])
      (fun _ hin => mkProj_spec hi₁.wf hn₁ he' hin) hrun)

end ConLecheX86.Link
