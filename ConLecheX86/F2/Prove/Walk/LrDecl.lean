import ConLecheX86.F2.Prove.Walk.LrTopF
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.F5c.LPModelT

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.View (intern2_fields internC2_fields)
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The makers -/

theorem intern2_decl {st st' : Store} {v : Node} {r : Handle} (h : st.intern2 v = some (r, st')) : st'.decl = st.decl :=
  (intern2_fields h).1

theorem internC2_decl {st st' : Store} {v : Node} {r : Handle} (h : st.internC2 v = some (r, st')) : st'.decl = st.decl :=
  (internC2_fields h).1

theorem internE2_decl {st st' : Store} {v : NodeE} {r : Handle} (h : st.internE2 v = some (r, st')) : st'.decl = st.decl :=
  intern2_decl h

theorem internLsC2_decl {st st' : Store} {us : List Handle} {r : Handle} (h : st.internLsC2 us = some (r, st')) :
    st'.decl = st.decl := internC2_decl h

theorem mkApp2_decl {st st' : Store} {f a r : Handle} (h : st.mkApp2 f a = some (r, st')) : st'.decl = st.decl := intern2_decl h

theorem mkLam2_decl {st st' : Store} {ty b r : Handle} (h : st.mkLam2 ty b = some (r, st')) : st'.decl = st.decl := intern2_decl h

theorem mkForallE2_decl {st st' : Store} {ty b r : Handle} (h : st.mkForallE2 ty b = some (r, st')) : st'.decl = st.decl :=
  intern2_decl h

theorem mkLetE2_decl {st st' : Store} {ty x b r : Handle} (h : st.mkLetE2 ty x b = some (r, st')) : st'.decl = st.decl :=
  intern2_decl h

theorem mkProj2_decl {st st' : Store} {sn e r : Handle} {i : Nat} (h : st.mkProj2 sn i e = some (r, st')) : st'.decl = st.decl :=
  intern2_decl h

/-- The maker of the walks' state. -/
theorem wsIntern_decl {s s' : WS} {v : NodeE} {r : Handle} (h : s.internF2 v = some (r, s')) : s'.st.decl = s.st.decl := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eqF2 h
  exact (internE2_decl hin :)

/-! ## The substitution walk -/

section Rev

variable {args : Array Handle} {n : Nat}

theorem revEnter_ofDecl {k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instRevGoF2 memoNever args n k c d s = some (r, s') → s'.st.decl = s.st.decl)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (h : instRevEnterF2 memoNever args n k c d s = some (r, s')) :
    s'.st.decl = s.st.decl := by
  rw [instRevEnterF2] at h
  split at h
  · cases h; rfl
  · exact hgo _ _ _ _ h

theorem revBody_ofDecl {k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instRevGoF2 memoNever args n k c d s = some (r, s') → s'.st.decl = s.st.decl)
    {d : Nat} {s : WS} {r : Handle} {s' : WS}
    (h : (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) s else some (c, s)) = some (r, s')) :
    s'.st.decl = s.st.decl := by
  split at h
  · exact revEnter_ofDecl hgo h
  · cases h; rfl

/-- **The substitution walk keeps the name words.** -/
theorem rev_decl : ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
    instRevGoF2 memoNever args n k h d s = some (r, s') → s'.st.decl = s.st.decl := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s r s' hrun
  rw [instRevGoF2] at hrun
  cases hv : s.st.viewE? h with
  | none => simp only [hv] at hrun; cases hrun
  | some v =>
  cases v with
  | bvar i =>
    simp only [hv] at hrun
    split at hrun
    · cases hrun; rfl
    split at hrun
    · rename_i hj
      split at hrun
      · split at hrun
        · cases hrun; rfl
        · split at hrun
          · cases hrun
          · rename_i r₁ s₁ hr₁
            cases hrun
            exact (ihk (i - d) hj _ d { s with memo := {} } _ s₁ hr₁ :)
      · cases hrun; rfl
    · exact wsIntern_decl hrun
  | fvar _ _ => simp only [hv] at hrun; cases hrun; rfl
  | sort _ => simp only [hv] at hrun; cases hrun; rfl
  | const _ _ => simp only [hv] at hrun; cases hrun; rfl
  | natLit _ => simp only [hv] at hrun; cases hrun; rfl
  | strLit _ => simp only [hv] at hrun; cases hrun; rfl
  | app f a =>
    simp only [hv, withMemo_never] at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((wsIntern_decl hrun).trans (revEnter_ofDecl (ihh a ha) h2)).trans (revEnter_ofDecl (ihh f hf) h1)
      · cases hrun
    · cases hrun
  | lam ty b =>
    simp only [hv, withMemo_never] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((wsIntern_decl hrun).trans (revBody_ofDecl (ihh b hb) h2)).trans (revEnter_ofDecl (ihh ty ht) h1)
      · cases hrun
    · cases hrun
  | forallE ty b =>
    simp only [hv, withMemo_never] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((wsIntern_decl hrun).trans (revBody_ofDecl (ihh b hb) h2)).trans (revEnter_ofDecl (ihh ty ht) h1)
      · cases hrun
    · cases hrun
  | letE ty x b =>
    simp only [hv, withMemo_never] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          split at hrun
          · cases hrun
          rename_i h1
          split at hrun
          · cases hrun
          rename_i h2
          split at hrun
          · cases hrun
          rename_i h3
          exact (((wsIntern_decl hrun).trans (revBody_ofDecl (ihh b hb) h3)).trans (revEnter_ofDecl (ihh x hx) h2)).trans
            (revEnter_ofDecl (ihh ty ht) h1)
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    simp only [hv, withMemo_never] at hrun
    split at hrun
    · rename_i he
      split at hrun
      · cases hrun
      rename_i h1
      exact (wsIntern_decl hrun).trans (revEnter_ofDecl (ihh e he) h1)
    · cases hrun

theorem revEnterF2_decl {k c d : Nat} {s : WS} {r : Handle} {s' : WS}
    (h : instRevEnterF2 memoNever args n k c d s = some (r, s')) : s'.st.decl = s.st.decl := revEnter_ofDecl (rev_decl k c) h

theorem revEnter_decl {k d : Nat} {c r : Handle} {st st' : Store} (h : revEnter args n k c d st = some (r, st')) :
    st'.decl = st.decl := by
  unfold revEnter at h
  split at h
  · rename_i hs
    cases h
    exact (revEnterF2_decl hs :)
  · cases h

/-- The substitution walk over a range of the values. -/
theorem revRange_decl {st st' : Store} {e r : Handle} {i d : Nat} (h : instRevRangeWF2 memoNever st e args i n d = some (r, st')) :
    st'.decl = st.decl := by
  unfold instRevRangeWF2 at h
  simp only at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · split at h
    · rename_i hs
      cases h
      exact (rev_decl _ _ _ _ _ _ hs :)
    · cases h
  · cases h

end Rev

/-! ## The level walk -/

section Levels

variable {ks us : List Handle}

/-- Levels put into a level. -/
theorem substLWF2_decl : ∀ (h : Handle) (st : Store) (r : Handle) (st' : Store), substLWF2 st ks us h = some (r, st') →
    st'.decl = st.decl := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st' hrun
  rw [substLWF2.eq_def] at hrun
  split at hrun
  · cases hrun; rfl
  split at hrun
  · cases hrun
  · cases hrun; rfl
  · split at hrun
    · rename_i u _ hu
      split at hrun
      · cases hrun
      rename_i h1
      exact (intern2_decl hrun).trans (ih u hu _ _ _ h1)
    · cases hrun
  · split at hrun
    · rename_i u v _ hu
      split at hrun
      · rename_i hv
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((intern2_decl hrun).trans (ih v hv _ _ _ h2)).trans (ih u hu _ _ _ h1)
      · cases hrun
    · cases hrun
  · split at hrun
    · rename_i u v _ hu
      split at hrun
      · rename_i hv
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((intern2_decl hrun).trans (ih v hv _ _ _ h2)).trans (ih u hu _ _ _ h1)
      · cases hrun
    · cases hrun
  · cases hrun; rfl

theorem substLsWF2_decl {st st' : Store} {l l' : List Handle} (h : substLsWF2 ks us st l = some (l', st')) :
    st'.decl = st.decl := by
  induction l generalizing st l' with
  | nil =>
    rw [ConLecheX86.F2.Prove.F5c.substLsW_nil] at h
    cases h; rfl
  | cons x xs ih =>
    rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons] at h
    split at h
    · cases h
    rename_i hx
    split at h
    · cases h
    rename_i hxs
    cases h
    exact (ih hxs).trans (substLWF2_decl _ _ _ _ hx)

/-- Levels put into a list of levels. -/
theorem substLsNode_decl {h r : Handle} {st st' : Store} (hrun : substLsNodeWMkF2 st ks us h = some (r, st')) :
    st'.decl = st.decl := by
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def] at hrun
  split at hrun
  · cases hrun; rfl
  split at hrun
  · cases hrun
  split at hrun
  · cases hrun
  rename_i h1
  exact (internLsC2_decl hrun).trans (substLsWF2_decl h1)

theorem ilpIntern_decl {s s' : ILPS} {v : NodeE} {r : Handle} (h : s.internF2 v = some (r, s')) : s'.st.decl = s.st.decl :=
  internE2_decl (internF2_inv h).1

/-- The slot written at an arm's end leaves the store. -/
theorem ilpOut_decl {s0 : ILPS} {h : Handle} {X : Option (Handle × ILPS)} {r : Handle} {s' : ILPS}
    (hd : ∀ r s, X = some (r, s) → s.st.decl = s0.st.decl) (h : ilpOut h X = some (r, s')) : s'.st.decl = s0.st.decl := by
  cases X with
  | none => cases h
  | some p =>
    obtain ⟨r₁, s₁⟩ := p
    simp only [ilpOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hd r₁ s₁ rfl

/-- **The level walk keeps the name words.** -/
theorem instLPGoTF2_decl : ∀ (h : Handle) (s : ILPS) (r : Handle) (s' : ILPS), instLPGoTF2 ks us h s = some (r, s') →
    s'.st.decl = s.st.decl := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ {s : ILPS} {r : Handle} {s' : ILPS}, instLPEnterTF2 ks us x s = some (r, s') →
      s'.st.decl = s.st.decl := by
    intro x hx s r s' hrun
    rw [instLPEnterTF2.eq_def] at hrun
    split at hrun
    · cases hrun; rfl
    · exact ih x hx s r s' hrun
  intro s r s' hrun
  rw [instLPGoTF2.eq_def] at hrun
  cases hh : s.hit h with
  | some r₀ => simp only [hh] at hrun; cases hrun; rfl
  | none =>
  cases hv : s.st.viewE? h with
  | none => simp only [hh, hv] at hrun; cases hrun
  | some v =>
  cases v with
  | bvar _ => simp only [hh, hv] at hrun; cases hrun; rfl
  | natLit _ => simp only [hh, hv] at hrun; cases hrun; rfl
  | strLit _ => simp only [hh, hv] at hrun; cases hrun; rfl
  | sort u =>
    simp only [hh, hv] at hrun
    refine ilpOut_decl (fun r s' hd => ?_) hrun
    split at hd
    · cases hd
    rename_i h1
    exact (ilpIntern_decl hd).trans (substLWF2_decl _ _ _ _ h1)
  | const nm vs =>
    simp only [hh, hv] at hrun
    refine ilpOut_decl (fun r s' hd => ?_) hrun
    split at hd
    · cases hd
    rename_i h1
    exact (ilpIntern_decl hd).trans (substLsNode_decl h1)
  | fvar idx ty =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      refine ilpOut_decl (fun r s' hd => ?_) hrun
      split at hd
      · cases hd
      rename_i h1
      split at hd
      · exact (ilpIntern_decl hd).trans (henter ty ht h1)
      · cases hd
    · cases hrun
  | app f a =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        refine ilpOut_decl (fun r s' hd => ?_) hrun
        split at hd
        · cases hd
        rename_i h1
        split at hd
        · cases hd
        rename_i h2
        exact ((ilpIntern_decl hd).trans (henter a ha h2)).trans (henter f hf h1)
      · cases hrun
    · cases hrun
  | lam ty b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpOut_decl (fun r s' hd => ?_) hrun
        split at hd
        · cases hd
        rename_i h1
        split at hd
        · cases hd
        rename_i h2
        exact ((ilpIntern_decl hd).trans (henter b hb h2)).trans (henter ty ht h1)
      · cases hrun
    · cases hrun
  | forallE ty b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpOut_decl (fun r s' hd => ?_) hrun
        split at hd
        · cases hd
        rename_i h1
        split at hd
        · cases hd
        rename_i h2
        exact ((ilpIntern_decl hd).trans (henter b hb h2)).trans (henter ty ht h1)
      · cases hrun
    · cases hrun
  | letE ty x b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          refine ilpOut_decl (fun r s' hd => ?_) hrun
          split at hd
          · cases hd
          rename_i h1
          split at hd
          · cases hd
          rename_i h2
          split at hd
          · cases hd
          rename_i h3
          exact (((ilpIntern_decl hd).trans (henter b hb h3)).trans (henter x hx h2)).trans (henter ty ht h1)
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i he
      refine ilpOut_decl (fun r s' hd => ?_) hrun
      split at hd
      · cases hd
      rename_i h1
      exact (ilpIntern_decl hd).trans (henter e he h1)
    · cases hrun

theorem lpGo_decl {c r : Handle} {st st' : Store} (h : lpGo ks us c st = some (r, st')) : st'.decl = st.decl := by
  unfold lpGo at h
  split at h
  · rename_i hw
    cases h
    exact (instLPGoTF2_decl c _ _ _ hw :)
  · cases h

end Levels

/-! ## The one walk, and the whole routine -/

section Go

variable {ks us : List Handle} {args : Array Handle} {n k : Nat}

theorem kid_decl {c r : Handle} {d : Nat} {st st' : Store}
    (hgo : ∀ (d : Nat) (st : Store) (r : Handle) (st' : Store), go ks us args n k c d st = some (r, st') → st'.decl = st.decl)
    (h : kid ks us args n k c d st = some (r, st')) : st'.decl = st.decl := by
  unfold kid at h
  split at h
  · split at h
    · exact lpGo_decl h
    · exact hgo _ _ _ _ h
  · exact revEnter_decl h

/-- **The one walk keeps the name words.** -/
theorem go_decl : ∀ (h : Handle) (d : Nat) (st : Store) (r : Handle) (st' : Store), go ks us args n k h d st = some (r, st') →
    st'.decl = st.decl := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d st r st' hrun
  rw [go.eq_def] at hrun
  split at hrun
  · rename_i f a _
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((mkApp2_decl hrun).trans (kid_decl (ih a ha) h2)).trans (kid_decl (ih f hf) h1)
      · cases hrun
    · cases hrun
  · rename_i ty b _
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((mkLam2_decl hrun).trans (kid_decl (ih b hb) h2)).trans (kid_decl (ih ty ht) h1)
      · cases hrun
    · cases hrun
  · rename_i ty b _
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        split at hrun
        · cases hrun
        rename_i h1
        split at hrun
        · cases hrun
        rename_i h2
        exact ((mkForallE2_decl hrun).trans (kid_decl (ih b hb) h2)).trans (kid_decl (ih ty ht) h1)
      · cases hrun
    · cases hrun
  · rename_i ty x b _
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          split at hrun
          · cases hrun
          rename_i h1
          split at hrun
          · cases hrun
          rename_i h2
          split at hrun
          · cases hrun
          rename_i h3
          exact (((mkLetE2_decl hrun).trans (kid_decl (ih b hb) h3)).trans (kid_decl (ih x hx) h2)).trans (kid_decl (ih ty ht) h1)
        · cases hrun
      · cases hrun
    · cases hrun
  · rename_i sn i e _
    split at hrun
    · rename_i he
      split at hrun
      · cases hrun
      rename_i h1
      exact (mkProj2_decl hrun).trans (kid_decl (ih e he) h1)
    · cases hrun
  · cases hrun

end Go

end ConLecheX86.F2.Prove.Walk.Lr
