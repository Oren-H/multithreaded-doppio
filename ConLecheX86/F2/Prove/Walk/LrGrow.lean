import ConLecheX86.F2.Roots.ExtKeepIntern
import ConLecheX86.F2.Flush.Below.Intern2Flags
import ConLecheX86.F2.Prove.Walk.LrTopF
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.F5c.LPModelT

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The second store is the first one grown, with the same declaration numbers and literal flags. -/
def Gr (a b : Store) : Prop := ConLecheX86.Prove.F11.ExtKeep.ExtTop b a ∧ ConLecheX86.Prove.F11.EnvKeepRead.DeclFlags b a

@[refl] theorem Gr.refl (a : Store) : Gr a a := ⟨ConLecheX86.Prove.F11.ExtKeep.ExtTop.refl a, rfl⟩

theorem Gr.trans {a b c : Store} (h1 : Gr a b) (h2 : Gr b c) : Gr a c :=
  ⟨ConLecheX86.Prove.F11.ExtKeep.ExtTop.trans h2.1 h1.1, ConLecheX86.Prove.F11.EnvKeepRead.DeclFlags.trans' h2.2 h1.2⟩

/-! ## The makers -/

theorem intern2_gr {st st' : Store} {v : Node} {r : Handle} (h : st.intern2 v = some (r, st')) : Gr st' st :=
  ⟨ConLecheX86.F2.Prove.F11.ExtKeep.intern_extTop h, ConLecheX86.F2.Prove.F11.EnvKeepRead.intern_flags2 h⟩

theorem internC2_gr {st st' : Store} {v : Node} {r : Handle} (h : st.internC2 v = some (r, st')) : Gr st' st :=
  ⟨ConLecheX86.F2.Prove.F11.ExtKeep.intern_extTopC2 h, ConLecheX86.F2.Prove.F11.EnvKeepRead.internC2_declFlags h⟩

theorem internE2_gr {st st' : Store} {v : NodeE} {r : Handle} (h : st.internE2 v = some (r, st')) : Gr st' st :=
  intern2_gr h

theorem internLsC2_gr {st st' : Store} {us : List Handle} {r : Handle} (h : st.internLsC2 us = some (r, st')) :
    Gr st' st := internC2_gr h

theorem mkApp2_gr {st st' : Store} {f a r : Handle} (h : st.mkApp2 f a = some (r, st')) : Gr st' st := intern2_gr h

theorem mkLam2_gr {st st' : Store} {ty b r : Handle} (h : st.mkLam2 ty b = some (r, st')) : Gr st' st := intern2_gr h

theorem mkForallE2_gr {st st' : Store} {ty b r : Handle} (h : st.mkForallE2 ty b = some (r, st')) : Gr st' st :=
  intern2_gr h

theorem mkLetE2_gr {st st' : Store} {ty x b r : Handle} (h : st.mkLetE2 ty x b = some (r, st')) : Gr st' st :=
  intern2_gr h

theorem mkProj2_gr {st st' : Store} {sn e r : Handle} {i : Nat} (h : st.mkProj2 sn i e = some (r, st')) : Gr st' st :=
  intern2_gr h

/-- The maker of the walks' state. -/
theorem wsIntern_gr {s s' : WS} {v : NodeE} {r : Handle} (h : s.internF2 v = some (r, s')) : Gr s'.st s.st := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eqF2 h
  exact (internE2_gr hin :)

/-! ## The substitution walk -/

section Rev

variable {args : Array Handle} {n : Nat}

theorem revEnter_of {k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instRevGoF2 memoNever args n k c d s = some (r, s') → Gr s'.st s.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (h : instRevEnterF2 memoNever args n k c d s = some (r, s')) :
    Gr s'.st s.st := by
  rw [instRevEnterF2] at h
  split at h
  · cases h; rfl
  · exact hgo _ _ _ _ h

theorem revBody_of {k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instRevGoF2 memoNever args n k c d s = some (r, s') → Gr s'.st s.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS}
    (h : (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) s else some (c, s)) = some (r, s')) :
    Gr s'.st s.st := by
  split at h
  · exact revEnter_of hgo h
  · cases h; rfl

/-- **The substitution walk keeps the name words.** -/
theorem rev_gr : ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
    instRevGoF2 memoNever args n k h d s = some (r, s') → Gr s'.st s.st := by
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
    · exact wsIntern_gr hrun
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
        exact ((wsIntern_gr hrun).trans (revEnter_of (ihh a ha) h2)).trans (revEnter_of (ihh f hf) h1)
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
        exact ((wsIntern_gr hrun).trans (revBody_of (ihh b hb) h2)).trans (revEnter_of (ihh ty ht) h1)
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
        exact ((wsIntern_gr hrun).trans (revBody_of (ihh b hb) h2)).trans (revEnter_of (ihh ty ht) h1)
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
          exact (((wsIntern_gr hrun).trans (revBody_of (ihh b hb) h3)).trans (revEnter_of (ihh x hx) h2)).trans
            (revEnter_of (ihh ty ht) h1)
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
      exact (wsIntern_gr hrun).trans (revEnter_of (ihh e he) h1)
    · cases hrun

theorem revEnterF2_gr {k c d : Nat} {s : WS} {r : Handle} {s' : WS}
    (h : instRevEnterF2 memoNever args n k c d s = some (r, s')) : Gr s'.st s.st := revEnter_of (rev_gr k c) h

theorem revEnter_gr {k d : Nat} {c r : Handle} {st st' : Store} (h : revEnter args n k c d st = some (r, st')) :
    Gr st' st := by
  unfold revEnter at h
  split at h
  · rename_i hs
    cases h
    exact (revEnterF2_gr hs :)
  · cases h

/-- The substitution walk over a range of the values. -/
theorem revRange_gr {st st' : Store} {e r : Handle} {i d : Nat} (h : instRevRangeWF2 memoNever st e args i n d = some (r, st')) :
    Gr st' st := by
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
      exact (rev_gr _ _ _ _ _ _ hs :)
    · cases h
  · cases h

end Rev

theorem revTop_gr {args : Array Handle} {h r : Handle} {st st' : Store} (hrun : revTop args h st = some (r, st')) :
    Gr st' st := revRange_gr hrun

/-! ## The level walk -/

section Levels

variable {ks us : List Handle}

/-- Levels put into a level. -/
theorem substLWF2_gr : ∀ (h : Handle) (st : Store) (r : Handle) (st' : Store), substLWF2 st ks us h = some (r, st') →
    Gr st' st := by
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
      exact (intern2_gr hrun).trans (ih u hu _ _ _ h1)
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
        exact ((intern2_gr hrun).trans (ih v hv _ _ _ h2)).trans (ih u hu _ _ _ h1)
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
        exact ((intern2_gr hrun).trans (ih v hv _ _ _ h2)).trans (ih u hu _ _ _ h1)
      · cases hrun
    · cases hrun
  · cases hrun; rfl

theorem substLsWF2_gr {st st' : Store} {l l' : List Handle} (h : substLsWF2 ks us st l = some (l', st')) :
    Gr st' st := by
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
    exact (ih hxs).trans (substLWF2_gr _ _ _ _ hx)

/-- Levels put into a list of levels. -/
theorem substLsNode_gr {h r : Handle} {st st' : Store} (hrun : substLsNodeWMkF2 st ks us h = some (r, st')) :
    Gr st' st := by
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def] at hrun
  split at hrun
  · cases hrun; rfl
  split at hrun
  · cases hrun
  split at hrun
  · cases hrun
  rename_i h1
  exact (internLsC2_gr hrun).trans (substLsWF2_gr h1)

theorem ilpIntern_gr {s s' : ILPS} {v : NodeE} {r : Handle} (h : s.internF2 v = some (r, s')) : Gr s'.st s.st :=
  internE2_gr (internF2_inv h).1

/-- The slot written at an arm's end leaves the store. -/
theorem ilpOut_gr {s0 : ILPS} {h : Handle} {X : Option (Handle × ILPS)} {r : Handle} {s' : ILPS}
    (hd : ∀ r s, X = some (r, s) → Gr s.st s0.st) (h : ilpOut h X = some (r, s')) : Gr s'.st s0.st := by
  cases X with
  | none => cases h
  | some p =>
    obtain ⟨r₁, s₁⟩ := p
    simp only [ilpOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hd r₁ s₁ rfl

/-- **The level walk keeps the name words.** -/
theorem instLPGoTF2_gr : ∀ (h : Handle) (s : ILPS) (r : Handle) (s' : ILPS), instLPGoTF2 ks us h s = some (r, s') →
    Gr s'.st s.st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ {s : ILPS} {r : Handle} {s' : ILPS}, instLPEnterTF2 ks us x s = some (r, s') →
      Gr s'.st s.st := by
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
    refine ilpOut_gr (fun r s' hd => ?_) hrun
    split at hd
    · cases hd
    rename_i h1
    exact (ilpIntern_gr hd).trans (substLWF2_gr _ _ _ _ h1)
  | const nm vs =>
    simp only [hh, hv] at hrun
    refine ilpOut_gr (fun r s' hd => ?_) hrun
    split at hd
    · cases hd
    rename_i h1
    exact (ilpIntern_gr hd).trans (substLsNode_gr h1)
  | fvar idx ty =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      refine ilpOut_gr (fun r s' hd => ?_) hrun
      split at hd
      · cases hd
      rename_i h1
      split at hd
      case isFalse => cases hd
      exact (ilpIntern_gr hd).trans (henter ty ht h1)
    · cases hrun
  | app f a =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        refine ilpOut_gr (fun r s' hd => ?_) hrun
        split at hd
        · cases hd
        rename_i h1
        split at hd
        · cases hd
        rename_i h2
        exact ((ilpIntern_gr hd).trans (henter a ha h2)).trans (henter f hf h1)
      · cases hrun
    · cases hrun
  | lam ty b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpOut_gr (fun r s' hd => ?_) hrun
        split at hd
        · cases hd
        rename_i h1
        split at hd
        · cases hd
        rename_i h2
        exact ((ilpIntern_gr hd).trans (henter b hb h2)).trans (henter ty ht h1)
      · cases hrun
    · cases hrun
  | forallE ty b =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpOut_gr (fun r s' hd => ?_) hrun
        split at hd
        · cases hd
        rename_i h1
        split at hd
        · cases hd
        rename_i h2
        exact ((ilpIntern_gr hd).trans (henter b hb h2)).trans (henter ty ht h1)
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
          refine ilpOut_gr (fun r s' hd => ?_) hrun
          split at hd
          · cases hd
          rename_i h1
          split at hd
          · cases hd
          rename_i h2
          split at hd
          · cases hd
          rename_i h3
          exact (((ilpIntern_gr hd).trans (henter b hb h3)).trans (henter x hx h2)).trans (henter ty ht h1)
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i he
      refine ilpOut_gr (fun r s' hd => ?_) hrun
      split at hd
      · cases hd
      rename_i h1
      exact (ilpIntern_gr hd).trans (henter e he h1)
    · cases hrun

/-- **The level walk at the top keeps the name words.** -/
theorem instLPWTF2_gr {p : MemoPolicy} {st st' : Store} {e r : Handle} (h : instLPWTF2 p st ks us e = some (r, st')) :
    Gr st' st := by
  unfold instLPWTF2 at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · rename_i hw
    cases h
    exact (instLPGoTF2_gr e _ _ _ hw :)
  · cases h

theorem lpGo_gr {c r : Handle} {st st' : Store} (h : lpGo ks us c st = some (r, st')) : Gr st' st := by
  unfold lpGo at h
  split at h
  · rename_i hw
    cases h
    exact (instLPGoTF2_gr c _ _ _ hw :)
  · cases h

end Levels

/-! ## The one walk, and the whole routine -/

section Go

variable {ks us : List Handle} {args : Array Handle} {n k : Nat}

theorem kid_gr {c r : Handle} {d : Nat} {st st' : Store}
    (hgo : ∀ (d : Nat) (st : Store) (r : Handle) (st' : Store), go ks us args n k c d st = some (r, st') → Gr st' st)
    (h : kid ks us args n k c d st = some (r, st')) : Gr st' st := by
  unfold kid at h
  split at h
  · split at h
    · exact lpGo_gr h
    · exact hgo _ _ _ _ h
  · exact revEnter_gr h

/-- **The one walk keeps the name words.** -/
theorem go_gr : ∀ (h : Handle) (d : Nat) (st : Store) (r : Handle) (st' : Store), go ks us args n k h d st = some (r, st') →
    Gr st' st := by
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
        exact ((mkApp2_gr hrun).trans (kid_gr (ih a ha) h2)).trans (kid_gr (ih f hf) h1)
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
        exact ((mkLam2_gr hrun).trans (kid_gr (ih b hb) h2)).trans (kid_gr (ih ty ht) h1)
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
        exact ((mkForallE2_gr hrun).trans (kid_gr (ih b hb) h2)).trans (kid_gr (ih ty ht) h1)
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
          exact (((mkLetE2_gr hrun).trans (kid_gr (ih b hb) h3)).trans (kid_gr (ih x hx) h2)).trans (kid_gr (ih ty ht) h1)
        · cases hrun
      · cases hrun
    · cases hrun
  · rename_i sn i e _
    split at hrun
    · rename_i he
      split at hrun
      · cases hrun
      rename_i h1
      exact (mkProj2_gr hrun).trans (kid_gr (ih e he) h1)
    · cases hrun
  · cases hrun

end Go

theorem twoTop_gr {ks us : List Handle} {args : Array Handle} {h r : Handle} {st st' : Store}
    (hrun : twoTop ks us args h st = some (r, st')) : Gr st' st := by
  unfold twoTop at hrun
  split at hrun
  · rename_i h1
    exact (revTop_gr hrun).trans (instLPWTF2_gr h1)
  · cases hrun

/-- **What `inst_lr` gives keeps the name words**, on every way. -/
theorem topF_gr {ph : Bool} {ks us : List Handle} {args : Array Handle} {h r : Handle} {st st' : Store}
    (hrun : topF ph ks us args h st = some (r, st')) : Gr st' st := by
  unfold topF at hrun
  split at hrun
  · exact revTop_gr hrun
  split at hrun
  · exact instLPWTF2_gr hrun
  split at hrun
  · exact twoTop_gr hrun
  split at hrun
  · exact revTop_gr hrun
  · exact go_gr _ _ _ _ _ hrun

end ConLecheX86.F2.Prove.Walk.Lr

/-- **What `inst_lr` gives is a store grown.** -/
theorem ConLecheX86.F2.Prove.Walk.Lr.topF_grow {ph : Bool} {ks us : List ConLecheX86.Model.Handle} {args : Array ConLecheX86.Model.Handle} {h r : ConLecheX86.Model.Handle}
    {st st' : ConLecheX86.Model.Store} (hrun : ConLecheX86.F2.Prove.Walk.Lr.topF ph ks us args h st = some (r, st')) : ConLecheX86.Prove.F11.ExtKeep.ExtTop st st' :=
  (ConLecheX86.F2.Prove.Walk.Lr.topF_gr hrun).1

/-- **What `inst_lr` does declares nothing.** -/
theorem ConLecheX86.F2.Prove.Walk.Lr.topF_declFlags {ph : Bool} {ks us : List ConLecheX86.Model.Handle} {args : Array ConLecheX86.Model.Handle} {h r : ConLecheX86.Model.Handle}
    {st st' : ConLecheX86.Model.Store} (hrun : ConLecheX86.F2.Prove.Walk.Lr.topF ph ks us args h st = some (r, st')) : ConLecheX86.Prove.F11.EnvKeepRead.DeclFlags st st' :=
  (ConLecheX86.F2.Prove.Walk.Lr.topF_gr hrun).2
