import ConLecheX86.M4a.TopLink
import DoppioPar.Recombine

/-!
# The fold of one worker, in the working model

The release's fold (`fold`, and `FoldF` with its flushes) sends every record through `declStep`. A worker with the range
`[lo, hi)` sees only the first `hi` records, and the first `lo` of them go through `declStep` with another function in the
place of the check by kind, `rec`: it writes most records down unchecked (`DoppioParModel/Record.lean` has the one of the
assembly). The two gates of `String`, the reserved names and the facts of the environment are asked of every record, as in
the assembly: `decl_step` and `decl_gate` are the release's.

`rangeFold_claim` says what such a fold's end means: `WorkerClaimJ`. It holds over any parts of the model for which the
release has its links (`Links`) and for which `rec` keeps the views where con-leche accepts the record (`RecordLaw`).
-/

open ConLeche ConLecheX86.Model ConLecheX86.Link

namespace Doppio.Par

/-- The model's parts with another function in the place of the check by kind. -/
abbrev withKind (P : Parts) (rec : P.Rec → WM P.St Unit) : Parts := { P with kind := rec }

/-- **One record of a worker**: recorded by `rec` before the range (`before`), checked as in the release otherwise. -/
def rangeStep (P : Parts) (rec : P.Rec → WM P.St Unit) (before : Prop) [Decidable before] (r : P.Rec) : WM P.St Unit :=
  if before then declStep (withKind P rec) r else declStep P r

/-- **The fold of a worker whose range starts at `lo`**, with flush steps, from `(σ0, g0)`. It is `FoldF` of the release
(`ConLecheX86/Cap16/DrvFoldF.lean`) with `rangeStep` for `declStep`: the record at place `k` is before the range if
`k < lo`. The assembly counts `lo` down at the place 2560 of its state instead. `G` is the layout beside the model's state,
`Grows` how a record changes it, `Fl` a flush. -/
inductive RangeFold (P : Parts) (rec : P.Rec → WM P.St Unit) {G : Type} (Grows Fl : P.St → G → P.St → G → Prop)
    (lo : Nat) (σ0 : P.St) (g0 : G) : List P.Rec → P.St → G → Prop
  | nil : RangeFold P rec Grows Fl lo σ0 g0 [] σ0 g0
  | step {rs : List P.Rec} {σ σ' : P.St} {g g' : G} (r : P.Rec) :
      RangeFold P rec Grows Fl lo σ0 g0 rs σ g → rangeStep P rec (rs.length < lo) r σ = .ok ((), σ') → Grows σ g σ' g' →
      RangeFold P rec Grows Fl lo σ0 g0 (rs ++ [r]) σ' g'
  | flush {rs : List P.Rec} {σ σ' : P.St} {g g' : G} :
      RangeFold P rec Grows Fl lo σ0 g0 rs σ g → Fl σ g σ' g' → RangeFold P rec Grows Fl lo σ0 g0 rs σ' g'

variable {P : Parts} {V : Views P} {rec : P.Rec → WM P.St Unit} {J : Env → Prop} {G : Type}
  {Grows Fl : P.St → G → P.St → G → Prop} {Lv : P.St → G → P.Rec → Prop}

/-- **What the recording function has to keep**: where con-leche accepts the record, with an environment that has the
property `J`, the state behind the record denotes con-leche's environment and every record still denotes the same. And
the invariant of the state gives `J`. -/
structure RecordLaw (P : Parts) (V : Views P) (rec : P.Rec → WM P.St Unit) (J : Env → Prop) : Prop where
  step : ∀ {σ σ' : P.St} {x : P.Rec} {E' : Env},
    V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → declStep (withKind P rec) x σ = .ok ((), σ') →
    checkDecl .verified (pureOps .verified) (V.pinsOf σ) (V.envOf σ) (V.declOf σ x) = .ok E' → J E' →
      V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧ V.envOf σ' = E' ∧
        ∀ y, V.RecOk σ y → V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y
  inv : ∀ {σ : P.St}, V.Inv σ → J (V.envOf σ)

/-- **The law from the check by kind**: it is enough that `rec`, where it accepts, either keeps the views in the sense of
the law or did what the release's check by kind does. -/
theorem recordLaw_of (L : Links P V)
    (hrec : ∀ {σ σ' : P.St} {x : P.Rec} {E' : Env},
      V.Inv σ → PinsNoStr (V.pinsOf σ) → V.RecOk σ x → rec x σ = .ok ((), σ') → P.basisOk σ x = some true →
      P.factsOk σ σ' x = true → checkDeclKind (pureOps .verified) (V.pinsOf σ) (V.envOf σ) (V.declOf σ x) = .ok E' →
      J E' →
        (V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ ∧ V.envOf σ' = E' ∧
          ∀ y, V.RecOk σ y → V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y) ∨
        P.kind x σ = .ok ((), σ'))
    (hinv : ∀ {σ : P.St}, V.Inv σ → J (V.envOf σ)) : RecordLaw P V rec J where
  inv := hinv
  step := by
    intro σ σ' x E' hI hp hx h hE hJ
    obtain ⟨σ₁, hg, hk, ha, hb, hf⟩ := declStep_inv h
    obtain ⟨hI₁, hp₁, he₁, hfr₁, -⟩ := L.gateBefore hI hp hx hg
    obtain ⟨hx₁, hd₁⟩ := hfr₁ x hx
    have hpn₁ : PinsNoStr (V.pinsOf σ₁) := by rw [hp₁]; exact hp
    have hkE := (checkDecl_inv hE).1
    rw [← hp₁, ← he₁, ← hd₁] at hkE
    rcases hrec hI₁ hpn₁ hx₁ hk hb hf hkE hJ with ⟨hI', hp', he', hfr⟩ | hfull
    · refine ⟨hI', hp'.trans hp₁, he', fun y hy => ?_⟩
      obtain ⟨hy₁, hdy₁⟩ := hfr₁ y hy
      obtain ⟨hy', hdy'⟩ := hfr y hy₁
      exact ⟨hy', hdy'.trans hdy₁⟩
    · have hs : declStep P x σ = .ok ((), σ') := declStep_of hg hfull ha hb hf
      obtain ⟨hchk, hI', hp', hfr⟩ := declStep_link L hI hp hx hs
      exact ⟨hI', hp', Except.ok.inj (hchk.symm.trans hE), hfr⟩

/-- **What a flush has to keep** (`FlushKeep` of the release, `ConLecheX86/Prove/F9/FoldFLink.lean`): the invariant, the
environment, the pins, and what every live record denotes. -/
def KeepsViews (V : Views P) (Lv : P.St → G → P.Rec → Prop) (Fl : P.St → G → P.St → G → Prop) : Prop :=
  ∀ (σ : P.St) (g : G) (σ' : P.St) (g' : G), V.Inv σ → Fl σ g σ' g' →
    V.Inv σ' ∧ V.envOf σ' = V.envOf σ ∧ V.pinsOf σ' = V.pinsOf σ ∧
      ∀ y, Lv σ g y → V.RecOk σ y → Lv σ' g' y ∧ V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y

/-- **Every record stays live over a record of the worker** (`LvStep` of the release, for both kinds of step). -/
def LiveStep (P : Parts) (rec : P.Rec → WM P.St Unit) (Grows : P.St → G → P.St → G → Prop)
    (Lv : P.St → G → P.Rec → Prop) : Prop :=
  ∀ (before : Prop) [Decidable before] (σ : P.St) (g : G) (σ' : P.St) (g' : G) (y x : P.Rec), Lv σ g y →
    rangeStep P rec before x σ = .ok ((), σ') → Grows σ g σ' g' → Lv σ' g' y

/-- **The induction over the fold.** The records `rs` that are done are the beginning of the whole list `R`. First: the
claim holds for each of them that is not before the range. Second: if the records done are in order (`PrefixOk`), then the
state denotes the environment that they install, and every record of `R` denotes what it did. -/
theorem rangeFold_link (L : Links P V) (hR : RecordLaw P V rec J) (hLs : LiveStep P rec Grows Lv)
    (hF : KeepsViews V Lv Fl) {lo : Nat} {σ0 : P.St} {g0 : G} {R rs : List P.Rec} {σ : P.St} {g : G}
    (h : RangeFold P rec Grows Fl lo σ0 g0 rs σ g) (hI : V.Inv σ0) (hp : PinsNoStr (V.pinsOf σ0))
    (he : V.envOf σ0 = Env.empty) (hrs : ∀ y ∈ R, Lv σ0 g0 y ∧ V.RecOk σ0 y) :
    rs <+: R →
      WorkerClaimJ (V.pinsOf σ0) J (R.map (V.declOf σ0)) (fun k => lo ≤ k ∧ k < rs.length) ∧
      (PrefixOk (V.pinsOf σ0) J (R.map (V.declOf σ0)) rs.length →
        V.Inv σ ∧ V.pinsOf σ = V.pinsOf σ0 ∧ V.envOf σ = envAt (R.map (V.declOf σ0)) rs.length ∧
          ∀ y ∈ R, Lv σ g y ∧ V.RecOk σ y ∧ V.declOf σ y = V.declOf σ0 y) := by
  induction h with
  | nil =>
    intro _
    exact ⟨fun k _ hk => absurd hk.2 (Nat.not_lt_zero k), fun _ => ⟨hI, rfl, he, fun y hy => ⟨(hrs y hy).1, (hrs y hy).2, rfl⟩⟩⟩
  | @step rs σ σ' g g' r _ hs hg ih =>
    intro hsub
    obtain ⟨hclaim, hstate⟩ := ih ((List.prefix_append rs [r]).trans hsub)
    obtain ⟨tl, rfl⟩ := hsub
    generalize hRdef : rs ++ [r] ++ tl = R at *
    have hn : rs.length < (R.map (V.declOf σ0)).length := by
      rw [← hRdef]; simp only [List.length_map, List.length_append, List.length_singleton]; omega
    have hget : (R.map (V.declOf σ0))[rs.length] = V.declOf σ0 r := by
      simp only [← hRdef, List.getElem_map, List.append_assoc,
        Nat.le_refl, List.getElem_append_right, Nat.sub_self, List.singleton_append, List.getElem_cons_zero]
    have hrR : r ∈ R := by rw [← hRdef]; simp
    have hlen : (rs ++ [r]).length = rs.length + 1 := by simp
    -- the checked step, where the records before it are in order
    have hfull : ¬ rs.length < lo → PrefixOk (V.pinsOf σ0) J (R.map (V.declOf σ0)) rs.length →
        checkDecl .verified (pureOps .verified) (V.pinsOf σ0) (envAt (R.map (V.declOf σ0)) rs.length)
            (R.map (V.declOf σ0))[rs.length] = .ok (V.envOf σ') ∧ V.Inv σ' ∧ V.pinsOf σ' = V.pinsOf σ0 ∧
          ∀ y ∈ R, V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ0 y := by
      intro hlo hok
      obtain ⟨hIσ, hpins, henv, hrec⟩ := hstate hok
      obtain ⟨-, hrOk, hrD⟩ := hrec r hrR
      rw [rangeStep, ite_eq_right hlo] at hs
      obtain ⟨hchk, hI', hpins', hfr⟩ := declStep_link L hIσ (by rw [hpins]; exact hp) hrOk hs
      rw [hpins, henv, hrD] at hchk
      refine ⟨by rw [hget]; exact hchk, hI', hpins'.trans hpins, fun y hy => ?_⟩
      obtain ⟨-, hOky, hDy⟩ := hrec y hy
      obtain ⟨h1, h2⟩ := hfr y hOky
      exact ⟨h1, h2.trans hDy⟩
    refine ⟨fun k hk hown hok => ?_, fun hok => ?_⟩
    · rw [hlen] at hown
      by_cases hlt : k < rs.length
      · exact hclaim k hk ⟨hown.1, hlt⟩ hok
      · obtain rfl : k = rs.length := by omega
        obtain ⟨hchk, hI', -, -⟩ := hfull (by omega) hok
        exact ⟨_, hchk, hR.inv hI'⟩
    · rw [hlen] at hok ⊢
      obtain ⟨hok0, hchk⟩ := hok.pred hn
      obtain ⟨hIσ, hpins, henv, hrec⟩ := hstate hok0
      have hlive : ∀ y ∈ R, Lv σ' g' y := fun y hy =>
        hLs (rs.length < lo) σ g σ' g' y r (hrec y hy).1 hs hg
      by_cases hlo : rs.length < lo
      · obtain ⟨-, hrOk, hrD⟩ := hrec r hrR
        rw [rangeStep, ite_eq_left hlo] at hs
        rw [hget] at hchk
        obtain ⟨hI', hpins', henv', hfr⟩ := hR.step hIσ (by rw [hpins]; exact hp) hrOk hs
          (by rw [hpins, henv, hrD]; exact hchk) (hok.envs _ (Nat.le_refl _))
        refine ⟨hI', hpins'.trans hpins, henv', fun y hy => ?_⟩
        obtain ⟨-, hOky, hDy⟩ := hrec y hy
        obtain ⟨h1, h2⟩ := hfr y hOky
        exact ⟨hlive y hy, h1, h2.trans hDy⟩
      · obtain ⟨hchk', hI', hpins', hfr⟩ := hfull hlo hok0
        exact ⟨hI', hpins', Except.ok.inj (hchk'.symm.trans hchk), fun y hy => ⟨hlive y hy, hfr y hy⟩⟩
  | @flush rs σ σ' g g' _ hfl ih =>
    intro hsub
    obtain ⟨hclaim, hstate⟩ := ih hsub
    refine ⟨hclaim, fun hok => ?_⟩
    obtain ⟨hIσ, hpins, henv, hrec⟩ := hstate hok
    obtain ⟨hI', henv', hpins', hk⟩ := hF σ g σ' g' hIσ hfl
    refine ⟨hI', hpins'.trans hpins, henv'.trans henv, fun y hy => ?_⟩
    obtain ⟨hLy, hOky, hDy⟩ := hrec y hy
    obtain ⟨h1, h2, h3⟩ := hk y hLy hOky
    exact ⟨h1, h2, h3.trans hDy⟩

/-- **What the end of a worker's fold means.** The fold went over the first `hi` records of `R` and gave up at none. Then
the worker's claim holds for the places `lo ≤ k < hi` of what the records of `R` denote. -/
theorem rangeFold_claim (L : Links P V) (hR : RecordLaw P V rec J) (hLs : LiveStep P rec Grows Lv)
    (hF : KeepsViews V Lv Fl) {lo hi : Nat} {σ0 : P.St} {g0 : G} {R : List P.Rec} {σ : P.St} {g : G}
    (h : RangeFold P rec Grows Fl lo σ0 g0 (R.take hi) σ g) (hI : V.Inv σ0) (hp : PinsNoStr (V.pinsOf σ0))
    (he : V.envOf σ0 = Env.empty) (hrs : ∀ y ∈ R, Lv σ0 g0 y ∧ V.RecOk σ0 y) :
    WorkerClaimJ (V.pinsOf σ0) J (R.map (V.declOf σ0)) (fun k => lo ≤ k ∧ k < hi) := fun k hk hown =>
  (rangeFold_link L hR hLs hF h hI hp he hrs (List.take_prefix hi R)).1 k hk
    ⟨hown.1, by rw [List.length_take]; rw [List.length_map] at hk; have := hown.2; omega⟩

end Doppio.Par
