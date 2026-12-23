import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.M4a.TopLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.Decl (Iface)

namespace ConLecheX86.Prove.F9.Decl.Cap16Fold

structure ViewKeep {P : Parts} {G : Type} (V : Views P) (Lv : P.St → G → P.Rec → Prop) (σ : P.St) (g : G)
    (σ' : P.St) (g' : G) : Prop where
  inv : V.Inv σ'
  env : V.envOf σ' = V.envOf σ
  pins : V.pinsOf σ' = V.pinsOf σ
  recs : ∀ y, Lv σ g y → V.RecOk σ y → Lv σ' g' y ∧ V.RecOk σ' y ∧ V.declOf σ' y = V.declOf σ y

section
variable (I : Iface) (V : Views I.P) (Lv : I.P.St → I.G → I.P.Rec → Prop)
  (Fl : I.P.St → I.G → I.P.St → I.G → Prop)

/-- **The record law of `Lv`**: an accepted record step (with its layout grown) keeps every record in `Lv`. -/
def LvStep : Prop :=
  ∀ (σ : I.P.St) (g : I.G) (σ' : I.P.St) (g' : I.G) (y x : I.P.Rec), Lv σ g y →
    declStep I.P x σ = .ok ((), σ') → I.Grows σ g σ' g' → Lv σ' g' y

/-- **THE KEEP-LAW of the flush relation `Fl`**: from a state with the invariant, every flush step keeps the
views (`ViewKeep`). -/
def FlushKeep : Prop :=
  ∀ (σ : I.P.St) (g : I.G) (σ' : I.P.St) (g' : I.G), V.Inv σ → Fl σ g σ' g' → ViewKeep V Lv σ g σ' g'

end

variable {I : Iface} {V : Views I.P} {Lv : I.P.St → I.G → I.P.Rec → Prop}
  {Fl : I.P.St → I.G → I.P.St → I.G → Prop}

/-- **A fold with flush steps is a pure run**: from `σ0` with the invariant, over records of a list `R` that
are in `Lv` and decode at `σ0`, a `FoldF` run of `rs ⊆ R` is a `PureRun` at `σ0`'s pins over the records'
decodes at `σ0`, from `envOf σ0` to the end state's; the end state keeps the invariant, the pins and every
record of `R` (in `Lv`, decodable, the same decode). -/
theorem foldF_link (L : Links I.P V) (hLs : LvStep I Lv) (hF : FlushKeep I V Lv Fl)
    {σ0 : I.P.St} {g0 : I.G} {R rs : List I.P.Rec} {σ : I.P.St} {g : I.G}
    (h : FoldF I Fl σ0 g0 rs σ g) (hI : V.Inv σ0) (hp : PinsNoStr (V.pinsOf σ0)) (hR : ∀ y ∈ R, Lv σ0 g0 y ∧ V.RecOk σ0 y) :
    (∀ x ∈ rs, x ∈ R) →
      PureRun (V.pinsOf σ0) (rs.map (V.declOf σ0)) (V.envOf σ0) (V.envOf σ) ∧ V.Inv σ ∧
        V.pinsOf σ = V.pinsOf σ0 ∧ ∀ y ∈ R, Lv σ g y ∧ V.RecOk σ y ∧ V.declOf σ y = V.declOf σ0 y := by
  induction h with
  | nil =>
    intro _
    exact ⟨.nil _, hI, rfl, fun y hy => ⟨(hR y hy).1, (hR y hy).2, rfl⟩⟩
  | @step rs σ σ' g g' r _ hd hg ih =>
    intro hsub
    obtain ⟨hrun, hIσ, hpins, hrec⟩ := ih (fun x hx => hsub x (List.mem_append_left _ hx))
    have hrR : r ∈ R := hsub r (List.mem_append_right _ (List.mem_singleton_self r))
    obtain ⟨-, hrOk, hrDecl⟩ := hrec r hrR
    obtain ⟨hchk, hI', hpins', hfr⟩ := declStep_link L hIσ (by rw [hpins]; exact hp) hrOk hd
    refine ⟨?_, hI', hpins'.trans hpins, fun y hy => ?_⟩
    · rw [List.map_append, List.map_singleton]
      refine PureRun.append hrun (.cons ?_ (.nil _))
      rw [← hpins, ← hrDecl]
      exact hchk
    · obtain ⟨hLy, hOky, hDy⟩ := hrec y hy
      obtain ⟨hOk', hD'⟩ := hfr y hOky
      exact ⟨hLs σ g σ' g' y r hLy hd hg, hOk', hD'.trans hDy⟩
  | @flush rs σ σ' g g' _ _ hfl ih =>
    intro hsub
    obtain ⟨hrun, hIσ, hpins, hrec⟩ := ih hsub
    have hk := hF σ g σ' g' hIσ hfl
    refine ⟨by rw [hk.env]; exact hrun, hk.inv, hk.pins.trans hpins, fun y hy => ?_⟩
    obtain ⟨hLy, hOky, hDy⟩ := hrec y hy
    obtain ⟨hL', hOk', hD'⟩ := hk.recs y hLy hOky
    exact ⟨hL', hOk', hD'.trans hDy⟩

theorem acceptT_of_links (L : Links I.P V) (hLs : LvStep I Lv) (hF : FlushKeep I V Lv Fl)
    {b pb : ByteArray} {σ σt : I.P.St} {rs : List I.P.Rec} {g0 : I.G} {σn : I.P.St} {gn : I.G}
    (hfront : I.P.front b pb = .ok (σ, rs)) (hp : PinsNoStr (V.pinsOf σt))
    (hT : V.Inv σ → (∀ x ∈ rs, V.RecOk σ x) →
      V.Inv σt ∧ V.envOf σt = V.envOf σ ∧
        ∀ x ∈ rs, Lv σt g0 x ∧ V.RecOk σt x ∧ V.declOf σt x = V.declOf σ x)
    (hfold : FoldF I Fl σt g0 rs σn gn) : ConLecheX86.Check.PureAccepts b := by
  obtain ⟨hI, henv, hrs, r, pre, hparse, hprep⟩ := L.front hfront
  obtain ⟨hIt, henvt, hrst⟩ := hT hI hrs
  obtain ⟨hrun, -, -, -⟩ := foldF_link L hLs hF hfold hIt hp (R := rs)
    (fun y hy => ⟨(hrst y hy).1, (hrst y hy).2.1⟩) (fun x hx => hx)
  have hmap : rs.map (V.declOf σt) = rs.map (V.declOf σ) :=
    List.map_congr_left fun y hy => (hrst y hy).2.2
  rw [hmap, hprep, henvt, henv] at hrun
  exact ⟨V.pinsOf σt, pre, r, _, hparse, PureRun.checkDeclsPure hrun⟩

end ConLecheX86.Prove.F9.Decl.Cap16Fold
