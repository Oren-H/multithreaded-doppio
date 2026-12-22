module

public import ConLecheX86.F2.Models.AliasMk
public import ConLecheX86.M5.Grows
public import ConLecheX86.M5.LinkEntries

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model

/-- `substLsNodeW` with the maker call through the alias. -/
def substLsNodeWMk (st : Store) (ks us : List Handle) (ush : Handle) : Option (Handle × Store) :=
  if !st.hasLP ush then some (ush, st) else
  match st.viewLs? ush with
  | none => none
  | some hs =>
    match substLsW ks us st hs with
    | none => none
    | some (hs', st) => st.internLsMk hs'

end ConLecheX86.Model

namespace ConLecheX86.Model.Parse

open ConLeche.Frontend

/-- `nameEntry` with the string maker through the alias. -/
def nameEntryMk (p : PState) (i : Nat) : NameRec → Except Exit PState
  | .str pre s => do
    nextId p.names i
    let hp ← lk p.names pre
    let (hs, st₁) ← liftO (p.st.internSMk s)
    let (h, st₂) ← liftO (st₁.mkNStr hp hs)
    pure { p with st := st₂, names := p.names.push h }
  | .num pre k => do
    nextId p.names i
    let hp ← lk p.names pre
    let (h, st₁) ← liftO (p.st.mkNNum hp k)
    pure { p with st := st₁, names := p.names.push h }

end ConLecheX86.Model.Parse

namespace ConLecheX86.Model.Red

/-- `natLitToCtor` with the predecessor literal through the alias. -/
def natLitToCtorMk (n : Nat) : RM Handle :=
  match n with
  | 0 => const0 natZeroName
  | k + 1 => do
    let s ← const0 natSuccName
    let l ← mkEMk (.natLit k)
    mkApp s l

end ConLecheX86.Model.Red

namespace ConLecheX86.Link

open ConLecheX86.Model.Store

theorem grows_internLsMk {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF) (hd : st.decodeLList hs = some lus) (hi : st.internLsMk hs = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  have h3 := internLsMk_spec hwf hd hi
  exact ⟨h3.1, Kept.internMk_grows (v := .ls hs) hwf hk hi, h3.2.2⟩

theorem substLsNodeWMk_spec {ks us : List Handle} {Ks : List Name} {Us : List Level}
    {ush : Handle} {Vs : List Level} {st : Store} {r : Handle} {st' : Store}
    (hwf : st.WF) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hd : st.decodeLs ush = some Vs) (hrun : substLsNodeWMk st ks us ush = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeLs r = some (Vs.map (Level.subst Ks Us)) := by
  unfold substLsNodeWMk at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    have hp : Vs.any Level.hasParam = false := by
      rw [← hasLP_specLs hwf hd]; simpa using hcut
    exact ⟨hwf, Kept.Grows.refl _, by rw [map_subst_eq_self hp]; exact hd⟩
  · obtain ⟨hs, hv, _, hl⟩ := decodeLs_inv hd
    simp only [hv] at hrun
    split at hrun
    · cases hrun
    · rename_i hs' st₁ hr₁
      obtain ⟨hwf₁, hx₁, hl'⟩ := substLsW_spec hs Vs st hs' st₁ hwf hks hus hl hr₁
      obtain ⟨hwf₂, hx₂, hd₂⟩ := grows_internLsMk hwf₁ hl' hrun
      exact ⟨hwf₂, hx₁.trans hx₂, hd₂⟩

theorem substLsNodeWMk_spec_ext {ks us : List Handle} {Ks : List Name} {Us : List Level}
    {ush : Handle} {Vs : List Level} {st : Store} {r : Handle} {st' : Store}
    (hwf : st.WF) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hd : st.decodeLs ush = some Vs) (hrun : substLsNodeWMk st ks us ush = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLs r = some (Vs.map (Level.subst Ks Us)) :=
  have h3 := substLsNodeWMk_spec hwf hks hus hd hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

end ConLecheX86.Link

namespace ConLecheX86.Link

open Std.WP
open scoped Lean.Order

namespace IP

variable {P env : Env} {fe : EnvV}

theorem mkEMk_runs {s₀ : RState} {v : NodeE} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK (.e v)) :
    RunsA P env fe s₀ (Red.mkEMk v) (fun st h => s₀.store.internMk (.e v) = some (h, st)) :=
  internMk_runs hs hk

theorem mkNatLitMk_runs {s₀ : RState} {n : Nat} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.mkEMk (.natLit n)) (fun st h => st.decodeE h = some (.lit (.natVal n))) :=
  runs_mono (mkEMk_runs (v := .natLit n) hs trivial) fun _ _ _ hi => (mkNatLitMk_spec hs.wf hi).2.2

theorem natLitToCtorMk_runs {s₀ : RState} {n : Nat} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.natLitToCtorMk n) (fun st h => st.decodeE h = some (natLitToConstructor n)) := by
  cases n with
  | zero => exact const0_runs hs
  | succ k =>
    unfold Red.natLitToCtorMk
    refine runs_bind (const0_runs hs) fun c s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (mkNatLitMk_runs hs₁) fun l s₂ hs₂ hx₂ hd₂ => ?_
    exact mkApp_runs hs₂ (decodeE_ext hx₂ hd₁) hd₂

end IP

end ConLecheX86.Link

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Store
open ConLecheX86.Link.Kept

namespace Grow

open Entries

/-- `Grow.intern_step` at the alias. -/
theorem internMk_step {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.internMk v = some (h, st')) : st'.WF ∧ Kept.Grows st st' ∧ st'.Decodes h v :=
  intern_step hwf hk hi

/-- `nameEntry_grows` at the alias. -/
theorem nameEntryMk_grows {p p' : PState} {i : Nat} {r : NameRec} (hp : Inv p)
    (he : nameEntryMk p i r = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  cases r with
  | str pre x =>
    simp only [nameEntryMk, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, hpr, hpre, ⟨hs, st₁⟩, h1, ⟨h, st₂⟩, h2, rfl⟩ := he
    obtain ⟨w1, g1, -⟩ := internMk_step (v := .s x) hp.wf trivial h1
    obtain ⟨-, -, d1⟩ := internSMk_spec hp.wf h1
    have hk : st₁.KidsOK (.n (.str hpr hs)) :=
      ⟨isSome_mono (d₁ := p.st.decodeN) (d₂ := st₁.decodeN) (fun _ _ => decodeN_ext g1.ext)
        (dec_of_get hp.names hpre), by rw [d1]; rfl⟩
    obtain ⟨w2, g2, d2⟩ := intern_step w1 hk h2
    have g := g1.trans g2
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w2 g
    exact ⟨⟨w2, allDec_push hN d2, hL, hE⟩, g⟩
  | num pre k =>
    simp only [nameEntryMk, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, _, hpr, hpre, ⟨h, st₁⟩, h1, rfl⟩ := he
    have hk : p.st.KidsOK (.n (.num hpr k)) := dec_of_get hp.names hpre
    obtain ⟨w1, g1, d1⟩ := intern_step hp.wf hk h1
    obtain ⟨hN, hL, hE⟩ := inv_ext hp w1 g1
    exact ⟨⟨w1, allDec_push hN d1, hL, hE⟩, g1⟩

end Grow

open Entries

/-- `nameLink` at the alias, stated unfolded. -/
theorem nameLinkMk : ∀ (p p' : PState) (s : StateD) (i : Nat) (r : NameRec), Rel p s →
    nameEntryMk p i r = .ok p' → ∃ s', parseNameEntryD s i r = .ok s' ∧ Rel p' s' ∧ p.st ≤ p'.st := by
  intro p p' s i r hr he
  cases r with
  | str pre x =>
    simp only [nameEntryMk, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hp, hpre, ⟨hs, st₁⟩, h1, ⟨h, st₂⟩, h2, rfl⟩ := he
    obtain ⟨np, hget, hdp⟩ := tbl_lookup hr.names hr.namesDec hpre
    obtain ⟨w1, x1, d1⟩ := internSMk_spec hr.wf h1
    obtain ⟨w2, x2, d2⟩ := mkNStr_spec w1 (decodeN_ext x1 hdp) d1 h2
    have hx : p.st ≤ st₂ := x1.trans x2
    have hr' := relExt p s st₂ hr w2 hx
    obtain ⟨hn, hnd⟩ := tbl_push hr'.names hr'.namesDec d2
    subst hi
    refine ⟨{ s with names := s.names.insert p.names.size (Name.str np x) }, ?_,
      ⟨w2, hn, hnd, hr'.levels, hr'.levelsDec, hr'.exprs, hr'.exprsDec, hr'.decls⟩, hx⟩
    simp only [parseNameEntryD, nameOf, nameOfF, StateD.lk, StateD.name_eq_ok.2 hget,
      StateD.freshName_of (tbl_fresh hr.names), epure, eok_bind]
  | num pre k =>
    simp only [nameEntryMk, ebind_eq_ok, epure_eq_ok, liftO_eq_ok, lk_eq_ok, nextId_eq_ok] at he
    obtain ⟨_, ⟨hi, _⟩, hp, hpre, ⟨h, st₁⟩, h1, rfl⟩ := he
    obtain ⟨np, hget, hdp⟩ := tbl_lookup hr.names hr.namesDec hpre
    obtain ⟨w1, x1, d1⟩ := mkNNum_spec hr.wf hdp h1
    have hr' := relExt p s st₁ hr w1 x1
    obtain ⟨hn, hnd⟩ := tbl_push hr'.names hr'.namesDec d1
    subst hi
    refine ⟨{ s with names := s.names.insert p.names.size (Name.num np k) }, ?_,
      ⟨w1, hn, hnd, hr'.levels, hr'.levelsDec, hr'.exprs, hr'.exprsDec, hr'.decls⟩, x1⟩
    simp only [parseNameEntryD, nameOf, nameOfF, StateD.lk, StateD.name_eq_ok.2 hget,
      StateD.freshName_of (tbl_fresh hr.names), epure, eok_bind]

end ConLecheX86.Link.Parse
