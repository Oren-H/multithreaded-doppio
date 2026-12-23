import ConLecheX86.F2.Prove.F7.StrLitToCtor
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.LitInstall
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.LitKnot
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Prove.F9.Pin (PinsOK gH)

namespace ConLecheX86.F2.Prove.F7.Slc

open ConLecheX86.F2.Prove.View (WholeLaws wholeKView keptCellsW)

/-! ## The four slots of the pinned table -/

theorem gH_ofList : gH 83 = some (.e (.const stringOfListName [])) := by decide +kernel

theorem gH_ofNat : gH 85 = some (.e (.const charOfNatName [])) := by decide +kernel

theorem gH_nilCh : gH 86 = some (.e (.app (.const listNilName [.zero]) (.const charName []))) := by
  decide +kernel

theorem gH_consCh : gH 87 = some (.e (.app (.const listConsName [.zero]) (.const charName []))) := by
  decide +kernel

theorem slotsOK_of_pins {st : Store} {a : Args} (hbi : PinsOK st a.hs) : SlotsOK st a :=
  ⟨hbi.2 85 _ gH_ofNat, hbi.2 87 _ gH_consCh, hbi.2 86 _ gH_nilCh, hbi.2 83 _ gH_ofList⟩

/-- `KidsOK` of an application node, from its two decodes. -/
theorem kidsOK_app {st : Store} {f a : Handle} {ef ea : Expr} (hf : st.decodeE f = some ef)
    (ha : st.decodeE a = some ea) : st.KidsOK (.e (.app f a)) := by
  simp only [KidsOK, hf, ha, Option.isSome_some, and_self]

/-- `mkApp2` keeps `decl`, `natRes`, `strRes` (a hit keeps the store; a miss is an `addNode2`). -/
theorem mkApp2_fields {st st' : Store} {f a h : Handle} (hi : st.mkApp2 f a = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩ <;> rfl

/-- `mkApp2` is an `RStep`. -/
theorem rstep_mkApp2 {st st' : Store} {f a h : Handle} {ef ea : Expr} (hwf : st.WF)
    (hf : st.decodeE f = some ef) (ha : st.decodeE a = some ea) (hi : st.mkApp2 f a = some (h, st')) :
    ConLecheX86.Prove.View.RStep st st' :=
  have hfl := mkApp2_fields hi
  ⟨hfl.1, hfl.2.1, hfl.2.2, ConLecheX86.F2.Prove.View.storeStepR_intern hwf (kidsOK_app hf ha) hi⟩

/-- `mkNatLitC2` is an `RStep`. -/
theorem rstep_mkNatLitC2 {st st' : Store} {n h : Nat} (hwf : st.WF) (hi : st.mkNatLitC2 n = some (h, st')) :
    ConLecheX86.Prove.View.RStep st st' :=
  have hfl := ConLecheX86.F2.Prove.View.internC2_fields hi
  ⟨hfl.1, hfl.2.1, hfl.2.2, ConLecheX86.F2.Prove.View.storeStepR_internC2 (v := .e (.natLit n)) hwf trivial hi⟩

theorem bvarOK_internC2 {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {v : Node}
    (hv : ∀ i, v ≠ .e (.bvar i)) {h : Handle} (hi : st.internC2 v = some (h, st')) : BvarOK st' b := by
  rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · exact ⟨hb.len, fun i hi hs => hb.sound i hi hs, fun g i hg => hb.complete g i hg⟩
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

/-! ## The run only grows the store -/

theorem strLitS_grows {ofNat consCh nilE ofList h : Handle} {x : String} {st st' : Store} (hwf : st.WF)
    (hof : st.decodeE ofNat = some (.const charOfNatName []))
    (hcc : st.decodeE consCh = some (.app (.const listConsName [.zero]) (.const charName [])))
    (hnil : st.decodeE nilE = some (.app (.const listNilName [.zero]) (.const charName [])))
    (hol : st.decodeE ofList = some (.const stringOfListName []))
    (hs : strLitS ofNat consCh nilE ofList x st = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ ∃ E, st'.decodeE h = some E := by
  unfold strLitS at hs
  split at hs
  · cases hs
  rename_i e st1 hfold
  obtain ⟨hwf1, hx1, E1, he1⟩ := foldS_grows x.toList hwf hof hcc hnil hfold
  obtain ⟨hwf2, hx2, hd⟩ := mkApp2_spec hwf1 (decodeE_ext hx1 hol) he1 hs
  exact ⟨hwf2, hx1.trans hx2, _, hd⟩

/-! ## The run keeps the three fields of the store an intern never touches -/

abbrev KeptFields (st st' : Store) : Prop :=
  st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes

theorem keptFields_trans {a b c : Store} (h1 : KeptFields a b) (h2 : KeptFields b c) : KeptFields a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem stepS_kept {ofNat consCh : Handle} {c : Char} {e e' : Handle} {st st' : Store}
    (h : stepS ofNat consCh c e st = some (e', st')) : KeptFields st st' := by
  unfold stepS at h
  split at h
  · cases h
  rename_i lh st2 h2
  split at h
  · cases h
  rename_i xh st3 h3
  split at h
  · cases h
  rename_i ah st4 h4
  exact keptFields_trans (ConLecheX86.F2.Prove.View.internC2_fields h2)
    (keptFields_trans (mkApp2_fields h3)
      (keptFields_trans (mkApp2_fields h4) (mkApp2_fields h)))

theorem foldS_kept {ofNat consCh : Handle} :
    ∀ (l : List Char) {e e' : Handle} {st st' : Store},
      foldS ofNat consCh l e st = some (e', st') → KeptFields st st' := by
  intro l
  induction l with
  | nil =>
    intro e e' st st' h
    simp only [foldS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | cons c l ih =>
    intro e e' st st' h
    simp only [foldS] at h
    split at h
    · cases h
    rename_i e1 st1 h1
    exact keptFields_trans (ih h1) (stepS_kept h)

theorem strLitS_kept {ofNat consCh nilE ofList h : Handle} {x : String} {st st' : Store}
    (hs : strLitS ofNat consCh nilE ofList x st = some (h, st')) : KeptFields st st' := by
  unfold strLitS at hs
  split at hs
  · cases hs
  rename_i e st1 hfold
  exact keptFields_trans (foldS_kept x.toList hfold) (mkApp2_fields hs)

/-! ## The run keeps the result bits -/

theorem stepS_rstep {ofNat consCh : Handle} {c : Char} {e e' : Handle} {st st' : Store}
    {Eo Ec E : Expr} (hwf : st.WF) (hof : st.decodeE ofNat = some Eo) (hcc : st.decodeE consCh = some Ec)
    (he : st.decodeE e = some E) (h : stepS ofNat consCh c e st = some (e', st')) :
    ConLecheX86.Prove.View.RStep st st' := by
  unfold stepS at h
  split at h
  · cases h
  rename_i lh st2 h2
  obtain ⟨hwf2, hx2, hl⟩ := mkNatLitC2_spec hwf h2
  split at h
  · cases h
  rename_i xh st3 h3
  obtain ⟨hwf3, hx3, hxd⟩ := mkApp2_spec hwf2 (decodeE_ext hx2 hof) hl h3
  split at h
  · cases h
  rename_i ah st4 h4
  obtain ⟨hwf4, hx4, had⟩ := mkApp2_spec hwf3 (decodeE_ext hx3 (decodeE_ext hx2 hcc)) hxd h4
  have r2 := rstep_mkNatLitC2 hwf h2
  have r3 := rstep_mkApp2 hwf2 (decodeE_ext hx2 hof) hl h3
  have r4 := rstep_mkApp2 hwf3 (decodeE_ext hx3 (decodeE_ext hx2 hcc)) hxd h4
  have r5 := rstep_mkApp2 hwf4 had (decodeE_ext hx4 (decodeE_ext hx3 (decodeE_ext hx2 he))) h
  exact ConLecheX86.Prove.View.RStep.trans ((hx2.trans hx3).trans hx4)
    (ConLecheX86.Prove.View.RStep.trans (hx2.trans hx3) (ConLecheX86.Prove.View.RStep.trans hx2 r2 r3) r4) r5

theorem foldS_rstep {ofNat consCh : Handle} :
    ∀ (l : List Char) {e e' : Handle} {st st' : Store} {Eo Ec E : Expr}, st.WF →
      st.decodeE ofNat = some Eo → st.decodeE consCh = some Ec → st.decodeE e = some E →
      foldS ofNat consCh l e st = some (e', st') → ConLecheX86.Prove.View.RStep st st' := by
  intro l
  induction l with
  | nil =>
    intro e e' st st' Eo Ec E _ _ _ _ h
    simp only [foldS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ConLecheX86.Prove.View.RStep.refl _
  | cons c l ih =>
    intro e e' st st' Eo Ec E hwf hof hcc he h
    simp only [foldS] at h
    split at h
    · cases h
    rename_i e1 st1 h1
    obtain ⟨hwf1, hx1, E1, he1⟩ := foldS_grows l hwf hof hcc he h1
    exact ConLecheX86.Prove.View.RStep.trans hx1 (ih hwf hof hcc he h1)
      (stepS_rstep hwf1 (decodeE_ext hx1 hof) (decodeE_ext hx1 hcc) he1 h)

theorem strLitS_rstep {ofNat consCh nilE ofList h : Handle} {x : String} {st st' : Store} (hwf : st.WF)
    (hof : st.decodeE ofNat = some (.const charOfNatName []))
    (hcc : st.decodeE consCh = some (.app (.const listConsName [.zero]) (.const charName [])))
    (hnil : st.decodeE nilE = some (.app (.const listNilName [.zero]) (.const charName [])))
    (hol : st.decodeE ofList = some (.const stringOfListName []))
    (hs : strLitS ofNat consCh nilE ofList x st = some (h, st')) : ConLecheX86.Prove.View.RStep st st' := by
  unfold strLitS at hs
  split at hs
  · cases hs
  rename_i e st1 hfold
  obtain ⟨hwf1, hx1, E1, he1⟩ := foldS_grows x.toList hwf hof hcc hnil hfold
  exact ConLecheX86.Prove.View.RStep.trans hx1 (foldS_rstep x.toList hwf hof hcc hnil hfold)
    (rstep_mkApp2 hwf1 (decodeE_ext hx1 hol) he1 hs)

/-! ## The run keeps the bvar table, and its answer is a live expression -/

theorem stepS_bvar {ofNat consCh : Handle} {c : Char} {e e' : Handle} {st st' : Store} {b : BvarImg}
    {Eo Ec E : Expr} (hwf : st.WF) (hof : st.decodeE ofNat = some Eo) (hcc : st.decodeE consCh = some Ec)
    (he : st.decodeE e = some E) (hb : BvarOK st b) (h : stepS ofNat consCh c e st = some (e', st')) :
    BvarOK st' b := by
  unfold stepS at h
  split at h
  · cases h
  rename_i lh st2 h2
  obtain ⟨hwf2, hx2, hl⟩ := mkNatLitC2_spec hwf h2
  split at h
  · cases h
  rename_i xh st3 h3
  obtain ⟨hwf3, hx3, hxd⟩ := mkApp2_spec hwf2 (decodeE_ext hx2 hof) hl h3
  split at h
  · cases h
  rename_i ah st4 h4
  obtain ⟨hwf4, -, -⟩ := mkApp2_spec hwf3 (decodeE_ext hx3 (decodeE_ext hx2 hcc)) hxd h4
  exact (((bvarOK_internC2 hwf hb (fun _ e => by cases e) h2).of_mkApp2 hwf2 h3).of_mkApp2 hwf3 h4).of_mkApp2
    hwf4 h

theorem foldS_bvar {ofNat consCh : Handle} {b : BvarImg} :
    ∀ (l : List Char) {e e' : Handle} {st st' : Store} {Eo Ec E : Expr}, st.WF →
      st.decodeE ofNat = some Eo → st.decodeE consCh = some Ec → st.decodeE e = some E →
      BvarOK st b → foldS ofNat consCh l e st = some (e', st') → BvarOK st' b := by
  intro l
  induction l with
  | nil =>
    intro e e' st st' Eo Ec E _ _ _ _ hb h
    simp only [foldS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hb
  | cons c l ih =>
    intro e e' st st' Eo Ec E hwf hof hcc he hb h
    simp only [foldS] at h
    split at h
    · cases h
    rename_i e1 st1 h1
    obtain ⟨hwf1, hx1, E1, he1⟩ := foldS_grows l hwf hof hcc he h1
    exact stepS_bvar hwf1 (decodeE_ext hx1 hof) (decodeE_ext hx1 hcc) he1
      (ih hwf hof hcc he hb h1) h

theorem strLitS_bvar {ofNat consCh nilE ofList h : Handle} {x : String} {st st' : Store} {b : BvarImg}
    (hwf : st.WF)
    (hof : st.decodeE ofNat = some (.const charOfNatName []))
    (hcc : st.decodeE consCh = some (.app (.const listConsName [.zero]) (.const charName [])))
    (hnil : st.decodeE nilE = some (.app (.const listNilName [.zero]) (.const charName [])))
    (hol : st.decodeE ofList = some (.const stringOfListName []))
    (hb : BvarOK st b) (hs : strLitS ofNat consCh nilE ofList x st = some (h, st')) : BvarOK st' b := by
  unfold strLitS at hs
  split at hs
  · cases hs
  rename_i e st1 hfold
  obtain ⟨hwf1, -, -, -⟩ := foldS_grows x.toList hwf hof hcc hnil hfold
  exact (foldS_bvar x.toList hwf hof hcc hnil hb hfold).of_mkApp2 hwf1 hs

theorem strLitS_liveE {ofNat consCh nilE ofList h : Handle} {x : String} {st st' : Store} (hwf : st.WF)
    (hof : st.decodeE ofNat = some (.const charOfNatName []))
    (hcc : st.decodeE consCh = some (.app (.const listConsName [.zero]) (.const charName [])))
    (hnil : st.decodeE nilE = some (.app (.const listNilName [.zero]) (.const charName [])))
    (hol : st.decodeE ofList = some (.const stringOfListName []))
    (hs : strLitS ofNat consCh nilE ofList x st = some (h, st')) : ConLecheX86.Prove.F7.LiveE st' h := by
  unfold strLitS at hs
  split at hs
  · cases hs
  rename_i e st1 hfold
  obtain ⟨hwf1, -, -, -⟩ := foldS_grows x.toList hwf hof hcc hnil hfold
  exact ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hwf1 hs

theorem strOf_run' {σ : RState} {h : Handle} {str : String} (hv : σ.store.viewS? h = some str) :
    Red.strOf h σ = .ok (str, σ) := by
  unfold Red.strOf Red.readS
  rw [ConLecheX86.Prove.F7.RM.bind_ok (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hv]
  rfl

variable [XHost]

end ConLecheX86.F2.Prove.F7.Slc
