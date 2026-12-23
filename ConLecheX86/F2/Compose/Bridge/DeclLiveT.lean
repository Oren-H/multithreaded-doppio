import ConLecheX86.Compose.Bridge.DeclLiveT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.Pins (DeclLive)

/-- One `internC2` keeps `DeclLive`: the declaration
map is unchanged and the top does not fall (hit: the same store or `hitSt` of it; miss: `addNode2`). -/
private theorem declLive_internC2 {st st' : Store} {v : Node} {h : Handle} (hl : DeclLive st)
    (hi : st.internC2 v = some (h, st')) : DeclLive st' := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hl
  · exact ConLecheX86.Prove.Pins.DeclLive.of_ext hl rfl (ConLecheX86.Model.Store.hitSt_ext st v).top
  · refine ConLecheX86.Prove.Pins.DeclLive.of_ext hl rfl ?_
    have := ConLecheX86.Model.top_le_place st.top v
    show st.top ≤ ConLecheX86.Model.placeU st.top v + v.units
    omega

variable [XHost]

/-- **A maker in the `mkVC` form at `dlT V`**, from its form at `V`, when its model is one `intern`. -/
theorem mkVC_dl {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st'))
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (dlT V) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hvo, hd⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hvo, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show _ ⊢ _ ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, _
    simp only [mkVC2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
    obtain ⟨v, hint⟩ := hmodel _ _ _ _ hmod
    have hd' := declLive_internC2 hd hint
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hd'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

/-- **A maker in the `mkVC` form at `dwT V`** whose node may be a NAME: its model is one `intern`, its word 2
is fresh (`2 ∈ fw`), and `V`'s predicate gives `DeclLive` (so the store has no declaration entry at its top). -/
theorem mkVC_dwF {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hlive : ∀ st img vi, V.ok st img vi → DeclLive st) (h2 : 2 ∈ fw)
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st'))
    (hDW : ∀ {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}, DeclWordOK2 st img.us →
      StoreImgOK2 st img → st.internC2 v = some (h, st') → Grow2 img img' →
      ((∀ p, v ≠ .n p) ∨ (Fresh02 img img' h 2 ∧ DeclLive st)) → DeclWordOK2 st' img'.us)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (dwT V) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hvo, hd⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hvo, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show _ ⊢ _ ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, _
    simp only [mkVC2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
    obtain ⟨v, hint⟩ := hmodel _ _ _ _ hmod
    have hd' := hDW hd hso hint hgr (Or.inr ⟨hfr.1 2 h2, hlive _ _ _ hvo⟩)
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hd'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

/-- **A maker at `dwT (dlT V)`** from its form at `V`: one `intern`, word 2 fresh (the node may be a name). -/
theorem mkVC_dwl {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop} (h2 : 2 ∈ fw)
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st'))
    (hDW : ∀ {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}, DeclWordOK2 st img.us →
      StoreImgOK2 st img → st.internC2 v = some (h, st') → Grow2 img img' →
      ((∀ p, v ≠ .n p) ∨ (Fresh02 img img' h 2 ∧ DeclLive st)) → DeclWordOK2 st' img'.us)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (dwT (dlT V)) need model fw E eacc).Meets d e :=
  mkVC_dwF (V := dlT V) (fun _ _ _ h => h.2) h2 hmodel hDW (mkVC_dl hmodel hm)

private theorem mkVC_dw_noName {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st') ∧ ∀ p, v ≠ .n p)
    (hDW : ∀ {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}, DeclWordOK2 st img.us →
      StoreImgOK2 st img → st.internC2 v = some (h, st') → Grow2 img img' →
      ((∀ p, v ≠ .n p) ∨ (Fresh02 img img' h 2 ∧ DeclLive st)) → DeclWordOK2 st' img'.us)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (dwT V) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hvo, hd⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hvo, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show _ ⊢ _ ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, _
    simp only [mkVC2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
    obtain ⟨v, hint, hv⟩ := hmodel _ _ _ _ hmod
    have hd' := hDW hd hso hint hgr (Or.inl hv)
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hd'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

/-- **A maker at `dwT (dlT V)`** from its form at `V`: one `intern` of a node that is no name. -/
theorem mkVC_dwlN {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st') ∧ ∀ p, v ≠ .n p)
    (hDW : ∀ {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}, DeclWordOK2 st img.us →
      StoreImgOK2 st img → st.internC2 v = some (h, st') → Grow2 img img' →
      ((∀ p, v ≠ .n p) ∨ (Fresh02 img img' h 2 ∧ DeclLive st)) → DeclWordOK2 st' img'.us)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (dwT (dlT V)) need model fw E eacc).Meets d e :=
  mkVC_dw_noName hmodel hDW (mkVC_dl (fun a b c d' hmod => (hmodel a b c d' hmod).elim fun v hv => ⟨v, hv.1⟩) hm)

end ConLecheX86.F2.Compose.Bridge
