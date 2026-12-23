import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Compose.Bridge.FreshFromDef
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F7 (cacheWords StoreStep)

/-- **`V` with the made nodes' cache words**: `FreshFrom st0` added to the predicate. -/
def freshT (V : Tables) (st0 : Store) : Tables where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ FreshFrom st0 st img
  acc := V.acc
  noro := V.noro

/-- **The hot makers keep `freshT V st0`.** -/
theorem freshT_keep {V : Tables} (hk : TablesKeep V) (st0 : Store) : TablesKeep (freshT V st0) where
  app := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hfr hv =>
    ⟨hk.app hmk hok hok' hgr hfr hv.1, hv.2.intern (v := .e (.app f a)) hok hmk hgr
      (fun w hw => by rw [List.mem_singleton.1 hw]; exact hfr)⟩
  lam := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hfr hv =>
    ⟨hk.lam hmk hok hok' hgr hfr hv.1, hv.2.intern (v := .e (.lam f a)) hok hmk hgr
      (fun w hw => by rw [List.mem_singleton.1 hw]; exact hfr)⟩
  pi := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hfr hv =>
    ⟨hk.pi hmk hok hok' hgr hfr hv.1, hv.2.intern (v := .e (.forallE f a)) hok hmk hgr
      (fun w hw => by rw [List.mem_singleton.1 hw]; exact hfr)⟩

variable [XHost]

/-- **A maker in the `mkVC` form at `freshT V st0`**, from its form at `V`, when its model is one `intern` whose
node's cache words are among `fw`. -/
theorem mkVC_fresh {V : Tables} (st0 : Store) {need : Store → StoreImg → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') →
      ∃ v, st.intern v = some (h, st') ∧ ∀ w ∈ cacheWords v, w ∈ fw)
    {d : Nat} {e : Int64} (hm : (mkVC V need model fw E eacc).Meets d e) :
    (mkVC (freshT V st0) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hvo, hf⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hvo, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show _ ⊢ _ ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, _
    simp only [mkVC, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
    obtain ⟨v, hint, hvw⟩ := hmodel _ _ _ _ hmod
    have hf' := hf.intern hso hint hgr (fun w hw => hfr w (hvw w hw))
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hf'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

omit [XHost] in
/-- An `internE` maker whose node is an expression other than a constant: its one cache word is word 2. -/
theorem fresh_internE {st st' : Store} {v : NodeE} {h : Handle} (hnc : ∀ n us, v ≠ .const n us)
    (hm : st.internE v = some (h, st')) :
    ∃ v', st.intern v' = some (h, st') ∧ ∀ w ∈ cacheWords v', w ∈ [2] := by
  refine ⟨.e v, hm, fun w hw => ?_⟩
  cases v <;> simp only [cacheWords] at hw ⊢ <;> first | exact hw | exact absurd rfl (hnc _ _)

omit [XHost] in
/-- **StoreStep from `FreshFrom`**: the image grown, the made nodes' cache words 0, the declaration word and the two
literal flags kept. -/
theorem storeStep_of_fresh {st st' : Store} {img img' : StoreImg} (hgr : Grow img img')
    (hf : FreshFrom st st' img')
    (hdecl : st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes)
    (hR : ConLecheX86.Prove.View.StoreStepR st st') : StoreStep st st' img img' :=
  ⟨hgr, fun h ent hh hn w hw => hf h ent hh hn w hw, hdecl.1, hdecl.2.1, hdecl.2.2, hR⟩

end ConLecheX86.Compose.Bridge
