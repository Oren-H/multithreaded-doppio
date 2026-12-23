import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import X86WP.Mech.Conseq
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

open ConLecheX86.Prove.F7 (cacheWords)
open ConLecheX86.F2.Prove.F7 (cacheWords2 StoreStep2)

/-- **`V` with the made nodes' cache words**: `FreshFrom st0` added to the predicate. -/
def freshT (V : Tables2) (st0 : Store) : Tables2 where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ FreshFrom st0 st img
  acc := V.acc
  noro := V.noro

/-- **The hot makers keep `freshT V st0`.** -/
theorem freshT_keep {V : Tables2} (hk : TablesKeep2 V) (st0 : Store) : TablesKeep2 (freshT V st0) where
  app := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.app hmk hok hok' hgr hv.1, hv.2.intern (v := .e (.app f a)) hok
      (by rw [Store.internC2_fixed rfl]; exact hmk) hgr
      (fun w hw => by simp only [cacheWords2, Node.small, ite_true] at hw; cases hw)⟩
  lam := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.lam hmk hok hok' hgr hv.1, hv.2.intern (v := .e (.lam f a)) hok
      (by rw [Store.internC2_fixed rfl]; exact hmk) hgr
      (fun w hw => by simp only [cacheWords2, Node.small, ite_true] at hw; cases hw)⟩
  pi := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
    ⟨hk.pi hmk hok hok' hgr hv.1, hv.2.intern (v := .e (.forallE f a)) hok
      (by rw [Store.internC2_fixed rfl]; exact hmk) hgr
      (fun w hw => by simp only [cacheWords2, Node.small, ite_true] at hw; cases hw)⟩

variable [XHost]

/-- **A maker in the `mkVC` form at `freshT V st0`**, from its form at `V`, when its model is one `intern` whose
node's cache words are among `fw`. -/
theorem mkVC_fresh {V : Tables2} (st0 : Store) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') →
      ∃ v, st.internC2 v = some (h, st') ∧ ∀ w ∈ cacheWords2 v, w ∈ fw)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (freshT V st0) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hvo, hf⟩, hneed⟩ := hargs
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
    obtain ⟨v, hint, hvw⟩ := hmodel _ _ _ _ hmod
    have hf' := hf.intern hso hint hgr (fun w hw => hfr.1 w (hvw w hw))
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hf'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

omit [XHost] in
/-- An `internE` maker whose node is an expression other than a constant: its one cache word is word 2. -/
theorem fresh_internE {st st' : Store} {v : NodeE} {h : Handle} (hnc : ∀ n us, v ≠ .const n us)
    (hm : st.internEC2 v = some (h, st')) :
    ∃ v', st.internC2 v' = some (h, st') ∧ ∀ w ∈ cacheWords2 v', w ∈ [2] := by
  refine ⟨.e v, hm, fun w hw => ?_⟩
  unfold cacheWords2 at hw
  split at hw
  · cases hw
  · cases v <;> simp only [cacheWords] at hw ⊢ <;> first | exact hw | exact absurd rfl (hnc _ _)

theorem Walk.Callees.fresh {V : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees V dm)
    (st0 : Store) : ConLecheX86.F2.Prove.Walk.Callees (freshT V st0) dm where
  app := cal.app
  lam := cal.lam
  pi := cal.pi
  keep := freshT_keep cal.keep st0
  bvar := mkVC_fresh st0 (fun st t _ _ hm => fresh_internE (v := .bvar t.regs.rdi.toBitVec.toNat)
    (fun _ _ h => by cases h) (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm)) cal.bvar
  letE := mkVC_fresh st0 (fun st t _ _ hm => fresh_internE
    (v := .letE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat)
    (fun _ _ h => by cases h) (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm)) cal.letE
  proj := mkVC_fresh st0 (fun st t _ _ hm => fresh_internE
    (v := .proj t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat)
    (fun _ _ h => by cases h) (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm)) cal.proj
  wrap := cal.wrap
  decl := fun st img vi h => cal.decl st img vi h.1
  dm_lt := cal.dm_lt

omit [XHost] in
/-- **StoreStep from `FreshFrom`**: the image grown, the made nodes' cache words 0, the declaration word and the two
literal flags kept. -/
theorem storeStep_of_fresh {st st' : Store} {img img' : StoreImg2} (hgr : Grow2 img img')
    (hf : FreshFrom st st' img')
    (hdecl : st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes)
    (hR : ConLecheX86.Prove.View.StoreStepR st st') : StoreStep2 st st' img img' :=
  ⟨hgr, fun h ent hh hn w hw => hf h ent hh hn w hw, hdecl.1, hdecl.2.1, hdecl.2.2, hR⟩

end ConLecheX86.F2.Compose.Bridge
