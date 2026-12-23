import ConLecheX86.F2.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.F10.BiInit.MakerModel
import ConLecheX86.F2.Roots.Prove.F10.FrVLift
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.FrontPads2
import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.F2.Store.PadKeep2
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs ElW2 ConstW3 e2_intern c3_intern)

namespace ConLecheX86.F2.Prove.F10.FrMain

/-- **The memo pair after one `intern2` step**: the made node's word 2 is `Fresh02` when it is an expression or
level node that is not 12 bytes, its word 3 when it is a constant. -/
theorem memo_intern_pair {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2}
    (hi : st.intern2 v = some (h, st')) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (h2 : ((∃ e, v = .e e) ∨ (∃ l, v = .l l)) → v.small = false → Fresh02 img img' h 2)
    (h3 : (∃ n us, v = .e (.const n us)) → Fresh02 img img' h 3)
    (hm : ElW2 st img.us ∧ ConstW3 st img.us) : ElW2 st' img'.us ∧ ConstW3 st' img'.us :=
  ⟨e2_intern hi hok hg h2 hm.1, c3_intern hi hok hg h3 hm.2⟩

/-- **No declared name after one `intern2` step**, from none before. -/
theorem declNone_intern {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    (hz : ∀ n, st.declOf n = 0) : ∀ n, st'.declOf n = 0 :=
  fun n => (intern_declOf hi n).trans (hz n)

/-- What a model step must keep for the front's view: the flags and the memo pair, from the entry store and
image to the made ones. -/
def FrKeep (need : Store → StoreImg2 → MachineData → Prop)
    (model : Store → MachineData → Option (Handle × Store)) (fw : List Nat) : Prop :=
  ∀ (st st' : Store) (img img' : StoreImg2) (t : MachineData) (h : Handle),
    model st t = some (h, st') → need st img t → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
    (∀ w ∈ fw, Fresh02 img img' h w) →
    FlagsOK st img.us ∧ ElW2 st img.us ∧ ConstW3 st img.us ∧ (∀ n, st.declOf n = 0) →
    FlagsOK st' img'.us ∧ ElW2 st' img'.us ∧ ConstW3 st' img'.us ∧ (∀ n, st'.declOf n = 0)

/-- **`FrKeep` for a one-`intern2` model**, from the flags' half: the memo pair comes from the maker's `Fresh02`
words (`fw` holds 2 for an expression or level node, and 3 too for a constant). -/
theorem frKeep_intern {need : Store → StoreImg2 → MachineData → Prop} {v : MachineData → Node}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    (hmod : ∀ st t, model st t = st.intern2 (v t))
    (h2 : ∀ t, ((∃ e, v t = .e e) ∨ (∃ l, v t = .l l)) → 2 ∈ fw)
    (h3 : ∀ t, (∃ n us, v t = .e (.const n us)) → 3 ∈ fw)
    (hfl : ∀ (st st' : Store) (img img' : StoreImg2) (t : MachineData) (h : Handle),
      model st t = some (h, st') → need st img t → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
      (∀ w ∈ fw, Fresh02 img img' h w) → FlagsOK st img.us → FlagsOK st' img'.us) :
    FrKeep need model fw := by
  intro st st' img img' t h hm hn hso hso' hg hfr ⟨hf, he2, hc3, hdz⟩
  refine ⟨hfl st st' img img' t h hm hn hso hso' hg hfr hf, ?_⟩
  rw [hmod] at hm
  have hp := memo_intern_pair hm hso hg (fun hv _ => hfr 2 (h2 t hv)) (fun hv => hfr 3 (h3 t hv)) ⟨he2, hc3⟩
  exact ⟨hp.1, hp.2, declNone_intern hm hdz⟩

variable [XHost]

/-- **A maker over `T.V` is a maker over `frV T`** when its model step keeps the front's three facts. The
memory, the access facts, the model and the ends are the same; only the view's `ok` grows. -/
theorem mkVC_frV {T : BiTabs} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    {E : MachineData → SepProp} {eacc : MachineData → Prop} {d : Nat} {e : Int64}
    (hm : (mkVC2 T.V need model fw E eacc).Meets d e) (hk : FrKeep need model fw) :
    (mkVC2 (frV T) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hv, hfl, he2, hc3, hdz, hfp⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hv, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · simp only [mkVC2, sepConj_emp]; exact entails_refl _
  · intro s
    simp only [mkVC2, sepConj_emp]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    refine pure_elim fun ⟨hmod, hso', hv', hva', hg, hfr, hpz⟩ => ?_
    have hk' := hk y.st st' y.img img' t.noMem _ hmod hneed hso hso' hg hfr ⟨hfl, he2, hc3, hdz⟩
    intro hp hh
    exact sepExists_intro st' hp (sepExists_intro img' hp (sepExists_intro vi' hp
      (pure_intro ⟨hmod, hso', ⟨hv', hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2, hpz hfp⟩, hva', hg, hfr, hpz⟩ hp hh)))

end ConLecheX86.F2.Prove.F10.FrMain
