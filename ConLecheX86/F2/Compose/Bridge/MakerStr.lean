import X86WP.Mech.Conseq
import X86WP.Heap.LendContract
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.MakerStr
import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeNoRO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Model2.RepairC2Back
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords)
open ConLecheX86.Compose.Bridge.MakerK (runW_of)

namespace ConLecheX86.F2.Compose.Bridge.MakerStr

/-! ## The store step of one make -/

/-- An `intern2` of a node of a fixed kind whose kids decode is a store step (second form). -/
theorem storeStep_of_intern2 {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hk : st.KidsOK v) (hint : st.intern2 v = some (h, st'))
    (hf : ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v, Fresh02 img img' h w) (hgr : Grow2 img img') :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fieldsF2 hint
  have hR : ConLecheX86.Prove.View.StoreStepR st st' :=
    ConLecheX86.Prove.View.storeStepR_of_grows hok.wf (ConLecheX86.Link.intern2_spec hok.wf hk hint).1
      (ConLecheX86.Link.Kept.intern_growsF2 hok.wf hk hint)
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, hR⟩
  intro g ent hg' hn w hw
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg'] at hn; cases hn
  · rw [ConLecheX86.Link.addNode2_nodes] at hg'
    split at hg'
    · rename_i htop
      subst htop
      cases hg'
      exact hf w hw (by rw [hok.top]; exact top_le_place _ _)
    · rw [hg'] at hn; cases hn

/-- A string make (`internSC2`, the pad-first string maker) is a store step (second form): a hit keeps the nodes
(only the top moves to the placement), a new string node has no cache word. -/
theorem storeStep_of_internSC2 {st st' : Store} {img img' : StoreImg2} {x : String} {h : Handle}
    (hok : StoreImgOK2 st img) (hi : st.internSC2 x = some (h, st')) (hgr : Grow2 img img') :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hi' : st.internC2 (.s x) = some (h, st') := hi
  have hfl := ConLecheX86.Link.Kept.intern_fieldsC2 hi'
  have hR : ConLecheX86.Prove.View.StoreStepR st st' :=
    ConLecheX86.Prove.View.storeStepR_of_grows hok.wf (ConLecheX86.Link.internSC2_spec hok.wf hi).1
      (ConLecheX86.Link.Kept.intern_growsC2 (v := .s x) hok.wf trivial hi')
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, hR⟩
  intro g ent hg' hn w hw
  rcases Store.internC2_cases hi' with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · rw [hg'] at hn; cases hn
  · rw [Store.hitSt_nodes] at hg'
    rw [hg'] at hn; cases hn
  · rw [ConLecheX86.Link.addNode2_nodes] at hg'
    split at hg'
    · cases hg'
      simp [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords] at hw
    · rw [hg'] at hn; cases hn

variable [XHost]

/-- What a T_GEN maker's post keeps holds no read-only cell (second form). -/
theorem genMadePost2_noRO (m : Option (Handle × Store)) (img : StoreImg2) (g : GenImg) (fw : List Nat) (p : Nat)
    (t s : MachineData) : SepProp.NoRO (GenMadePost2 m img g fw p t s) := by
  unfold GenMadePost2
  exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
      (SepProp.NoRO.sepConj (ConLecheX86.F2.Prove.View.storeCells_noRO _ _ _) (genCells_noro _ _))

/-! ## The bridges -/

end ConLecheX86.F2.Compose.Bridge.MakerStr
