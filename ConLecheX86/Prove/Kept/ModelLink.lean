import ConLecheX86.Prove.Kept.ModelT12
import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.Prove.Kept.ModelPair
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.LmPutC
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.CtPut
import ConLecheX86.Prove.Kept.T12View
import ConLecheX86.Prove.Kept.TypeGet
import ConLecheX86.Prove.Kept.ResWalkLemmas
import ConLecheX86.Prove.Kept.FreshStep

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore FreshW)

namespace ConLecheX86.Prove.Kept

/-! ## The R bit and the refresh -/

/-- A handle that decodes is an expression node. -/
theorem isE_of_decode {st : Store} {h : Nat} (hd : (st.decodeE h).isSome) : IsE st h := by
  obtain ⟨v, hv⟩ := Fresh.viewE_of_decodeE hd
  obtain ⟨ent, hent, hn⟩ := Fresh.nodes_of_viewE hv
  refine (IsE_def st h).mpr ⟨v, ?_⟩
  show st.nodes[h]?.map Entry.node = _
  rw [hent]; simp [hn]

/-- The model's refresh is `kr_fresh`'s store. -/
theorem fresh_eq (s : RState) (V : EnvV) (h : Handle) :
    s.fresh V h = (freshStore s.store V h).map fun st' => { s with store := st' } := by
  rw [M.fresh_def]
  delta freshStore
  by_cases hv : V.ovl.isEmpty = true
  · rw [if_pos hv, if_pos hv]
    cases resMarkH s.store V s.store.natRes s.store.strRes h <;> rfl
  · rw [if_neg hv, if_neg hv]; rfl

/-- On a clear R bit, the model's refresh at a put site is `kr_fresh`'s. -/
theorem freshFor_clear {s : RState} {V : EnvV} {h : Handle} {st' : Store} (hres : s.store.resBit h = false)
    (hs : freshStore s.store V h = some st') : s.freshFor V h = some { s with store := st' } := by
  rw [M.freshFor_def, if_neg (by rw [hres]; decide), fresh_eq, hs]; rfl

/-- On a set R bit, the model's refresh at a put site does nothing. -/
theorem freshFor_set {s : RState} {V : EnvV} {h : Handle} (hres : s.store.resBit h = true) :
    s.freshFor V h = some s := by
  rw [M.freshFor_def, if_pos hres]

/-- The store after a refresh decodes as before. -/
theorem decode_fresh {st st' : Store} {V : EnvV} {h b : Handle} (hs : freshStore st V h = some st') :
    st'.decodeE b = st.decodeE b := by
  rw [Fresh.freshStore_res hs]; exact ConLecheX86.Link.decodeE_res st _ b

/-! ## The X-map: `kr_x_put` -/

theorem xslot_kept {e : Bool} {f k : Nat} (hk : XImg.xslot e f = some k) :
    (e = false ∧ f = 0) ∨ (e = false ∧ f = 1) ∨ (e = true ∧ f = 0) ∨ (e = true ∧ f = 2) ∨
      (e = true ∧ f = 3) ∨ (e = true ∧ f = 1) := by
  revert hk
  cases e <;> rcases f with _ | _ | _ | _ | f <;> simp [XImg.xslot]

/-- A kept pair's memo is one the model keeps (`Slot.kept`). -/
theorem xslot_slot_kept {e : Bool} {f k : Nat} (hk : XImg.xslot e f = some k) : (slotOfF f).kept e = true := by
  rcases xslot_kept hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-! ## T1 and the eager infer: `kr_type_put` -/

/-! ## T2 and the eager whnfCore: `kr_wcore_put` -/

/-! ## The gets -/

end ConLecheX86.Prove.Kept
