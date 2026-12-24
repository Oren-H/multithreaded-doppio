import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3k.Model
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

namespace ConLecheX86.Prove.F11.Replace

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link

/-! ## 1. `FvMapOK` -/

theorem FvMapOK.mono {st st' : Store} (hx : Ext st st') : ∀ {f : FvMap}, FvMapOK st f → FvMapOK st' f
  | .holeImg _ _ _, ⟨h0, h1, h2, h3, h4⟩ =>
    ⟨h0, fun x hm => isSome_decodeN_ext hx (h1 x hm), isSome_decodeLs_ext hx h2,
      fun x hm => isSome_decodeE_ext hx (h3 x hm), fun hl hm =>
        let ⟨a, b, c⟩ := h4 hl hm
        ⟨isSome_decodeN_ext hx a, isSome_decodeLs_ext hx b, fun x hm' => isSome_decodeE_ext hx (c x hm')⟩⟩
  | .keyMap _ _, h => fun x hm => isSome_decodeE_ext hx (h x hm)
  | .erase, _ => trivial
  | .canon _, h => fun x hm => isSome_decodeE_ext hx (h x hm)

theorem FvMapOK.atLevel {st : Store} {ctx : NestCtx} {prog : List NestHole} {n m : Nat}
    (h : FvMapOK st (.holeImg ctx prog n)) (hm : m ≤ n) : FvMapOK st (.holeImg ctx prog m) :=
  ⟨Nat.le_trans hm h.1, h.2⟩

/-! ## 2. The unfolding facts -/

section Unfold

variable {f : FvMap} {h : Handle} {st : Store}

/-- A leaf of the walk: a bound variable, a sort, a constant, a literal. -/
def IsLeafR : NodeE → Prop
  | .bvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => True
  | _ => False

/-! The guards from `Store.WF` (the `'` forms). -/

end Unfold

namespace RfvAux

/-- An expression handle that decodes. -/
abbrev ROK (s : Store) (r : Handle) : Prop := (s.decodeE r).isSome
/-- An optional expression handle that decodes when present. -/
abbrev OOK (s : Store) (o : Option Handle) : Prop := ∀ r, o = some r → (s.decodeE r).isSome
/-- A list of expression handles that decode. -/
abbrev LOK (s : Store) (rs : List Handle) : Prop := ∀ r ∈ rs, (s.decodeE r).isSome

/-! ### The models in bind form (at every store where the node is the same) -/

section BindForm

variable {f : FvMap} {h : Handle} {s : Store}

end BindForm

/-! ### The induction -/

theorem getD_mem {α : Type} [Inhabited α] {l : List α} {k : Nat} (hk : k < l.length) : l.getD k default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

theorem nestKeyMap_mem {ds holes : List Handle} {i : Nat} {r : Handle} (h : nestKeyMap ds holes i = some r) :
    r ∈ ds ++ holes := by
  unfold nestKeyMap at h
  split at h
  · exact List.mem_append_left _ (List.mem_of_getElem? h)
  · exact List.mem_append_right _ (List.mem_of_getElem? h)

end RfvAux

open RfvAux

section GrowsRewalk

variable {f : FvMap} {st st1 : Store}

end GrowsRewalk

/-! ### `Stable` -/

namespace RfvAux

theorem bind_ok {α β : Type} {x : AM RState α} {k : α → AM RState β} {σ σ' : RState} {a : α}
    (hx : x σ = .ok (a, σ')) : (x >>= k) σ = k a σ' := by
  show (do let (a, s) ← x σ; k a s) = _
  rw [hx]; rfl

theorem view_run' (I : IndCtx RState) (hs : ∀ s, I.store s = s.store) {σ : RState} {h : Handle} {w : NodeE}
    (hv : σ.store.viewE? h = some w) : @view RState I h σ = .ok (w, σ) :=
  @WalkPureAux.view_run RState I σ h w (by rw [hs]; exact hv)

end RfvAux

open RfvAux

section LinkM4b

variable (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
  (hss : ∀ s st, I.setStore s st = { s with store := st })

include hs hss

end LinkM4b

end ConLecheX86.Prove.F11.Replace
