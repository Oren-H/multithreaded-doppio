import ConLecheX86.F2.Compose.Bridge.MakerK
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Prove.F11.CrestForms
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.Compose.Bridge.MakerLListX
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11 ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.PartCrest

variable [XHost]

/-! ## B86: `st_mk_sort` in the crest form -/

theorem crestMkSortK_of_leaf (T : ConLecheX86.F2.Prove.F11.TierI) {nd : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.Crest.mkSortK T.V nd).Meets 0 entry := by
  unfold ConLecheX86.F2.Prove.F11.Leaf.mkSortK at h
  unfold ConLecheX86.F2.Prove.F11.Crest.mkSortK
  refine ConLecheX86.F2.Compose.Bridge.B70.rmC_reindex _ _ _ _
    (fun x : ConLecheX86.Prove.F11.Crest.SA => (⟨x.u⟩ : N1)) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ x _ hr
    exact ⟨hr.1, ConLecheX86.Compose.Bridge.MakerLListX.liveL_of_decodeL hr.2⟩
  · intro _ _ _ hs
    exact hs
  · intro _
    rfl
  · intro _ hx
    exact hx
  · exact Nat.le_refl _
  · intro x _ _
    exact (ConLecheX86.F2.Prove.F11.Crest.tier_internSortE T x.u).symm

/-! ## B87: `st_mk_lzero` in the crest form -/

omit [XHost] in
theorem decodeL_isSome_of_intern {st st' : Store} {h : Handle} (hwf : st.WF)
    (hint : st.intern2 (.l .zero) = some (h, st')) : (st'.decodeL h).isSome := by
  show (Store.decodeL _ _).isSome = true
  rw [Store.decodeL,
    ConLecheX86.Link.viewL_of_node (ConLecheX86.Link.intern2_spec (v := .l .zero) hwf trivial hint).2.2.1]
  rfl

end ConLecheX86.F2.Compose.Bridge.PartCrest
