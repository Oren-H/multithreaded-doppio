import ConLecheX86.F2.Prove.F9.PinsC.DmCertCheckModel
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.F2.Prove.F9.PinsC

namespace ConLecheX86.F2.Compose.Bridge.MkFQStore

/-! ## One `st_mk_fvar` step of the store -/

theorem mkFVar_cases {st st' : Store} {i ty h : Handle} (hmk : st.mkFVar2 i ty = some (h, st')) :
    st' = st ∨ (h = placeU st.top (.e (.fvar i ty)) ∧ st' = addNode2 st (.e (.fvar i ty))) := by
  rcases intern2_cases (mkFVar2_ok hmk).2 with ⟨-, rfl⟩ | ⟨-, -, -, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h1, h2⟩

theorem mkFVar_ext {st st' : Store} (hwf : st.WF) {i ty h : Handle} (hmk : st.mkFVar2 i ty = some (h, st')) :
    Store.Ext st st' := by
  rcases mkFVar_cases hmk with rfl | ⟨-, rfl⟩
  · exact Store.Ext.refl _
  · exact addNode2_ext hwf _

theorem mkFVar_decl {st st' : Store} {i ty h : Handle} (hmk : st.mkFVar2 i ty = some (h, st')) :
    st'.decl = st.decl := by
  rcases mkFVar_cases hmk with rfl | ⟨-, rfl⟩
  · rfl
  · rfl

theorem mkFVar_new {st st' : Store} {i ty h : Handle} (hmk : st.mkFVar2 i ty = some (h, st')) {g : Handle}
    {ent : Entry} (h1 : st'.nodes[g]? = some ent) (h2 : st.nodes[g]? = none) :
    g = h ∧ ent.node = .e (.fvar i ty) := by
  rcases mkFVar_cases hmk with rfl | ⟨rfl, rfl⟩
  · rw [h1] at h2; cases h2
  · rw [addNode2_nodes] at h1
    split at h1
    · rename_i hg
      cases h1
      exact ⟨hg.symm, rfl⟩
    · rw [h1] at h2; cases h2

variable [XHost]

/-! ## The discharge -/

end ConLecheX86.F2.Compose.Bridge.MkFQStore
