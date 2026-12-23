import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

/-- T_APP's limit and count are the same in both images. -/
def AppKeep (a b : StoreImg2) : Prop := b.tapp.limit = a.tapp.limit ∧ b.tapp.count = a.tapp.count

theorem AppKeep.refl (a : StoreImg2) : AppKeep a a := ⟨rfl, rfl⟩

end ConLecheX86.F2.Prove.Store
