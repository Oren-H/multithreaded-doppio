import ConLecheX86.F2.Prove.F1.Gap.Obj.DescId

open Kraken.X64

open X86WP.Heap X86WP.Mech
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

namespace ConLecheX86.Prove.F1.PlacedObj

theorem descWords_tie_l : ∀ k ∈ [1, 2, 3, 4, 5], descWords k = Desc.descWords k := by decide +kernel

/-- **The words of a descriptor.** -/
theorem descWords_tie {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) : descWords k = Desc.descWords k := descWords_tie_l k (mem5 h1 h5)

variable [XHost]

/-- **The five descriptors in memory.** -/
theorem descImg_tie : DescImg = Desc.DescImg := by
  unfold DescImg Desc.DescImg
  rw [descWords_tie (k := 1) (by decide) (by decide), descWords_tie (k := 2) (by decide) (by decide), descWords_tie (k := 3) (by decide) (by decide),
    descWords_tie (k := 4) (by decide) (by decide), descWords_tie (k := 5) (by decide) (by decide)]

end ConLecheX86.Prove.F1.PlacedObj
