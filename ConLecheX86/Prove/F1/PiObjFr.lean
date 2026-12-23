import ConLecheX86.Prove.F1.PiObjBase

open Kraken.X64

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

/-- Before the first member no row is among the seen bits. -/
theorem fst_nil (x : OArgs) : FSt x 0 x.c := by
  refine ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h,
    fun _ => ⟨fun _ => (tops x.c, tops x.c), fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ h => by simp at h⟩⟩

/-- The fuel word is not part of the freshness. -/
theorem fst_fuel {x : OArgs} {sn : Nat} {cc : Cells} (h : FSt x sn cc) (f : BitVec 64) :
    FSt x sn { cc with fuel := f } :=
  ⟨h.nl, h.nl2, h.rl, h.ind⟩

end ConLecheX86.Prove.F1.PiObj
