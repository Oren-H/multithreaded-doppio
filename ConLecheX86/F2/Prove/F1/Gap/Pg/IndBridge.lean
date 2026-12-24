import ConLecheX86.F2.Prove.F1.Gap.IndPack
import ConLecheX86.F2.Prove.F1.Gap.ListPack
import ConLecheX86.F2.Prove.F1.Gap.Obj.Ind

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

variable [XHost]

theorem pgIndG_of {d : Nat} {e : Int64} (h : ConLecheX86.Prove.F1.PlacedInd.pgIndC.Meets d e) : pgIndG.Meets d e :=
  refineP h fun y t ha hacc => by
    refine ⟨⟨y.x, y.ids.rd⟩, emp, ?_, ha, hacc, fun s hs => ?_, fun _ _ h => h⟩
    · rw [sepConj_emp]
      simp only [pgIndG, ConLecheX86.Prove.F1.PlacedInd.pgIndC, ConLecheX86.Prove.F1.PgInd.pgIndC, idCells_rd]
      exact entails_refl _
    · rw [sepConj_emp]
      simp only [pgIndG, ConLecheX86.Prove.F1.PlacedInd.pgIndC, ConLecheX86.Prove.F1.PgInd.pgIndC, idCells_rd]
      refine sepExists_elim fun c' => pure_elim fun ⟨n, v, dN, dd, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ => ?_
      exact Entails.pure_right hs (Entails.sepExists_right c' (Entails.pure_right ⟨n, v, dN, dd, a1, a2, a3, a4, a5, a6.symm, a7, a8, a9, a10⟩ (entails_refl _)))

end ConLecheX86.F2.Prove.F1.Gap.PgL
