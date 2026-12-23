import ConLecheX86.Prove.F11.G2.EnvForms

open Kraken.X64

@[expose] public section

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

/-- The overlay shape from the pop's view equation: the dropped entries are the prefix. This is the direction
the seams give (`SeamF.feVeq`) and the law asks for. -/
theorem append_of_popOvlTo {fe0 fe1 : EnvV} (h : fe1.popOvlTo fe0.ovl.length = fe0) :
    fe1.base = fe0.base ∧ fe1.wk = fe0.wk ∧
      fe1.ovl = fe1.ovl.take (fe1.ovl.length - fe0.ovl.length) ++ fe0.ovl := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [EnvV.popOvlTo] using congrArg EnvV.base h
  · simpa [EnvV.popOvlTo] using congrArg EnvV.wk h
  · have ho : fe1.ovl.drop (fe1.ovl.length - fe0.ovl.length) = fe0.ovl := by
      simpa [EnvV.popOvlTo] using congrArg EnvV.ovl h
    calc fe1.ovl
        = fe1.ovl.take (fe1.ovl.length - fe0.ovl.length) ++
            fe1.ovl.drop (fe1.ovl.length - fe0.ovl.length) := (List.take_append_drop _ _).symm
      _ = fe1.ovl.take (fe1.ovl.length - fe0.ovl.length) ++ fe0.ovl := by rw [ho]

end ConLecheX86.Prove.F11
