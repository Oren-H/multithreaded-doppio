import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.G7aEtaCode
import ConLecheX86.Prove.F7.RecEtaTeleM
import ConLecheX86.Prove.F5.Spine
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.StructEtaExpand

/-! ## The model's runs -/

section Model

variable {e : Bool} {kn : KnotH} {fe : EnvV}

end Model

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

/-! ## Stack arithmetic -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

end ConLecheX86.Prove.F7.StructEtaExpand
