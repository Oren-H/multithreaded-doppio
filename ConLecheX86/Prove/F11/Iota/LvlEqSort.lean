import ConLecheX86.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.Prove.Lvl.EquivC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.Arm

namespace ConLecheX86.Prove.F11.Iota.LvlEq

variable [XHost] (V : KView)

omit [XHost] in
theorem ocode_one {r : Option Bool} {w : BitVec 64} (h : w.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode r)
    (h1 : BitVec.setWidth 32 w = 1#32) : r = some true := by
  have := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth, h] at this
  cases r with
  | none => simp [ConLecheX86.Prove.Lvl.LvlC.ocode] at this
  | some b => cases b <;> simp_all [ConLecheX86.Prove.Lvl.LvlC.ocode]

omit [XHost] in
theorem ocode_ne_one {r : Option Bool} {w : BitVec 64} (h : w.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode r)
    (h1 : (BitVec.setWidth 32 w == 1#32) = false) : (r == some true) = false := by
  cases r with
  | none => rfl
  | some b =>
    cases b
    · rfl
    · exfalso
      simp only [beq_eq_false_iff_ne, ne_eq] at h1
      apply h1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, h, ConLecheX86.Prove.Lvl.LvlC.ocode]
      rfl

omit [XHost] in
theorem sort_lt {st : Store} (hwf : st.WF) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    @LT.lt Nat instLTNat u h := by
  have hn := ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv
  have hk : ∀ c ∈ [u], c < h := hwf.kids_lt hn
  exact hk u (List.mem_singleton_self u)

end ConLecheX86.Prove.F11.Iota.LvlEq
