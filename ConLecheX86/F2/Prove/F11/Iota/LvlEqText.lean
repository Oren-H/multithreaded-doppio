import ConLecheX86.F2.Prove.F11.Iota.LvlEq
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.LvlEq

open_if_ns ConLecheX86.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

theorem code_eq_text2 : ConLecheX86.F2.Prove.F11.Iota.LvlEq.code = ConLecheX86.Text.F2.fn.ib_lvl_eq := by rfl

theorem ib_lvl_eq_meets [I : IndCtx RState] (hI : ILaw I) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_lvl_eq k) (n : Nat)
    (heq : (F2.Prove.Lvl.Equiv.equivK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (heqL : (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    (lvlEqC V n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq") :=
  lvlEq_meets_code V hI (code_eq_text2 ▸ hk) n heq heqL

end ConLecheX86.F2.Prove.F11.Iota.LvlEq
