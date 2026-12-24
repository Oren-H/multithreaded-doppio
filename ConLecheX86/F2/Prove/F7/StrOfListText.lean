import ConLecheX86.F2.Prove.F7.StrOfList
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StrOfList

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView)

/-- The blocks are the text's: the first function of `str_of_list.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version26.fn.str_of_list =
    ConLecheX86.Text.Version26.fn.str_of_list.take 0 ++ (code ++ ConLecheX86.Text.Version26.fn.str_of_list.drop 29) := by
  rfl

/-- **`str_of_list_expand`, the pinned text, meets its contract**: at every placement of `str_of_list.s`, given the
contracts of `of_list_on` and `str_lit_to_ctor` and the view's law of slot 17. -/
theorem str_of_list_expand_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.str_of_list k) {no ns nd : Nat}
    (hno : no + 16 ≤ nd) (hns : ns ≤ nd)
    (hol : (ofListOnK V no).Meets 0 (Kraken.Labels.label! "of_list_on"))
    (hstr : (strLitK V ns).Meets 0 (Kraken.Labels.label! "str_lit_to_ctor"))
    (hwk : ∀ (fe : EnvV) (st : Store) (hs : List (BitVec 32)), V.hOK fe st hs →
      hs.length = 4096 ∧ (hs.getD 17 0#32).toNat = fe.wk.get .stringOfListName) :
    (strExpK V nd).Meets 0 (Kraken.Labels.label! "str_of_list_expand") :=
  str_of_list_expand_meets_code V (ConLecheX86.F2.Prove.Env.Tests.placed_mid code_eq_text hk) hno hns hol hstr hwk

end Region

end ConLecheX86.F2.Prove.F7.StrOfList
