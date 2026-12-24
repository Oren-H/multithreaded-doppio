import ConLecheX86Text.Version30
import ConLecheX86.Hand.Prove.F7.DomMatch.Knot
import ConLecheX86.Hand.Prove.F7.DomMatch.GoArmAppF
import ConLecheX86.Hand.Prove.F7.DomMatch.GoArmBinB
import ConLecheX86.Hand.Prove.F7.DomMatch.GoArmProj
import ConLecheX86.Hand.Prove.F7.DomMatch.GoLet
import ConLecheX86.Hand.Prove.F7.DomMatch.GoApp
import ConLecheX86.Hand.Prove.F7.DomMatch.GoBin
import ConLecheX86.Hand.Prove.F7.DomMatch.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DomMatch

open ConLecheX86.F2.Prove.F7 (KView domMatchGoK)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (ArmsOK goC_meets_code r_app r_app_f r_bin r_bin_b r_lett r_proj)
open ConLecheX86.Hand.Prove.F7.DomMatch.Code (codeG code_eq_text)

variable [XHost]

/-- The six arm regions of `dom_match_go`, at every place of its code. -/
theorem armsOK {k : Nat} (hk : XInfixAt codeG k) : ArmsOK k :=
  ⟨r_app hk, r_app_f hk, r_bin hk, r_bin_b hk, r_lett hk, r_proj hk⟩

end ConLecheX86.Hand.Prove.F7.DomMatch
