import ConLecheX86Text.Version9
import ConLecheX86.Hand.Prove.Kept.XSeen

open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.Kept.XSeen

theorem code_eq_text : code = ConLecheX86.Text.Version9.fn.kr_x_seen := by rfl

/-- **`kr_x_seen` meets its contract at the text's placement.** -/
theorem kr_x_seen_meets_text [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.kr_x_seen k) :
    xsC.Meets 0 (Kraken.Labels.label! "kr_x_seen") :=
  kr_x_seen_meets (k := k) (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.Kept.XSeen
