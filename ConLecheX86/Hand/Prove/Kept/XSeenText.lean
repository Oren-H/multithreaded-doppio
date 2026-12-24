import ConLecheX86Text.Version26
import ConLecheX86.Hand.Prove.Kept.XSeen
import ConLecheX86.Hand.Prove.Kept.XSeenBy

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.Kept.XSeenBy

theorem text_eq : ConLecheX86.Text.Version26.fn.kr_x_seen = XSeen.code ++ code := by rfl

/-- **`kr_x_seen` meets its contract at the text's placement.** -/
theorem kr_x_seen_meets_text [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.kr_x_seen k)
    (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) :
    XSeen.xsC.Meets 72 (Kraken.Labels.label! "kr_x_seen") :=
  XSeen.kr_x_seen_meets (k := k) (by rw [text_eq] at hk; exact hk.append_left) hfar

/-- **`kr_x_seen_by` meets its contract at the text's placement.** -/
theorem kr_x_seen_by_meets_text [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.kr_x_seen k)
    (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) :
    xsC.Meets 72 (Kraken.Labels.label! "kr_x_seen_by") := by
  rw [text_eq] at hk
  exact kr_x_seen_by_meets hk.append_right hfar

end ConLecheX86.Hand.Prove.Kept.XSeenBy
