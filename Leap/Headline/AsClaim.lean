import Leap.Headline
import Leap.Headline.Claim

/-!
# The theorem about the checker's binary, with the one definition `Claim` as its type

This is the theorem to cite. `Claim` is fixed in a file that reaches nothing of the proof (`Leap/Headline/Claim.lean`), so
the line below type checks only if the theorem with its words written out (`Leap/Headline.lean`) means the same as `Claim`.
-/

namespace Leap

theorem headline.{w} : Claim.{w} := sound.{w}

end Leap
