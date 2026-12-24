import Doppio.Headline
import Doppio.Headline.Claim

/-!
# The theorem about the checker's binary, with the one definition `Claim` as its type

This is the theorem to cite. `Claim` is fixed in a file that reaches nothing of the proof (`Doppio/Headline/Claim.lean`), so
the line below type checks only if the theorem with its words written out (`Doppio/Headline.lean`) means the same as `Claim`.
-/

namespace Doppio

theorem headline.{w} : Claim.{w} := sound.{w}

end Doppio
