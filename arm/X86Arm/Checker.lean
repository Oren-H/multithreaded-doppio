import X86Arm.Joined

/-!
# The translation of a text with two entries

`translateText` is what `arm/build.sh` runs on the checker's text, and `translateText_twoStep` is the theorem about it,
without a side condition: what it accepts keeps the two-call statement.
-/

namespace X86Arm

open ConLecheX86.Check ConLecheX86.Check.Strong

/-- Between the code and the data. A placement may give this directive any size, so it stands for the space between the
two segments. -/
def gapDir : Nat := 4096

/-- Each directive with the flags that are live before it. -/
def annotate (live : Nat → Live) : List XDir → Nat → List (Live × XDir)
  | [], _ => []
  | d :: ds, k => (live k, d) :: annotate live ds (k + 1)

theorem annotate_snd (live : Nat → Live) (ds : List XDir) (k : Nat) : (annotate live ds k).map Prod.snd = ds := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih => simp [annotate, ih]

/-- **The AArch64 program of the text with the code `code` and the read-only data `ro`.** `live` and `L` are the live
flags at each directive and at each label. They need not be right: a wrong annotation is refused. -/
def translateText (live : Nat → Live) (L : LabelLive) (code ro : XProg) : Option AProg :=
  if L V2.PARSE_ENTRY = some .none ∧ L V2.FOLD_ENTRY = some .none then
    translate L (annotate live (code ++ [.align gapDir none] ++ ro) 0)
  else none

/-- **What is proved about the two calls of an x86-64 text holds of its translation**, with the same claim. -/
theorem translateText_twoStep {Claim : CallArgs → BitVec 64 → Prop} {code ro : XProg}
    (hx : TwoStepStatementWith Claim code ro) {live : Nat → Live} {L : LabelLive} {q : AProg}
    (h : translateText live L code ro = some q) : TwoStep q Claim := by
  unfold translateText at h
  split at h
  · rename_i hL
    exact twoStep_arm hx h (annotate_snd _ _ _) (by simp) hL.1 hL.2
  · cases h

end X86Arm
