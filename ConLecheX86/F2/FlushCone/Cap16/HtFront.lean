import ConLecheX86.F2.Compose.Supply.HtSmall

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.HtFront

open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.ClCheckCap (movedG)

section
variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- **The front's three ENV facts at a ghost**: the scan word
is ENV's first free word, `eb + 8 et`; `8 et` fits; ENV's words fit below `2^64`. -/
def FrontEnvW {L2 : Lim2} {F11 Front : Outer L2} {M : LMap} {Ln : Nat} (g : DG (theOuterCM F11 Front M Ln)) :
    Prop :=
  (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Ln).es g.o =
      g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et) ∧
    8 * g.w.env.et < 2 ^ 64 ∧ g.w.env.eb.toNat + 8 * g.w.env.ews.length < 2 ^ 64

theorem es_movedG {L2 : Lim2} {F11 Front : Outer L2} {M : LMap} {Ln : Nat} (g : DG (theOuterCM F11 Front M Ln))
    (wt : List (BitVec 32)) :
    (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Ln).es (movedG F11 Front M Ln g wt).o =
      (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Ln).es g.o := by
  unfold movedG
  exact ConLecheX86.F2.Compose.Supply.Ht.es_movedGV F11 Front M Ln

end

end ConLecheX86.F2.Prove.Cap16.HtFront
