import ConLecheX86.F2.Compose.SketchC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose (AgainAny)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Compose.FrPost.AreasZero (AreasZ meet)

namespace ConLecheX86.F2.Entries

/-- **The front's part `F` with the zero areas on one heap**, beside the extra words of the state block and the copy's place. -/
def AreasJ (ok : Prop) (F : SepProp) (a : CallArgs) (top B : BitVec 64) : SepProp :=
  ⌜ok⌝ ∗ (meet (F ∗ anyHeap) (AreasZ a ∗ anyHeap) ∗ (ExtraCells a top B ∗ AgainAny (Wof a)))

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- **The junction with the areas at the parts `P`.** -/
abbrev JA [XHost] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs) : SepProp :=
  AreasJ (P.ElOK a) (FrontOutRQ (P.M a).I (P.Q a) a.b a.pb (Wof a) (P.B a) (P.lo a) (P.top a - 8#64) ∗ P.TierIn a) a (P.top a) (P.B a)

/-- **The junction with the areas, of parts given at every placed host of a checked call, at every host**: the form of `JOfPartsC`. -/
def JOfPartsA {code ro : Program} {k0 k1 : Nat}
    (S : ∀ [XHost] [HostOf code ro], ConLecheX86.Check.Code code k0 → ConLecheX86.Check.Code ro k1 → PartsF2 code ro k0 k1) :
    ∀ [XHost], CallArgs → SepProp :=
  fun a => ∃∗ hH : HostOf code ro, ∃∗ hc : ConLecheX86.Check.Code code k0, ∃∗ hr : ConLecheX86.Check.Code ro k1, JA (@S _ hH hc hr) a

theorem jOfPartsA_in {code ro : Program} [XHost] [hH : HostOf code ro] {k0 k1 : Nat}
    (S : ∀ [XHost] [HostOf code ro], ConLecheX86.Check.Code code k0 → ConLecheX86.Check.Code ro k1 → PartsF2 code ro k0 k1)
    (hc : ConLecheX86.Check.Code code k0) (hr : ConLecheX86.Check.Code ro k1) (a : CallArgs) : JA (S hc hr) a ⊢ JOfPartsA S a :=
  fun _ hj => ⟨hH, hc, hr, hj⟩

theorem jOfPartsA_out {code ro : Program} [XHost] [HostOf code ro] {k0 k1 : Nat}
    (S : ∀ [XHost] [HostOf code ro], ConLecheX86.Check.Code code k0 → ConLecheX86.Check.Code ro k1 → PartsF2 code ro k0 k1)
    (hc : ConLecheX86.Check.Code code k0) (hr : ConLecheX86.Check.Code ro k1) (a : CallArgs) : JOfPartsA S a ⊢ JA (S hc hr) a :=
  fun _ ⟨_, _, _, hj⟩ => hj

end ConLecheX86.F2.Entries
