import ConLecheX86.F2.Entries.Contracts
import ConLecheX86.Prove.F9.ClCheckCapE

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)

namespace ConLecheX86.F2.Entries

/-- **The memory access of a host of the second call's shape** at `h`'s placement: the pin data readable, the
work region readable and writable, the text's image readable (`CallAccFold` without the return cell). -/
def FoldHostOK [h : Host] (X : XHost) (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : Prop :=
  X.toHost = h ∧
  @RdOK X a.pins a.pb.size ∧ @RdOK X a.work a.wlen ∧ @WrOK X a.work a.wlen ∧
    ∀ x, @ConLecheX86.Check.V2.ImageSet h code ro k0 k1 x → X.rd x

def ExtraCells (a : CallArgs) (top B : BitVec 64) : SepProp :=
  ((Wof a + 1216#64) ↦₆₄ top) ∗ ((Wof a + 2144#64) ↦₆₄ B) ∗ memRegion (Wof a) 56 ∗
    ((Wof a + 4088#64) ↦₆₄ Wof a) ∗ ((Wof a + 512#64) ↦₆₄ Wof a) ∗
    ((Wof a + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof a)) ∗ ((Wof a + 1408#64) ↦₆₄ a.inp) ∗
    ((Wof a + 520#64) ↦₆₄ BitVec.ofNat 64 a.b.size) ∗ memRegion (top - 8#64) 8

def JunctionF2 [XHost] (M : CallArgs → ConLecheX86.Prove.F9.Top.TopModel) (E : ∀ a, (M a).I.G → Prop)
    (ElOK : CallArgs → Prop) (TierIn : CallArgs → SepProp) (top B lo : CallArgs → BitVec 64) (a : CallArgs) :
    SepProp :=
  ⌜ElOK a⌝ ∗
    ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (M a).I (E a) a.b a.pb (Wof a) (B a) (lo a) (top a - 8#64) ∗
    TierIn a ∗ ExtraCells a (top a) (B a)

end ConLecheX86.F2.Entries
