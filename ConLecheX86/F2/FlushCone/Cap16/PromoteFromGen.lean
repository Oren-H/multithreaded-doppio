import ConLecheX86.F2.FlushCone.Cap16.MovedCall
import ConLecheX86.F2.FlushCone.Cap16.MakersDwlC16
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets648
import ConLecheX86.Check.Final

open Kraken.X64

open ConLecheX86.Model (Store)

namespace ConLecheX86.F2.Prove.Cap16.FlushAll

theorem payloadLaw_movT [X86WP.XHost] {src : Store} {sb : Nat} {old : List (BitVec 32)} :
    ConLecheX86.F2.Prove.Cap16.Top.Meets110.PayloadLaw (movT ConLecheX86.F2.Prove.Cap16.Part119.PV src sb old) :=
  fun hv => ConLecheX86.F2.Prove.Cap16.Makers54C16.payloadLaw_pv hv.1

end ConLecheX86.F2.Prove.Cap16.FlushAll
