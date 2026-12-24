import ConLecheX86.F2.FlushCone.Cap16.PromoteFromGen
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsTstr
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsTop
import ConLecheX86.F2.FlushCone.Cap16.MakersDwlC16Text

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model (Store)
open ConLecheX86.Prove.Store (Tables2)

namespace ConLecheX86.F2.Prove.Cap16.FlushAll

theorem goKid_pv [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (LF : ConLecheX86.F2.Prove.Cap16.Makers54C16.Lifts) :
    ConLecheX86.F2.Prove.Cap16.Top.Meets110.GoM ConLecheX86.F2.Prove.Cap16.Part119.PV ∧
      ConLecheX86.F2.Prove.Cap16.Top.Meets110.KidM ConLecheX86.F2.Prove.Cap16.Part119.PV :=
  ConLecheX86.F2.Prove.Cap16.Whole648C16.goKid_c16 ConLecheX86.F2.Prove.Cap16.Part119.PV
    (ro := ConLecheX86.Text.Version37.rodata)
    (ConLecheX86.F2.Prove.Cap16.Makers54C16.makers_pv_f2 (ro := ConLecheX86.Text.Version37.rodata) LF)
    (ConLecheX86.F2.Prove.Cap16.Makers54C16.hint_pv_f2 (ro := ConLecheX86.Text.Version37.rodata) LF)

theorem fromGen_pv [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (src : Store) (sb : Nat) (old : List (BitVec 32)) :
    ConLecheX86.F2.Prove.Cap16.Top.FromGen (movT ConLecheX86.F2.Prove.Cap16.Part119.PV src sb old) :=
  ConLecheX86.F2.Prove.Cap16.Whole648C16.fromGen_c16 (movT ConLecheX86.F2.Prove.Cap16.Part119.PV src sb old)
    (ro := ConLecheX86.Text.Version37.rodata) payloadLaw_movT
    (ConLecheX86.F2.Prove.Cap16.Top.Units.above_movT ConLecheX86.F2.Prove.Cap16.Top.Units.above_PV src sb old)

end ConLecheX86.F2.Prove.Cap16.FlushAll
