import ConLecheX86.F2.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.F2.Prove.F9.FlushInstCapM

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.Ht

open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)

variable [XHost]

theorem es_movedGV {L2 : Lim2} (F11 Front : Outer L2) (M : LMap) (Ln : Nat) {g : DG (theOuterCM F11 Front M Ln)}
    {ws' : List (BitVec 32)} {t' : Nat} {pt pl sb sm : BitVec 64} :
    (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Ln).es
        (ConLecheX86.F2.Prove.F9.ClCheckCap.movedGV F11 Front M Ln g ws' t' pt pl sb sm).o =
      (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Ln).es g.o :=
  rfl

end ConLecheX86.F2.Compose.Supply.Ht
