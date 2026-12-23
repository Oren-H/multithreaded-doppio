import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Compose.Values.FrPreDeclM
import ConLecheX86.F2.Compose.Values.FrPreM

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F1.PgView (RestFam)
open ConLecheX86.Prove.F10.Prep (OrderImg)
open ConLecheX86.F2.Prove.F10.FrMainC16 (OrdRoom BcapKeep)
open ConLecheX86.F2.Compose.Values.FrPreDeclM (declImg0 caps)
open ConLecheX86.F2.Compose.Values.FrPreM (orderGhost orderGhost_len)

namespace ConLecheX86.F2.Compose.Values.OrdRoomFc

def KeepsCaps (F : RestFam) : Prop :=
  ∀ wi w, F.keep wi w → (F.d w).cap = (F.d wi).cap ∧ (F.d w).bcap = (F.d wi).bcap

namespace Fam

end Fam

section
variable [X86WP.XHost]
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F1.PgView (LImg)

theorem ordRoom_keep (cap : Nat) (wi : LImg) :
    ∀ w, (lineFc cap).keep wi w → ((lineFc cap).d w).cap = ((lineFc cap).d wi).cap :=
  fun _ h => h.2.1

theorem bcapKeep (cap : Nat) (wi : LImg) : BcapKeep (lineFc cap) wi :=
  fun _ h => h.2.2.1

theorem ordRoom_of (cap : Nat) (wi : LImg) (o : OrderImg) (h1 : wi.d.cap ≤ o.cells.length)
    (h2 : wi.d.cap ≤ 2 ^ 28) : OrdRoom (lineFc cap) wi o :=
  ⟨h1, h2, ordRoom_keep cap wi⟩

theorem ordRoom_wiOf {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (cap : Nat) (wi : LImg)
    (hd : wi.d = declImg0 M W) : OrdRoom (lineFc cap) wi (orderGhost M W) := by
  refine ordRoom_of cap _ _ ?_ ?_
  · show wi.d.cap ≤ (orderGhost M W).cells.length
    rw [hd, orderGhost_len]
    exact Nat.le_refl _
  · show wi.d.cap ≤ 2 ^ 28
    rw [hd]
    exact (caps hM).2.1

theorem bcapKeep_wiOf (cap : Nat) (wi : LImg) : BcapKeep (lineFc cap) wi :=
  bcapKeep cap wi

end

end ConLecheX86.F2.Compose.Values.OrdRoomFc
