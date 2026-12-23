import ConLecheX86.Prove.F9.ClCheckCapSmall
import ConLecheX86.Compose.OuterCap
import ConLecheX86.M4a.FrontPacked
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Store.TabsZero

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws topW EnvCellsR RecLiveW fvW)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (cellsAt nb)
open ConLecheX86.Prove.Cap (Args reads inWords outWords scrBase scrMark)
open ConLecheX86.Compose.OuterCap (CapG CapPureM CapTie capCells capOuterM theOuterCM theOuterCM_cells smallBit_small)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## The front keeps the model's capacity -/

/-- The retopped state as a constructor term. -/
theorem retopSt_store (A : Nat) (σ : St) :
    (retopSt A σ).rs.store =
      σ.core.store.restrict (fun h => decide (h < σ.core.store.top)) (scrBase σ.core.store.top) A :=
  rfl

section
variable [XHost] (F11 Front : Outer) (M : LMap) (Ln : Nat)

variable {F11 Front M Ln} {g : DG (theOuterCM F11 Front M Ln)} {ws' : List (BitVec 64)} {t' : Nat}
  {pt pl sb sm : BitVec 64}

end

section
variable [XHost] (F11 Front : Outer) (M : LMap) (Ln : Nat)

end

/-! ## The named model facts -/

section
variable [XHost] (M : LMap) (rd : ConLecheX86.Model.Parse.LineReader) (room : ConLecheX86.Model.Parse.Room)
  (cap : Nat) (preB : ByteArray)

def OuterRetop (F11 Front : Outer) : Prop :=
  ∀ (S B : BitVec 64) (σ : St) (o : (ConLecheX86.Compose.OuterAll.C16.theOuter F11 Front).O)
    (rs : List ConLecheX86.Model.DeclH),
    (∃ b pb, (ConLecheX86.Model.theCheckerM3R rd room cap preB).front b pb = .ok (σ, rs)) →
    σ.core.store.WF →
    (ConLecheX86.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ o ⊢
      (ConLecheX86.Compose.OuterAll.C16.theOuter F11 Front).cells S B (retopSt M.arenaWords σ) o

end

/-! ## The law -/

section
variable [XHost] {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
  {preB : ByteArray}

end

end ConLecheX86.Prove.F9.ClCheckCap
