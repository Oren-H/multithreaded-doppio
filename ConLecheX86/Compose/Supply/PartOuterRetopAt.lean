import ConLecheX86.Prove.F9.ClCheckCapOuterRetop
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Compose.Supply.InitAtEntry
import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.Prove.F9.FlushInstTheM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheckCap (retopSt OuterRetop pinsCells_retopC16 frontCells_any)
open ConLecheX86.Compose.ValueM (mapAtOf viewsAt)

namespace ConLecheX86.Compose.Supply.PartOuterRetopAt

def OuterRetopAt [XHost] (M : LMap) (rd : ConLecheX86.Model.Parse.LineReader) (room : ConLecheX86.Model.Parse.Room)
    (cap : Nat) (preB : ByteArray)
    (init : Nat → ConLecheX86.Model.Store → (ConLecheX86.Model.knotCore ConLecheX86.Model.m3Bodies).CS)
    (F11 Front : Outer) : Prop :=
  ∀ (S B : BitVec 64) (σ : St) (o : (ConLecheX86.Compose.OuterAll.C16.theOuter F11 Front).O)
    (rs : List ConLecheX86.Model.DeclH),
    (∃ b pb, (ConLecheX86.Model.theCheckerM3RAt rd room cap preB init).front b pb = .ok (σ, rs)) →
    σ.core.store.WF →
    (ConLecheX86.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ o ⊢
      (ConLecheX86.Compose.OuterAll.C16.theOuter F11 Front).cells S B (retopSt M.arenaWords σ) o

variable [XHost]

end ConLecheX86.Compose.Supply.PartOuterRetopAt
