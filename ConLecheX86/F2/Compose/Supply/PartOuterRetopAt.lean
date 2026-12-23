import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.ClCheckCapOuterRetop
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.ClCheckCap (retopSt pinsCells_retopC16 frontCells_any)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)

namespace ConLecheX86.F2.Compose.Supply.PartOuterRetopAt

def OuterRetopAt [XHost] {L2 : Lim2} (M : LMap) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (init : Nat → ConLecheX86.Model.Store →
      (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)).CS)
    (F11 Front : Outer L2) : Prop :=
  ∀ (S B : BitVec 64) (σ : St L2) (o : (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).O)
    (rs : List ConLecheX86.Model.DeclH),
    (∃ b pb, (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB init).front b pb = .ok (σ, rs)) →
    σ.core.store.WF2 →
    (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ o ⊢
      (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B (retopSt M.arenaWords σ) o

variable [XHost]

theorem outerRetopAt_of {L2 : Lim2} (M : LMap) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (init : Nat → ConLecheX86.Model.Store →
      (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)).CS)
    (F11 Front : Outer L2)
    (hF : ∀ (S B : BitVec 64) (σ σ' : St L2) (o : F11.O), F11.cells S B σ o = F11.cells S B σ' o)
    (hP : ∀ (S B : BitVec 64) (σ σ' : St L2) (o : Front.O), Front.cells S B σ o = Front.cells S B σ' o) :
    OuterRetopAt M rd room cap preB init F11 Front := by
  intro S B σ o _ _ hwf
  rw [ConLecheX86.F2.Compose.OuterAll.C16.theOuter_cells, ConLecheX86.F2.Compose.OuterAll.C16.theOuter_cells]
  exact sepConj_mono (pinsCells_retopC16 M.arenaWords S B o.1 hwf)
    (sepConj_mono (Entails.of_eq (hF S B σ (retopSt M.arenaWords σ) o.2.1))
      (Entails.of_eq (hP S B σ (retopSt M.arenaWords σ) o.2.2)))

theorem outerRetopAt_theM {L2 : Lim2} (M : LMap) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (init : Nat → ConLecheX86.Model.Store →
      (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)).CS) :
    OuterRetopAt M rd room cap preB init (ConLecheX86.F2.Compose.OuterF11M.outer (L2 := L2) M)
      ConLecheX86.F2.Compose.OuterFront.outer :=
  outerRetopAt_of M rd room cap preB init _ _ (fun _ _ _ _ _ => rfl)
    (fun S B σ σ' o => frontCells_any S B σ σ' o)

/-- The views a call is read at, with its type written out. -/
noncomputable abbrev vAt (a : CallArgs) : ConLecheX86.F2.Compose.Views :=
  viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size

/-- **`OuterRetopAt` at a call, at the twin's front**: the map, the views' model parameters (limits
`(mapAtOf a).M.lim2 a.b.size`), and the twin's entry state `initOf (mapAtOf a).M`. -/
theorem outerRetopAt_call (a : CallArgs) :
    OuterRetopAt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (vAt a).rd (vAt a).room (vAt a).cap
      (vAt a).preB (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer :=
  outerRetopAt_theM _ _ _ _ _ _

end ConLecheX86.F2.Compose.Supply.PartOuterRetopAt
