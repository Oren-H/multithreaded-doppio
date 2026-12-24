import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.ClCheckCapOuterRetop
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.Hand.F2.Compose.Supply.TopModelM3AtR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.ClCheckCap (retopSt pinsCells_retopC16 frontCells_any)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

namespace ConLecheX86.F2.Compose.Supply.PartOuterRetopAt

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

def OuterRetopAt [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {L2 : Lim2} (M : LMap) (rd : ConLecheX86.Model.Parse.LineReader)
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

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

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

end ConLecheX86.F2.Compose.Supply.PartOuterRetopAt
