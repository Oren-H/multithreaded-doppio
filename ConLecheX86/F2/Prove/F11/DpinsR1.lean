import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsR1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R1

open_if_ns ConLecheX86.Prove.F11.Pins.R1
theorem memC_eq (a : IArgs T PinsA) (w : W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (o24 : Option (BitVec 64)) (o32 : Option (BitVec 32)) (ob : Option (List (BitVec 8))) (r : BitVec 64) :
    MemC T a w R ra t g o24 o32 ob r = W.cells a.a w ∗ (FrameM t ra a.rt o24 o32 ob r ∗ KCells T.V a.S a.B g.x ∗
      KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.top a.rl ∗ Lists a.rt g.L g.lv g.top ∗
      memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) := by
  unfold MemC; ac_rfl

/-- A read-only piece of the views put in front of a cut's memory, the views kept. -/
theorem sat_get0 {a : IArgs T PinsA} {w : W} {R : SepProp} {ra : Int64} {t : MachineData} {g : G T}
    {o24 : Option (BitVec 64)} {o32 : Option (BitVec 32)} {ob : Option (List (BitVec 8))} {r : BitVec 64}
    {X : SepProp} {m : Mem 64} (hs : W.cells a.a w ⊢ X ∗ anyHeap) (hm : m ⊨ MemC T a w R ra t g o24 o32 ob r) :
    m ⊨ X ∗ MemC T a w R ra t g o24 o32 ob r := by
  rw [memC_eq] at hm ⊢
  exact sat_ro_get (ROPlain.wcells _ _) hs hm

end R1

end ConLecheX86.F2.Prove.F11.Pins
