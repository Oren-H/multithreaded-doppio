import ConLecheX86.F2.Prove.F9.PinsC.ReducePinCuts
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.ReducePinId

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt)

namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin

variable [XHost] (A : ArmsI)

/-! ## Two small facts about the store -/

theorem rpid_intern_node {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : st'.node? h = some v := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact (hwf.index v h).mp hx
  · exact ConLecheX86.Link.addNode2_node_place st v

/-! ## The region -/

section Regions

variable {A} {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
