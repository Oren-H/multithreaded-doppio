import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.Env.View
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.FnzFrame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FnzFrame
open_if_ns ConLecheX86.Prove.F7.FnzFrame
open_if_ns ConLecheX86.Prove

/-- **The handles lie at that place**: `ListAt` of the area's word list gives `KLoc.Holds` for every prefix.
`hb` and `hws` are the caller's facts about the area (`KLoc.Holds` asks for `hb` in exactly that shape). -/
theorem lps_holds {ws : List (BitVec 64)} {lim q0 n : Nat} {L : List Handle}
    {img : ConLecheX86.Prove.Store.StoreImg2} {e : EnvImg} {base : BitVec 64}
    (hb : base = e.eb ∨ base = e.rb) (hws : areaWs e base = ws) (hlim : lim ≤ ws.length)
    (hL : ListAt ws lim q0 L) (hn : n ≤ L.length) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e n L (KLoc.env base (2 * q0 + 1)) := by
  obtain ⟨hcap, -, hcell⟩ := hL
  refine ⟨hb, ?_, ?_⟩
  · rw [hws]
    unfold listWords at hcap
    omega
  · intro i hi
    have hiL : i < L.length := Nat.lt_of_lt_of_le hi hn
    rw [hws, u32W_eq_u32At, hcell i hiL, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiL, Option.getD_some]

end ConLecheX86.F2.Prove.F7.FnzFrame
