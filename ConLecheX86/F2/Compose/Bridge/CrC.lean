import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.Compose.Bridge.RefinePost
import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.ResWalk
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.Prove.View.LitView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.F2.Prove.F9.PinsC

namespace ConLecheX86.F2.Compose.Bridge.CrC

/-- The two spellings of a list of u32 cells are one. -/
theorem words32_eq (a : BitVec 64) (ws : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a ws = X86WP.Heap.pointsToWords32 a ws :=
  (ConLecheX86.F2.Prove.F7.LitC.words32_eq a ws).symm

open ConLecheX86.F2.Prove.F9.Uc

/-- Under the pin view, the H slot `k.idx` of a well-known name `k` holds the view's handle of that name. -/
theorem slot_wk {st : Store} {hs : List (BitVec 32)} {wk : Wk} (hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hw : WkOK st wk)
    (hwf : st.WF) (k : WkN) : (hs.getD k.idx 0#32).toNat = wk.get k :=
  ConLecheX86.Link.decodeN_inj hwf (hp.name (ConLecheX86.Prove.F9.Pin.gN_wk k)) (hw k)

/-- `HWk` from the pin view and the view's well-known names. -/
theorem hwk_of {st : Store} {hs : List (BitVec 32)} {wk : Wk} (hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hw : WkOK st wk)
    (hwf : st.WF) : CrForm.HWk hs wk :=
  fun k _ => slot_wk hp hw hwf k

/-- `HNames` from the pin view and the literal word's basis. -/
theorem hnames_of {st : Store} {V : EnvV} {lr : BitVec 64} {hs : List (BitVec 32)}
    (hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hb : ConLecheX86.Prove.F7.LitOk.LitBasis st V lr hs) :
    CrForm.HNames st V lr hs := by
  refine ⟨by rw [hp.1]; decide, fun p hm => ?_, hb⟩
  rw [ConLecheX86.Prove.View.slotsOf_two_wk, ConLecheX86.Prove.View.wkSlots] at hm
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
  exact hp.name (ConLecheX86.Prove.F9.Pin.gN_wk k)

end ConLecheX86.F2.Compose.Bridge.CrC
