import ConLecheX86.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.Prove.F9.RoChunks113
import ConLecheX86.Prove.F10.HoistPX
import ConLecheX86.Prove.F10.BiInit.RoKeep249
import ConLecheX86.Compose.Bridge.FrAccBiRo
import ConLecheX86.Prove.F9.FrPreLitFlags
import ConLecheX86.Compose.Bridge.FrPreGhost
import ConLecheX86.Prove.View.HSlots
import ConLecheX86.Compose.Supply.PartFlags
import ConLecheX86.M4a.Real
import ConLecheX86.M6.BiRunLink
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Compose.ValueFamilyM

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK RO3 GrantAcc)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (BiTabs RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets biJ cPbuf_ofL)
open ConLecheX86.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5 (xgJ5 xgJ5_ok xgJ5_vi)
open ConLecheX86.Compose.Bridge.FrPreSplit12J (viOfLM)
open ConLecheX86.Compose.ValueM (MapAt mapAtOf mapAtOf_ok)
open ConLecheX86.Compose.Value (prelude3)

namespace ConLecheX86.Compose.FrPost.FrMainBlockJ5M

variable [XHost]

/-! ## The ghost and the contract family over `MapAt` -/

/-- **The stage-5 ghost at the tables of a map `mp`**: `xgJ5 a`'s fields, with bi_init's view image at the
tables `frontT mp.M`. Only `bi`'s type moves with `mp`; every other field is the call's (`mapOf a`). -/
def xgM (mp : MapAt) (a : CallArgs) :
    Args (ConLecheX86.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) hoistV where
  bi := biJ (ConLecheX86.Compose.Bridge.FrontTM.frontT mp.M) (viOfLM mp.M (Wof a) a.b.size) a
  ids := ConLecheX86.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a)
  wi := ConLecheX86.Prove.F9.FrPreLCellsM.wiOf (mapOf a) (Wof a)
    (ConLecheX86.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a))
  tb := at' (Wof a) (mapOf a).tail
  pb := (mapOf a).cPbuf
  hpb := cPbuf_ofL (Lof a)
  inA := a.inp
  inB := bytesOf a.b
  i0 := 0#64
  o := ConLecheX86.Compose.Bridge.FrPreJ.orderGhostJ (mapOf a) (Wof a)
  hi := ConLecheX86.Compose.Bridge.FrPreHcellsC16.hiOf a
  pa := a.pins
  pl := BitVec.ofNat 64 a.pb.size
  c0 := 0#64
  d0 := 0#64

/-- The ghost type of the block: a map the layout chooses, and the capped contract's ghost at its tables. -/
abbrev FAM : Type :=
  Σ mp : MapAt, Args (ConLecheX86.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) hoistV × BitVec 64

/-- The member of the contract family at a map. -/
abbrev CM (room : ConLecheX86.Model.Parse.Room) (preB : List (BitVec 8)) (D : Nat) (mp : MapAt) :
    Contract (Args (ConLecheX86.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) hoistV × BitVec 64) :=
  withArea (frMainC (ConLecheX86.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room hoistV preB) (D + 16)

/-- The call's ghost value: the map it is read at, the ghost there, the stack's low end. -/
def frxM (a : CallArgs) : FAM := ⟨mapAtOf a, (xgM (mapAtOf a) a, ConLecheX86.Prove.F9.ClCheck.ELM.lo a)⟩

/-- **At a call the capped layout returns from, the call's ghost value is at its own map and IS `xgJ5 a`.** -/
theorem frxM_ok {a : CallArgs} (hok : ElOK a) :
    frxM a = ⟨⟨mapOf a, Lof a, mapOf_is hok⟩, (xgJ5 a, ConLecheX86.Prove.F9.ClCheck.ELM.lo a)⟩ := by
  unfold frxM
  rw [mapAtOf_ok hok]
  rfl

omit [XHost] in
/-- `sigC`'s pre at a pair, unfolded one step (so that the member's pre is compared with the member's, not with
`sigC`'s through the ghost's fields). -/
theorem sigC_pre_mk {I : Type} {A : I → Type} (c : ∀ n, Contract (A n)) (n : I) (x : A n) (t : MachineData) :
    (sigC c).pre ⟨n, x⟩ t = (c n).pre x t :=
  rfl

/-! ## The block -/

end ConLecheX86.Compose.FrPost.FrMainBlockJ5M

/-! ## The axioms of what this file adds -/
