import ConLecheX86.F2.Compose.Bridge.StackMasks
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.Bridge.FrPreJ
import ConLecheX86.F2.Compose.Bridge.FrPreIdsM
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.F2.Compose.Values.FrPreDeclM
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Compose.Bridge.FrPreSplit12J
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Values.PartFrSideM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.ClCheckJoinAssemble
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Model.Layout
import ConLecheX86.Compose.FrPost.FrMainBlockJ5M

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI_SM C_BIH)
open ConLecheX86.Check (Code CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ (biJ cPbuf_ofL)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5 xgJ5_ok xgJ5_vi)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit12J (viOfLM)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf mapAtOf_ok)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5M (sigC_pre_mk)

namespace ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M

variable [XHost]

/-! ## The ghost and the contract family over `MapAt` -/

/-- **The stage-5 ghost at the tables of a map `mp`**: `xgJ5 a`'s fields, with bi_init's view image at the
tables `frontT mp.M`. Only `bi`'s type moves with `mp`; every other field is the call's (`mapOf a`). -/
def xgM (mp : MapAt) (a : CallArgs) :
    Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) hoistV where
  bi := biJ (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (viOfLM mp.M (Wof a) a.b.size) a
  ids := ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)
  wi := ConLecheX86.Prove.F9.FrPreLCellsM.wiOf (mapOf a).toLMap (Wof a)
    (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a))
  tb := at' (Wof a) (mapOf a).tail
  pb := (mapOf a).cPbuf
  hpb := cPbuf_ofL (Lof a)
  inA := a.inp
  inB := bytesOf a.b
  i0 := 0#64
  o := ConLecheX86.F2.Compose.Bridge.FrPreJ.orderGhostJ (mapOf a) (Wof a)
  hi := ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hiOf a
  pa := 0#64
  pl := 0#64
  c0 := 0#64
  d0 := 0#64
  sm := ConLecheX86.Compose.OuterCap.smallBit (Lof a)

/-- The ghost type of the block: a map the layout chooses, and the capped contract's ghost at its tables. -/
abbrev FAM : Type :=
  Σ mp : MapAt, Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) hoistV × BitVec 64

/-- The member of the contract family at a map. -/
abbrev CM (room : ConLecheX86.Model.Parse.Room) (preB : List (BitVec 8)) (D : Nat) (mp : MapAt) :
    Contract (Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) hoistV × BitVec 64) :=
  withArea (frMainC (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room hoistV preB) (D + 16)

/-- The call's ghost value: the map it is read at, the ghost there, the stack's low end. -/
def frxM (a : CallArgs) : FAM := ⟨mapAtOf a, (xgM (mapAtOf a) a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)⟩

/-- **At a call the capped layout returns from, the call's ghost value is at its own map and IS `xgJ5 a`.** -/
theorem frxM_ok {a : CallArgs} (hok : ElOK a) :
    frxM a = ⟨⟨mapOf a, Lof a, mapOf_is hok⟩, (xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)⟩ := by
  unfold frxM
  rw [mapAtOf_ok hok]
  rfl

/-! ## `fr_pre`'s bridge, as a named hypothesis -/

def FrPreJ5Stmt : Prop :=
  ∀ {code ro : Program} {k0 k1 : Nat} {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)}
    (D : Nat) (a : CallArgs) (e : MachineData)
    (x : Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV),
    BootOK a → ElOK a → SliceOk a.work a.wlen →
    e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    x.ids = ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size) →
    x.wi = ConLecheX86.Prove.F9.FrPreLCellsM.wiOf (mapOf a).toLMap (Wof a)
      (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a)) →
    x.o = ConLecheX86.F2.Compose.Bridge.FrPreJ.orderGhostJ (mapOf a) (Wof a) →
    x.hi = ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hiOf a →
    x.i0 = 0#64 → x.pa = 0#64 → x.pl = 0#64 →
    x.c0 = 0#64 → x.d0 = 0#64 →
    x.bi.img = ConLecheX86.F2.Prove.F0.LayoutM.img0M (mapOf a) (Wof a) a.b.size →
    x.bi.hs = List.replicate C_BIH (0 : BitVec 32) →
    x.bi.bt = 0#64 → x.bi.bf = 0#64 →
    x.bi.vi = viOfLM (mapOf a) (Wof a) a.b.size →
    x.tb = at' (Wof a) (mapOf a).tail → x.pb = (mapOf a).cPbuf →
    x.inA = a.inp → x.inB = bytesOf a.b →
    x.sm = ConLecheX86.Compose.OuterCap.smallBit (ConLecheX86.Prove.F9.ClCheck.Lof a) →
    (textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1) →
    (RO3 code ro k0 k1 a ⊢ RoCells x.bi.ws x.bi.bs ∗ RO3 code ro k0 k1 a) →
    (RO3 code ro k0 k1 a ⊢ (depsA ↦ᵣ depsBytes) ∗ RO3 code ro k0 k1 a) →
    (RO3 code ro k0 k1 a ⊢ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap) →
    ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗ zbytes (Wof a + 4096#64) 2093032 ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a ∗ RO3 code ro k0 k1 a ⊢
      (withArea (frMainC (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
          hoistV preB) D).pre (x, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e ∗ FrFJ5 a

/-! ## The block -/

end ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M

/-! ## The axioms of what this file adds -/
