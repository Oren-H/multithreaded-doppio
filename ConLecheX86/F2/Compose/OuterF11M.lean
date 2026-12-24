import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.OuterF11

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc)
open ConLecheX86.Compose.OuterF11 (IbG IbMem)
namespace ConLecheX86.F2.Compose.OuterF11M
open_if_ns ConLecheX86.Compose.OuterF11M
open_if_ns ConLecheX86.Compose

/-- The pure facts of the part over the map: what `ArmBridge.split` asks of the room, with the room's size
taken from the map (`M.cIb`) instead of the full map's literal `2 ^ 30`. -/
def IbPure (M : LMap) (o : IbG) : Prop :=
  IbRoomOK o.rb o.rt o.rl ∧ 0 < o.rb.toNat ∧ IbRoomOK o.rb o.rb o.rl ∧
    o.rl.toNat - o.rb.toNat = M.cIb

/-- The room's place over the map: `entry_layout`'s `S_IB_BASE := W' + M.ib`. -/
def IbAt (M : LMap) (S : BitVec 64) (o : IbG) : Prop :=
  o.rb = S + BitVec.ofNat 64 M.ib

/-- The room's area is one of the map's regions, so `LMap.OK` bounds it by `M.endB`. -/
theorem ib_mem_areas (M : LMap) : (M.ib, M.cIb) ∈ ConLecheX86.F2.Prove.F0.LayoutMap.areas M := by
  simp [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas]

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

/-- The cells of the part over the map; the memory part (`IbMem`) reads no offset and is the old one. -/
def cells (M : LMap) (S _B : BitVec 64) (_σ : St L2) (o : IbG) : SepProp :=
  ⌜IbPure M o ∧ IbAt M S o⌝ ∗ IbMem S o

omit [XHost] in
theorem cells_eq (M : LMap) (S B : BitVec 64) (σ : St L2) (o : IbG) :
    cells M S B σ o =
      (⌜IbPure M o ∧ IbAt M S o⌝ ∗ (IbRoom S o.rb o.rt o.rl ∗ memRegion o.rb (o.rt.toNat - o.rb.toNat))) :=
  rfl

def outer (M : LMap) : F2.Prove.F9.IfaceWhole.Outer L2 where
  O := IbG
  cells := cells M
  grows := ConLecheX86.F2.Compose.OuterF11.grows
  grows_refl := ConLecheX86.F2.Compose.OuterF11.grows_refl
  grows_trans h1 h2 := ConLecheX86.F2.Compose.OuterF11.grows_trans h1 h2

theorem ibRoomAcc_of_wr {M : LMap} {S : BitVec 64} {o : IbG}
    (h : WrOK S 4096) (hR : WrOK (S + BitVec.ofNat 64 M.ib) M.cIb) (ha : IbAt M S o) (hp : IbPure M o) : IbRoomAcc S o.rb o.rl := by
  refine ⟨RdOK.of_wr (h.sub 936 8 (by omega)), h.sub 944 8 (by omega),
    RdOK.of_wr (h.sub 952 8 (by omega)), ?_⟩
  rw [hp.2.2.2, ha]
  exact hR

end ConLecheX86.F2.Compose.OuterF11M
