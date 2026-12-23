import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.FrMainCapJ5

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)

namespace ConLecheX86.F2.Compose.FrPost.HalfB

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

theorem capTie_capGJ (M : LMap) (W : BitVec 64) (inl L : Nat) :
    ConLecheX86.F2.Compose.OuterCap.CapTie M L (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ M W inl L) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- **The cap ghost's pure half at the entry's ghost**, from the store's cap alone: the ghost's arena end is the
map's arena words (`capTie_capGJ`, then `CapTie.arenaEnd_toNat`), the store's cap is the map's arena limit by
`hc`, and the map's own two bounds order the three (`LMap.OK.limit_le`, `LMap.OK.words_le`). -/
theorem capPure_capGJ {M : LMap} {L0 : Nat} (hM : M.Is L0) (σ : St L2) (W : BitVec 64) (inl L : Nat)
    (hc : σ.rs.store.cap = M.arenaLimit) :
    ConLecheX86.F2.Compose.OuterCap.CapPure σ (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ M W inl L) := by
  have hw := hM.ok.words_le
  have he : (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ M W inl L).arenaEnd.toNat = M.arenaWords :=
    (capTie_capGJ M W inl L).arenaEnd_toNat hw
  refine ⟨?_, ?_⟩
  · rw [hc, he]
    exact hM.ok.limit_le
  · rw [he]
    exact hw

/-- **`capOuterM`'s whole pure part at the entry's cap ghost**: the state half above and the tie. -/
theorem capPureM_capGJ {M : LMap} {L0 : Nat} (hM : M.Is L0) (σ : St L2) (W : BitVec 64) (inl L : Nat)
    (hc : σ.rs.store.cap = M.arenaLimit) :
    ConLecheX86.F2.Compose.OuterCap.CapPureM M L σ (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ M W inl L) :=
  ⟨capPure_capGJ hM σ W inl L hc, capTie_capGJ M W inl L⟩

/-- **The same, read off the capped post's own pure block**: `cap_of_postJ5` gives the return store's cap at the
block's ghost, so a state whose store IS that one carries `CapPureM`. -/
theorem capPureM_of_postJ5 {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} (a : CallArgs)
    (hok : ElOK a)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (S B : BitVec 64)
    (h : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g S B)
    (σ : St L2) (hσ : σ.rs.store = g.p3.st) (W : BitVec 64) (inl L : Nat) :
    ConLecheX86.F2.Compose.OuterCap.CapPureM (mapOf a) L σ
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapOf a) W inl L) :=
  capPureM_capGJ (mapOf_is hok) σ W inl L
    (by rw [hσ]; exact ConLecheX86.F2.Compose.FrPost.FrMainCapJ5.cap_of_postJ5 a hok g S B h)

end ConLecheX86.F2.Compose.FrPost.HalfB
