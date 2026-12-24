import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.FlushInstWF
import ConLecheX86.F2.Prove.F9.IfaceWholeAt
import ConLecheX86.F2.Prove.F9.FlushInstBnd
import ConLecheX86.Hand.F2.Prove.F9.DeclStepInlR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR GrowsW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.FlushInst

structure DeclFacts2At (M : LMap) (L2 : Lim2) : Prop where
  /-- the twin's step keeps `StOK`, every node below the old top, and does not lower the top -/
  below_stOK : ∀ {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : DeclH} {σ σ' : St L2},
    ConLecheX86.Prove.F11.BelowKeep.StOK σ.rs.store →
    ConLecheX86.Model.declStep (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M)) r σ = .ok ((), σ') →
    ConLecheX86.Prove.F11.BelowKeep.StOK σ'.rs.store ∧
      (∀ g : Handle, g < σ.rs.store.top → σ'.rs.store.nodes[g]? = σ.rs.store.nodes[g]?) ∧
      σ.rs.store.top ≤ σ'.rs.store.top
  names : ∀ {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : DeclH} {σ σ' : St L2},
    σ.rs.store.WF2 →
    ConLecheX86.Model.declStep (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M)) r σ = .ok ((), σ') →
    ∀ (k : Nat) (c : CInfoH), σ'.env.consts[k]? = some c → σ.env.consts[k]? = some c ∨ c.cv.name ∈ r.names

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

theorem declStep_twin_inl {r : DeclH} {σ σ' : St L2}
    (hs : ConLecheX86.Model.declStep (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L).P r σ =
      .ok ((), σ')) :
    σ'.inl = σ.inl := by
  have hs1 : ConLecheX86.Model.declStep (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M)) r σ = .ok ((), σ') := hs
  exact ConLecheX86.F2.Prove.Cap16.Inl.declStep_theParts_inlR hs1

theorem liveFW_stepAt (C : CapView O) {σ σ' : St L2} {g g' : DG O} {r r0 : DeclH} (hl : LiveFW C σ g r)
    (hs : ConLecheX86.Model.declStep (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L).P r0 σ =
      .ok ((), σ'))
    (hg : GrowsW O σ g σ' g') : LiveFW C σ' g' r := by
  refine ⟨(ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L).live_kind σ g σ' g' r hl.1 hg, ?_⟩
  rw [ConLecheX86.Prove.F9.FlushInst.RecBelow, C.pt_grows _ _ _ _ (growsW_o hg)]
  exact hl.2

def bndSplitWAt (K : CapCells O) :
    ConLecheX86.Prove.F9.FlushInst.BndSplit (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L) where
  bnd := bndW K
  VB := VBW K M
  v_bnd S B σ g := v_bndW K M S B σ g
  small_grows _ _ _ _ _ _ hg := K.small_grows _ _ _ _ (growsW_o hg)

/-- **`flushW` at the twin**: the flush interface built field by field at the twin
interface, with the twin's two declaration-step facts `DFA`. -/
def flushWAt (DFA : DeclFacts2At M L2) (C : CapView O)
    (V : ConLecheX86.Prove.F9.FlushInst.BndSplit (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L))
    (Fl : St L2 → DG O → St L2 → DG O → Prop) (hFl : ∀ σ g σ' g', Fl σ g σ' g' → FlMoveW C σ g σ' g') :
    ConLecheX86.Prove.F9.Flush.FlushI (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L) where
  Fl := Fl
  LiveF := LiveFW C
  liveF_live _ _ _ h := h.1
  liveF_step _ _ _ _ _ _ hl hs hg := liveFW_stepAt M O L C hl hs hg
  liveF_flush _ _ _ _ _ hl hF := liveFW_move C hl (hFl _ _ _ _ hF)
  own_flush _ _ _ _ _ hl ho hF := ownRec_move C hl ho (hFl _ _ _ _ hF)
  bnd := V.bnd
  VB := V.VB
  v_bnd := V.v_bnd
  small_step S B s g s' g' _ _ hg := V.small_grows S B s g s' g' hg
  Tiled := TiledW C
  TiledB := TiledB C
  tiled_step _ _ _ _ _ hT hI hL hs hg := tiledW_step C hT hg (declStep_twin_inl M O L hs)
    (fun hok => DFA.below_stOK hok hs)
    hL.2 (DFA.names hI.1.1.wf2 hs) hI.1.1.wf2
  tiled_flush _ _ _ _ hT hF := tiledW_move C hT (hFl _ _ _ _ hF)

end

end ConLecheX86.F2.Prove.F9.FlushInst
