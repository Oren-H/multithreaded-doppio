import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.FlushInstW
import ConLecheX86.Hand.F2.Prove.F9.DeclStepInlR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.FlushInst

structure DeclFacts2 (L2 : Lim2) : Prop where
  /-- from a store with `StOK`, an accepting step gives `StOK` again, keeps every node below the old top, and does not
  lower the top -/
  below_stOK : ∀ {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).Rec} {s s' : St L2},
    ConLecheX86.Prove.F11.BelowKeep.StOK s.rs.store →
    ConLecheX86.Model.declStep (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB) r s = .ok ((), s') →
    ConLecheX86.Prove.F11.BelowKeep.StOK s'.rs.store ∧
      (∀ g : Handle, g < s.rs.store.top → s'.rs.store.nodes[g]? = s.rs.store.nodes[g]?) ∧
      s.rs.store.top ≤ s'.rs.store.top
  names : ∀ {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).Rec} {s s' : St L2},
    s.rs.store.WF2 →
    ConLecheX86.Model.declStep (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB) r s = .ok ((), s') →
    ∀ (k : Nat) (c : CInfoH), s'.env.consts[k]? = some c → s.env.consts[k]? = some c ∨ c.cv.name ∈ r.names

section
variable [X86WP.XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

def flushW (DF : DeclFacts2 L2) (C : CapView O)
    (V : ConLecheX86.Prove.F9.FlushInst.BndSplit (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L))
    (Fl : St L2 → DG O → St L2 → DG O → Prop) (hFl : ∀ σ g σ' g', Fl σ g σ' g' → FlMoveW C σ g σ' g') :
    ConLecheX86.Prove.F9.Flush.FlushI (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L) where
  Fl := Fl
  LiveF := LiveFW C
  liveF_live _ _ _ h := h.1
  liveF_step _ _ _ _ _ _ hl hs hg := liveFW_step M O L C hl hs hg
  liveF_flush _ _ _ _ _ hl hF := liveFW_move C hl (hFl _ _ _ _ hF)
  own_flush _ _ _ _ _ hl ho hF := ownRec_move C hl ho (hFl _ _ _ _ hF)
  bnd := V.bnd
  VB := V.VB
  v_bnd := V.v_bnd
  small_step S B s g s' g' _ _ hg := V.small_grows S B s g s' g' hg
  Tiled := TiledW C
  TiledB := TiledB C
  tiled_step _ _ _ _ _ hT hI hL hs hg := tiledW_step C hT hg
    (F2.Prove.Cap16.Inl.declStep_inlR (rd := rd) (room := room) (cap := cap) (preB := preB) hs)
    (fun hok => DF.below_stOK hok hs)
    hL.2 (DF.names hI.1.1.wf2 hs) hI.1.1.wf2
  tiled_flush _ _ _ _ hT hF := tiledW_move C hT (hFl _ _ _ _ hF)

end

end ConLecheX86.F2.Prove.F9.FlushInst

namespace ConLecheX86.F2.Prove.F9.ClCheckCap

section
variable [X86WP.XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

end

end ConLecheX86.F2.Prove.F9.ClCheckCap

namespace ConLecheX86.F2.Prove.F9.FlushInst

section
variable [X86WP.XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

end

end ConLecheX86.F2.Prove.F9.FlushInst
