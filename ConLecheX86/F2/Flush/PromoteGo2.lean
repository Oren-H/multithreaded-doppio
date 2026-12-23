import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86.FlushCone.Cap16.PromoteGoCuts
import ConLecheX86.FlushCone.Cap16.PartSrcBelow
import ConLecheX86.FlushCone.Cap16.ScratchCarry
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Model2.RepairResOK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

/-- Two tilings end to end. -/
theorem TilesS2.append {st : Store} {a b c : Nat} (h1 : TilesS2 st a b) (h2 : TilesS2 st b c) :
    TilesS2 st a c := by
  revert h2
  induction h1 with
  | refl => exact id
  | node a b ent he _ ih => intro h2; exact .node a c ent he (ih h2)
  | pad a b hodd hnone _ ih => intro h2; exact .pad a c hodd hnone (ih h2)

/-- **O8's step: one `intern2` keeps the tiling to the top.** Found: the store is the same. Added: the old tiling
carries over (no node is added below the old top), and units `[top, top')` are the new node at `top`, or (a node
that is not 12 bytes at an odd top) the pad `top` and the node at `top + 1`. -/
theorem TiledS2.of_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF2)
    (hi : st.intern2 v = some (h, st')) (hT : st.TiledS2 st.top) : st'.TiledS2 st'.top := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hT
  · have hfree : ∀ g : Handle, st.top ≤ g → st.nodes[g]? = none := by
      intro g hg
      cases he : st.nodes[g]? with
      | none => rfl
      | some ent =>
        have hs := hwf.span g ent he
        have hu := Node.units_pos ent.node
        exact absurd hs.2 (by ((try simp only [Handle] at *); omega))
    have hpl := top_le_place st.top v
    have hold : TilesS2 (ConLecheX86.Link.addNode2 st v) 2 st.top :=
      TilesS2.mono (intern2_sub hwf hi) hT (fun g hg hnone => by
        rw [ConLecheX86.Link.addNode2_nodes, if_neg (by ((try simp only [Handle] at *); omega))]
        exact hnone)
    have hnew : TilesS2 (ConLecheX86.Link.addNode2 st v) st.top (placeU st.top v + v.units) := by
      rcases place_eq_or_pad st.top v with hp | ⟨_, hodd, hp⟩
      · refine .node st.top _ ⟨v, hdrOf st v⟩ ?_ ?_
        · rw [ConLecheX86.Link.addNode2_nodes, if_pos hp]
        · rw [hp]; exact .refl _
      · refine .pad st.top _ hodd ?_ ?_
        · rw [ConLecheX86.Link.addNode2_nodes, if_neg (by rw [hp]; omega)]
          exact hfree st.top (Nat.le_refl _)
        · refine .node (st.top + 1) _ ⟨v, hdrOf st v⟩ ?_ ?_
          · rw [ConLecheX86.Link.addNode2_nodes, if_pos hp]
          · rw [hp]; exact .refl _
    exact TilesS2.append hold hnew

end ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.Cap16

open ConLecheX86.Prove.Cap16 (KeepsBelow)

/-- **The store stays tiled**: if the units `[2, top)` of `st` are its
nodes and pads, so are those of `st'`. -/
def PackedKeep (st st' : Store) : Prop := st.TiledS2 st.top → st'.TiledS2 st'.top

theorem PackedKeep.refl (st : Store) : PackedKeep st st := id

theorem PackedKeep.trans {st st1 st2 : Store} (h1 : PackedKeep st st1) (h2 : PackedKeep st1 st2) :
    PackedKeep st st2 := fun h => h2 (h1 h)

/-- **The intern twin**: an `intern2` keeps the store tiled. -/
theorem PackedKeep.intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF2)
    (hi : st.intern2 v = some (h, st')) : PackedKeep st st' :=
  fun hp => Store.TiledS2.of_intern2 hwf hi hp

structure Promoted (src st st' : Store) (sb : Nat) (h h' : Handle) : Prop where
  wf : st'.WF2
  ext : ConLecheX86.Model.Store.Ext st st'
  keeps : KeepsBelow st st' sb
  packed : PackedKeep st st'
  grows : ConLecheX86.Link.Kept.Grows st st'
  live : h' < st'.top
  agree : ConLecheX86.Cap16.denoteAgree src st' h h'

theorem Promoted.of_low {src st : Store} {sb h : Handle} (hwf : st.WF2) (_hlow : h < sb)
    (hlive : h < st.top) (hag : ConLecheX86.Cap16.denoteAgree src st h h) :
    Promoted src st st sb h h :=
  { wf := hwf, ext := ConLecheX86.Model.Store.Ext.refl _, keeps := fun _ _ _ => rfl,
    packed := PackedKeep.refl _, grows := ConLecheX86.Link.Kept.Grows.refl _, live := hlive, agree := hag }

/-- **What one handle word becomes**. -/
def PromotedW (src st st' : Store) (sb : Nat) (h h' : Handle) : Prop :=
  (h < sb → h' = h ∧ st' = st) ∧ (sb ≤ h → Promoted src st st' sb h h')

theorem PromotedW.packed {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    PackedKeep st st' := by
  by_cases hlt : h < sb
  · rw [(hw.1 hlt).2]; exact PackedKeep.refl _
  · exact (hw.2 (Nat.le_of_not_lt hlt)).packed

theorem PromotedW.grows {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    ConLecheX86.Link.Kept.Grows st st' := by
  by_cases hlt : h < sb
  · rw [(hw.1 hlt).2]; exact ConLecheX86.Link.Kept.Grows.refl _
  · exact (hw.2 (Nat.le_of_not_lt hlt)).grows

theorem PromotedW.of_low {src st : Store} {sb h : Handle} (hlow : h < sb) :
    PromotedW src st st sb h h :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun hge => absurd hlow (Nat.not_lt.mpr hge)⟩

/-- **The read store's nodes are in the same arena unit array**. -/
def ScratchOK (src : Store) (us sus : List (BitVec 32)) : Prop :=
  src.WF2 ∧ ArenaOK2 src (us ++ sus) ∧ PayloadOK2 src (us ++ sus)

/-- **The scratch tier's units may be read**: from `B + 4 * lim` on. -/
def ScratchAcc [XHost] (B : BitVec 64) (lim : Nat) (sus : List (BitVec 32)) : Prop :=
  RdOK (B + BitVec.ofNat 64 (4 * lim)) (4 * sus.length)

inductive PromotedList (sb : Nat) (src : Store) : Store → Store → List Handle → List Handle → Prop
  | nil {st : Store} : PromotedList sb src st st [] []
  | cons {st st1 st2 : Store} {h h' : Handle} {hs hs' : List Handle} :
      PromotedW src st st1 sb h h' → PromotedList sb src st1 st2 hs hs' →
      PromotedList sb src st st2 (h :: hs) (h' :: hs')

theorem PromotedList.length_eq {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : hs.length = hs'.length := by
  induction hl with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem PromotedList.packed {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : PackedKeep st st' := by
  induction hl with
  | nil => exact PackedKeep.refl _
  | cons hw _ ih => exact hw.packed.trans ih

theorem PromotedList.grows {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : ConLecheX86.Link.Kept.Grows st st' := by
  induction hl with
  | nil => exact ConLecheX86.Link.Kept.Grows.refl _
  | cons hw _ ih => exact hw.grows.trans ih

end ConLecheX86.F2.Prove.Cap16

namespace ConLecheX86.F2.Prove.Cap16.LList120

open ConLecheX86.F2.Prove.Cap16

/-- A word's step keeps the store well formed, at `WF2`. -/
theorem PromotedW.wf {src st st' : Store} {sb h h' : Handle} (hwf : st.WF2)
    (hw : PromotedW src st st' sb h h') : st'.WF2 := by
  rcases Nat.lt_or_ge h sb with hl | hg
  · rw [(hw.1 hl).2]; exact hwf
  · exact (hw.2 hg).wf

/-- A run's walk keeps the store well formed, at `WF2`. -/
theorem PromotedList.wf {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : st.WF2 → st'.WF2 := by
  induction hl with
  | nil => exact id
  | cons hw _ ih => exact fun hwf => ih (PromotedW.wf hwf hw)

end ConLecheX86.F2.Prove.Cap16.LList120
