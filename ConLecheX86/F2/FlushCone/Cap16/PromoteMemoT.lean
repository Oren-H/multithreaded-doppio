import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.FlushCone.Cap16.PromoteRename
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (kILP WalkCells)

namespace ConLecheX86.F2.Prove.Cap16

/-- **A right entry**: the result `r` is below the top of `st`, and there denotes what the key `k` denotes in `src`. -/
def PromoEnt (src st : Store) (k : BitVec 64) (r : BitVec 32) : Prop :=
  r.toNat < st.top ∧ ConLecheX86.Cap16.denoteAgree src st k.toNat r.toNat

/-- One `internC2` changes no node below the top, and the top does not fall. -/
theorem nodesAgree_internC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    ConLecheX86.Model.Cap16.NodesAgree st st' st.top ∧ st.top ≤ st'.top := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨⟨fun _ _ => rfl, rfl⟩, Nat.le_refl _⟩
  · exact ⟨⟨fun _ _ => rfl, rfl⟩, (ConLecheX86.Model.Store.hitSt_ext st v).top⟩
  · have hp := ConLecheX86.Model.top_le_place st.top v
    refine ⟨⟨fun k hk => ?_, rfl⟩, ?_⟩
    · rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right]
      intro he
      rw [he] at hp
      exact absurd hk (Nat.not_lt.mpr hp)
    · show st.top ≤ ConLecheX86.Model.placeU st.top v + v.units
      omega

/-- **An entry is a promotion that changes nothing**: what `cap_promote_go` owes for the key, at the same store. -/
theorem PromoEnt.promoted {src st : Store} {sb : Handle} {k : BitVec 64} {r : BitVec 32} (hwf : st.WF2)
    (he : PromoEnt src st k r) : Promoted src st st sb k.toNat r.toNat :=
  { wf := hwf, ext := ConLecheX86.Model.Store.Ext.refl _, keeps := fun _ _ _ => rfl, packed := PackedKeep.refl _,
    grows := ConLecheX86.Link.Kept.Grows.refl _, live := he.1, agree := he.2 }

/-- **A promotion's answer is a right entry** at the store it leaves. -/
theorem Promoted.ent {src st st' : Store} {sb : Handle} {k : BitVec 64} {r : BitVec 32}
    (hp : Promoted src st st' sb k.toNat r.toNat) : PromoEnt src st' k r := ⟨hp.live, hp.agree⟩

/-- **An entry stays right in a store that keeps the nodes below the top.** -/
theorem PromoEnt.ext_low {src st st' : Store} (hwf : st.WF) (hn : ConLecheX86.Model.Cap16.NodesAgree st st' st.top)
    (ht : st.top ≤ st'.top) {k : BitVec 64} {r : BitVec 32} (he : PromoEnt src st k r) : PromoEnt src st' k r := by
  obtain ⟨e2, l2, ls2, n2, s2, b2⟩ := ConLecheX86.Model.Cap16.denoteAgree_low hwf hn he.1
  obtain ⟨e1, l1, ls1, n1, s1, b1⟩ := he.2
  exact ⟨Nat.lt_of_lt_of_le he.1 ht,
    ⟨by rw [e2, e1], by rw [l2, l1], by rw [ls2, ls1], by rw [n2, n1], by rw [s2, s1], by rw [b2, b1]⟩⟩

/-- **An entry stays right when a node is added.** -/
theorem PromoEnt.internC2 {src st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.internC2 v = some (h, st')) {k : BitVec 64} {r : BitVec 32} (he : PromoEnt src st k r) :
    PromoEnt src st' k r :=
  he.ext_low hwf (nodesAgree_internC2 hi).1 (nodesAgree_internC2 hi).2

variable [XHost]

/-- **The table family of `cap_promote_go`**: `V` and the walk area, whose live slots of kind 14 are right entries. -/
def memT (V : Tables2) (src : Store) (gen : BitVec 32) (wb : BitVec 64) : Tables2 where
  Img := V.Img × List (BitVec 64)
  cells S vi := V.cells S vi.1 ∗ WalkCells S gen wb vi.2
  ok st img vi := V.ok st img vi.1 ∧ vi.2.length = aWords ∧ StampsLe gen vi.2 ∧
    MemoOK (PromoEnt src st) kILP gen vi.2
  acc S vi := V.acc S vi.1 ∧ WrOK wb (8 * aWords)
  noro S vi := (V.noro S vi.1).sepConj
    ((SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsToWords64 _ _)))

theorem memT_cells (V : Tables2) (src : Store) (gen : BitVec 32) (wb S : BitVec 64) (vi : V.Img)
    (ws : List (BitVec 64)) : (memT V src gen wb).cells S (vi, ws) = (V.cells S vi ∗ WalkCells S gen wb ws) := rfl

/-- **The family `V` keeps the memo of the promotion that reads `src`.** -/
def SrcIs (V : Tables2) (src : Store) : Prop :=
  ∃ (W : Tables2) (s : Store) (gen : BitVec 32) (wb : BitVec 64), V = memT W s gen wb ∧ src = s

theorem SrcIs.memT (W : Tables2) (src : Store) (gen : BitVec 32) (wb : BitVec 64) :
    SrcIs (ConLecheX86.F2.Prove.Cap16.memT W src gen wb) src := ⟨W, src, gen, wb, rfl, rfl⟩

/-! ## The moves of the memo -/

/-- **A new generation**: with no live slot the family's predicate is `V`'s. -/
theorem memT_ok_dead {V : Tables2} {src : Store} {gen : BitVec 32} {wb : BitVec 64} {st : Store} {img : StoreImg2}
    {vi : V.Img} {ws : List (BitVec 64)} (hv : V.ok st img vi) (hlen : ws.length = aWords) (hs : StampsLe gen ws)
    (hd : MemoOK (fun _ _ => False) kILP gen ws) : (memT V src gen wb).ok st img (vi, ws) :=
  ⟨hv, hlen, hs, hd.mono fun _ _ h => h.elim⟩

/-- **A hit**: slot `i` of kind 14 holds the key and the generation, so its result is a right entry's. -/
theorem memT_ok_hit {V : Tables2} {src : Store} {gen : BitVec 32} {wb : BitVec 64} {st : Store} {img : StoreImg2}
    {vi : V.Img} {ws : List (BitVec 64)} (hv : (memT V src gen wb).ok st img (vi, ws)) {i : Nat} (hi : i < kSlots)
    {key : BitVec 64} (hk : wKey ws (kslot kILP i) = key) (hg : wGen ws (kslot kILP i) = gen) :
    PromoEnt src st key (wRes ws (kslot kILP i)) :=
  memo_hit hv.2.2.2 hi hk hg

/-- **A put**: a right entry written at slot `i` of kind 14 keeps the family's predicate. -/
theorem memT_ok_put {V : Tables2} {src : Store} {gen : BitVec 32} {wb : BitVec 64} {st : Store} {img : StoreImg2}
    {vi : V.Img} {ws : List (BitVec 64)} (hv : (memT V src gen wb).ok st img (vi, ws)) {i : Nat} (hi : i < kSlots)
    {key : BitVec 64} {res : BitVec 32} (he : PromoEnt src st key res) :
    (memT V src gen wb).ok st img (vi, wPut ws (kslot kILP i) key gen res) := by
  obtain ⟨h1, hlen, hs, hm⟩ := hv
  have hj : 2 * kslot kILP i + 1 < ws.length := by
    rw [hlen]
    show 2 * (14 * kSlots + i) + 1 < 16 * kWords
    simp only [kSlots, kWords] at *
    omega
  exact ⟨h1, (length_wPut ..).trans hlen, stamps_put hs _ hj _ _, memo_put hm hlen (by decide) hi he⟩

end ConLecheX86.F2.Prove.Cap16
