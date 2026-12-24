import ConLecheX86.M3k.Model
import ConLecheX86.Prove.Kept.XView
import ConLecheX86.Prove.Kept.PairView
import ConLecheX86.Prove.Kept.T12View
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.ModelRel

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept

/-! ## T1 / T2 -/

/-- A variable's node. -/
def isFv (st : Store) (h : Handle) : Bool := match st.node? h with | some (.e (.fvar _ _)) => true | _ => false

/-- **The kept head form's unit**: unit `h + 5`, but for a variable, whose unit is its place in the open context: no head form is kept at a variable (`0`). -/
def w2hi (st : Store) (us : List (BitVec 32)) (h : Handle) : BitVec 32 := if isFv st h then 0#32 else us.getD (h + 5) 0#32

theorem isFv_congr {st st' : Store} {h : Handle} (hn : st'.node? h = st.node? h) : isFv st' h = isFv st h := by unfold isFv; rw [hn]

theorem w2hi_of {st : Store} {us : List (BitVec 32)} {h : Handle} (hv : isFv st h = false) : w2hi st us h = us.getD (h + 5) 0#32 := by
  unfold w2hi; rw [hv]; rfl

theorem w2hi_fv {st : Store} {us : List (BitVec 32)} {h : Handle} (hv : isFv st h = true) : w2hi st us h = 0#32 := by
  unfold w2hi; rw [hv]; rfl

/-- The same node, and the same unit unless it is a variable. -/
theorem w2hi_congr {st st' : Store} {us us' : List (BitVec 32)} {h : Handle} (hn : st'.node? h = st.node? h)
    (hu : isFv st h = false → us'.getD (h + 5) 0#32 = us.getD (h + 5) 0#32) : w2hi st' us' h = w2hi st us h := by
  unfold w2hi
  rw [isFv_congr hn]
  cases hv : isFv st h with
  | true => rfl
  | false => exact hu hv

theorem w2hi_zero {st : Store} {us : List (BitVec 32)} {h : Handle} (hu : us.getD (h + 5) 0#32 = 0#32) : w2hi st us h = 0#32 := by
  unfold w2hi; split
  · rfl
  · exact hu

/-- A variable's node is an expression node and is not 12 bytes. -/
theorem isE_of_isFv {st : Store} {h : Handle} (hv : isFv st h = true) : ConLecheX86.Prove.Kept.IsE st h ∧ st.smallAt h = false := by
  unfold isFv at hv
  split at hv
  · rename_i i t hn
    exact ⟨⟨_, hn⟩, by unfold Store.smallAt; rw [hn]; rfl⟩
  · cases hv

/-- The places of the named variables, where the variables' nodes and their units `h + 5` are kept. -/
theorem pl_congr {st st' : Store} {l l' : List Handle} {us us' : List (BitVec 32)}
    (h : ∀ p v, l[p]? = some v → v ≠ 0 → isFv st v = true ∧ (us.getD (v + 5) 0#32).toNat = p) (hl : l' = l)
    (hk : ∀ v, isFv st v = true → isFv st' v = true ∧ us'.getD (v + 5) 0#32 = us.getD (v + 5) 0#32) :
    ∀ p v, l'[p]? = some v → v ≠ 0 → isFv st' v = true ∧ (us'.getD (v + 5) 0#32).toNat = p := by
  intro p v hp h0
  rw [hl] at hp
  obtain ⟨h1, h2⟩ := h p v hp h0
  obtain ⟨h3, h4⟩ := hk v h1
  exact ⟨h3, by rw [h4]; exact h2⟩

structure T12Rel (L2 : Lim2) (s : RState) (us : List (BitVec 32)) (t1m t2m : SideImg) : Prop where
  t1 : ∀ h, ConLecheX86.Prove.Kept.IsE s.store h → s.store.smallAt h = false → s.t1.get? h = dec32 (us.getD (h + 4) 0#32).toNat
  t2 : ∀ h, ConLecheX86.Prove.Kept.IsE s.store h → s.store.smallAt h = false → s.t2.get? h = dec32 (w2hi s.store us h).toNat
  /-- a named variable that is in the list of the names given is a variable's node, and its unit `h + 5` is its place there -/
  pl : ∀ p v, s.opened[p]? = some v → v ≠ 0 → isFv s.store v = true ∧ (us.getD (v + 5) 0#32).toNat = p
  side1 : SideView s.store (fun h => s.t1.get? h) t1m
  side2 : SideView s.store (fun h => s.t2.get? h) t2m
  cnt1 : t1m.count = s.cnt1
  cnt2 : t2m.count = s.cnt2
  lim1 : t1m.limit = L2.t1
  lim2 : t2m.limit = L2.t2
  t1dom : ∀ h, (s.t1.get? h).isSome → ConLecheX86.Prove.Kept.IsE s.store h
  t2dom : ∀ h, (s.t2.get? h).isSome → ConLecheX86.Prove.Kept.IsE s.store h
  /-- T1M's places are the short hash's and its bits stand; T2M's places are the long product's top bits -/
  t1ok : T1OK t1m
  sh2 : t2m.ord = some ConLecheX86.Prove.Kept.Path.turn2

/-! ## T3-T5: the X-map and its records -/

namespace XImg

open_if_ns ConLecheX86.Prove.Kept.XImg
end XImg

/-! ## T7: the PAIR -/

namespace PairImg

open_if_ns ConLecheX86.Prove.Kept.PairImg
end PairImg

/-! ## All of them -/

structure KRel (L2 : Lim2) (s : RState) (us : List (BitVec 32)) (t1m t2m : SideImg) (t : XImg)
    (p : PairImg) (h : PairHome.HImg) : Prop where
  t12 : T12Rel L2 s us t1m t2m
  x : ConLecheX86.Prove.Kept.XRel s t
  pair : ConLecheX86.Prove.Kept.PairRel s p h

/-! ### The model's tables, by `rfl` -/

theorem M.putURaw_ff_whnfCore (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L false .whnfCore k v = { s with t2 := s.t2.put2 s.store L.t2 k v } := rfl
theorem M.putURaw_ff_infer (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L false .infer k v = { s with t1 := s.t1.put2 s.store L.t1 k v } := rfl

theorem M.putU_def (L : Lim2) (s : RState) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    s.putUF2 L fe e sl k v = if s.store.resBit k then s.putURaw2 L e sl k v
      else if !fe.ovl.isEmpty && sl.kept e then s.putLRaw (sl.sid e) k v else s := rfl
end ConLecheX86.F2.Prove.Kept
