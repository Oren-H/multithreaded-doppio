import X86WP.Mech.Conseq
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.M3a.InstRevLink
import ConLecheX86.M3a.RedLink
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F5.InstListPolicy
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.M3a.IotaRecLink
import X86WP.Heap.Extra
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.RangeKnotW

/-! ## Model lemmas -/

/-- The arguments of a range of cells decode: an `ArgsDec` list for them (`E` fills the places that cannot
occur). -/
theorem argsDecW {st : Store} (cs : List (BitVec 32)) (E : Expr)
    (hda : ∀ v ∈ cs, (st.decodeE v.toNat).isSome) :
    ArgsDec st (cs.map BitVec.toNat).toArray
      ((cs.map BitVec.toNat).toArray.map fun h => (st.decodeE h).getD E) := by
  refine ⟨(Array.size_map ..).symm, fun i hi hi' => ?_⟩
  rw [Array.getElem_map]
  have hm : (cs.map BitVec.toNat).toArray[i] ∈ cs.map BitVec.toNat := by
    have := Array.getElem_mem hi
    simpa using this
  obtain ⟨v, hv, hvi⟩ := List.mem_map.mp hm
  obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.mp (hda v hv)
  rw [← hvi, hE']
  rfl

theorem instListH_runW {σ : RState} {e : Handle} {vs : List (BitVec 32)} {d : Nat} {r : Handle} {st' : Store}
    {As : Array Expr} (hwf : σ.store.WF) (ha : ArgsDec σ.store (vs.map BitVec.toNat).toArray As)
    (hrun : instRevRangeWF2 memoNever σ.store e (vs.map BitVec.toNat).toArray 0 vs.length d = some (r, st')) :
    instListHF2 e (ConLecheX86.Prove.F7.IotaB.hs vs).reverse d σ = .ok (r, { σ with store := st' }) := by
  unfold instListHF2
  by_cases hc : lbrCut σ.store e d = true
  · rw [ConLecheX86.F2.Prove.Walk.Range.range_cut hc] at hrun
    cases hrun
    simp [hc, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
      Except.pure, Except.bind]
  · have hc' : lbrCut σ.store e d = false := by simpa using hc
    have hsz : (vs.map BitVec.toNat).toArray.size = vs.length := by simp
    have h2 := ConLecheX86.F2.Prove.F5.InstList.rangeC_post_instListW_always (e := e) d hwf ha
    rw [hsz, hrun] at h2
    have h3 : instListWF2 memoAlways σ.store e (ConLecheX86.Prove.F7.IotaB.hs vs).reverse.toArray d =
        some (r, st') := by
      rw [h2]; simp [ConLecheX86.Prove.F7.IotaB.hs]
    have hr : Red.runW (instListWF2 memoAlways · e (ConLecheX86.Prove.F7.IotaB.hs vs).reverse.toArray d) σ =
        .ok (r, { σ with store := st' }) := ConLecheX86.Link.Red.runW_ok.mpr ⟨st', h3, rfl⟩
    simpa [hc', bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
      Except.pure, Except.bind] using hr

/-! ## The kept cells the walk does not touch, and the kept image after the call -/

def keptRange (k : KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) (tp kk c : BitVec 64) : KeptW :=
  { k with gen := gen', walk := ws', irTop := tp, irK := kk, irK48 := c }

theorem sep17_ir (a b c d e f i1 i2 u1 u2 u3 u4 u5 u6 u7 u8 i3 : SepProp) :
    (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ i1 ∗ i2 ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ u8 ∗ i3) =
      ((i1 ∗ i2 ∗ i3) ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ u8)) := by
  ac_rfl

theorem sep18_ir (a b c d e f i1 i2 u1 u2 u3 u4 u5 u6 u7 u8 i3 m : SepProp) :
    (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ i1 ∗ i2 ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ u8 ∗ i3 ∗ m) =
      ((i1 ∗ i2 ∗ i3) ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ u6 ∗ u7 ∗ u8 ∗ m)) := by
  ac_rfl

variable [XHost]

/-! ## KWalk's form -/

/-! ## IotaB's forms -/

/-- A model of `inst_rev_range_m`'s answer on IotaB's arguments: it answers what `instRevRangeWF2` answers on the
cells, and keeps the rest of the model state. -/
def RangeModel (m : ConLecheX86.Prove.F7.IotaB.RangeA → EnvV → Bool → RM Handle) : Prop :=
  ∀ (x : ConLecheX86.Prove.F7.IotaB.RangeA) (fe : EnvV) (e : Bool) (σ : RState) (r : Handle) (st' : Store)
    (As : Array Expr),
    σ.store.WF → ArgsDec σ.store (x.vs.map BitVec.toNat).toArray As →
    instRevRangeWF2 memoNever σ.store x.e (x.vs.map BitVec.toNat).toArray 0 x.vs.length x.d = some (r, st') →
    m x fe e σ = .ok (r, { σ with store := st' })

omit [XHost] in
/-- IotaB's model of `inst_rev_range_m` is a range model. -/
theorem rangeModel_instRevRange :
    RangeModel (fun x _ _ => Red.instRevRangeF2 x.e (ConLecheX86.Prove.F7.IotaB.hs x.vs).toArray 0 x.vs.length x.d) := by
  intro x _ _ σ r st' _ _ _ hrun
  exact ConLecheX86.Link.Red.runW_ok.mpr ⟨st', hrun, rfl⟩

omit [XHost] in
/-- IotaB's model of `inst_list` is a range model (`instListH_runW`). -/
theorem rangeModel_instList :
    RangeModel (fun x _ _ => instListHF2 x.e (ConLecheX86.Prove.F7.IotaB.hs x.vs).reverse x.d) := by
  intro x _ _ σ r st' _ hwf ha hrun
  exact instListH_runW hwf ha hrun

end ConLecheX86.F2.Compose.Bridge.RangeKnotW

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
