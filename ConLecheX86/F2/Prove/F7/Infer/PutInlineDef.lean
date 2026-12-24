import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.SidePut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- The cells the inline put reads and writes: the arena units, the tower flag at the plain tower, T1M's cells. -/
def PutCells (S B : BitVec 64) (us : List (BitVec 32)) (m : SideImg) : SepProp :=
  X86WP.Heap.pointsToWords32 B us ∗ ConLecheX86.Prove.F7.TowerCell S false ∗ T1MCells S m

/-- The units after the plain write: a 12-byte node keeps its units, any other node gets unit `h + 4` := `v`. -/
def putUs (us : List (BitVec 32)) (h v : Nat) : List (BitVec 32) :=
  if ConLecheX86.F2.Prove.Kept.smallU us h then us else ConLecheX86.F2.Prove.Kept.putT1 us h v

/-- T1M after the plain write: the put `sidePut` for a 12-byte node, unchanged for any other. -/
def putM (us : List (BitVec 32)) (m : SideImg) (h v : Nat) : SideImg :=
  if ConLecheX86.F2.Prove.Kept.smallU us h then ConLecheX86.F2.Prove.Kept.sidePut m h v else m

/-- The node-word arm: a node that is not 12 bytes gets unit `h + 4` and keeps T1M. -/
theorem putUs_word {us : List (BitVec 32)} {h : Nat} (v : Nat) (hs : ConLecheX86.F2.Prove.Kept.smallU us h = false) :
    putUs us h v = ConLecheX86.F2.Prove.Kept.putT1 us h v := by
  unfold putUs; rw [hs]; rfl

theorem putM_word {us : List (BitVec 32)} (m : SideImg) {h : Nat} (v : Nat)
    (hs : ConLecheX86.F2.Prove.Kept.smallU us h = false) : putM us m h v = m := by
  unfold putM; rw [hs]; rfl

/-- The T1M arm: a 12-byte node keeps its units and T1M gets `sidePut`. -/
theorem putUs_small {us : List (BitVec 32)} {h : Nat} (v : Nat) (hs : ConLecheX86.F2.Prove.Kept.smallU us h = true) :
    putUs us h v = us := by
  unfold putUs; rw [hs]; rfl

theorem putM_small {us : List (BitVec 32)} (m : SideImg) {h : Nat} (v : Nat)
    (hs : ConLecheX86.F2.Prove.Kept.smallU us h = true) :
    putM us m h v = ConLecheX86.F2.Prove.Kept.sidePut m h v := by
  unfold putM; rw [hs]; rfl

variable [XHost] (V : KView)

/-- **The knot view's plain put of T1 at tower `false`**, what `infer`'s inline copy of `kr_type_put`'s plain arm
stands on: at every image `x` that stands for `σ`, every live key `h` and live value `v`, the knot's cells and words
(any rest `M`) are `PutCells` of units `us` and T1M's image `m` beside a frame `Fr`, with the facts the arm reads;
and if the key's F_NRES bit is clear in `us`, `putT`'s put of `v` at `h` is defined, and the cells after the write
beside the same frame are the knot's cells and words of an image that stands for the state after it. -/
def T1PutInline (putT : EnvV → Bool → Handle → Handle → RM Unit) : Prop :=
  ∀ (S B lim : BitVec 64) (φ : Nat) (fe : EnvV) (x : KImg V) (σ : RState) (h v : Nat) (M : SepProp),
    KRep V fe x σ → LiveE σ.store h → LiveE σ.store v → KAcc V S B x →
    ∃ (us : List (BitVec 32)) (m : SideImg) (Fr : SepProp),
      (KCells V S B x ∗ KnotWords S lim φ false ∗ M) = (PutCells S B us m ∗ Fr) ∧
      h + 2 < us.length ∧ (ConLecheX86.F2.Prove.Kept.smallU us h = false → h + 5 < us.length) ∧
      us.length ≤ 2 ^ 32 ∧ T1OK m ∧ RdOK B (4 * us.length) ∧
      (ConLecheX86.F2.Prove.Kept.smallU us h = false → ∀ i : BitVec 64, i.toNat = h → WrOK (B + i * 4#64 + 16#64) 4) ∧ T1Wr B m ∧
      (ConLecheX86.F2.Prove.Kept.nres us h = false →
        ∃ (σ' : RState) (x' : KImg V),
          putT fe false h v σ = .ok ((), σ') ∧ KRep V fe x' σ' ∧ KGeom V x x' ∧ σ.store.Ext σ'.store ∧
          ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img ∧
          (PutCells S B (putUs us h v) (putM us m h v) ∗ Fr) = (KCells V S B x' ∗ KnotWords S lim φ false ∗ M))

end ConLecheX86.F2.Prove.F7.Infer.Entry
