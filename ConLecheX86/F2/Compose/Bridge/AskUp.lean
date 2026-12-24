import ConLecheX86.F2.Compose.Bridge.AskWhole
import ConLecheX86.F2.Compose.Bridge.KeptSeen
import ConLecheX86.F2.Prove.F7.AsksForm
import ConLecheX86.F2.Prove.View.StkWhole

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.AsksForm (cnt krep_cnt kgeom_cnt)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {L2 : ConLecheX86.Model.Lim2}

structure AskUp (hs : W.Stk) (K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K) (A : AskEnv K F) : Prop where
  xi : ∀ x, K.xi (cnt hs x).kept = K.xi x.kept
  pi : ∀ x, K.pi (cnt hs x).kept = K.pi x.kept
  hi : ∀ x, K.hi (cnt hs x).kept = K.hi x.kept
  li : ∀ x, K.li (cnt hs x).kept = K.li x.kept
  t1m : ∀ x, K.t1m (cnt hs x).kept = K.t1m x.kept
  t2m : ∀ x, K.t2m (cnt hs x).kept = K.t2m x.kept
  rest : ∀ S B x, K.rest S B (cnt hs x).kept = (((S + 704#64) ↦₆₄ F.lit x.kept) ∗ (((S + 3768#64) ↦₆₄ (A.cnt x.kept + 1#64)) ∗ A.rest S B x.kept))

variable (hs : W.Stk)

def raise (b : Bool) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W) :=
  if b then cnt hs x else x

omit [XHost] in
def raised (b : Bool) (σ : RState) : RState := if b then σ.asked else σ

theorem krep_raise (b : Bool) {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState}
    (h : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ) :
    ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe (raise hs b x) (raised b σ) := by
  cases b
  · exact h
  · exact krep_cnt hs h

theorem kgeom_raise (b : Bool) {x x' : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)}
    (h : ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) (raise hs b x) x') : ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x' := by
  cases b
  · exact h
  · exact kgeom_cnt hs h

theorem raise_img (b : Bool) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : (raise hs b x).img = x.img := by cases b <;> rfl

variable {K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K} {A : AskEnv K F}

theorem xi_raise (U : AskUp hs K F A) (b : Bool) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : K.xi (raise hs b x).kept = K.xi x.kept := by
  cases b
  · rfl
  · exact U.xi x

def askFrame (K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K) (A : AskEnv K F) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (lim : BitVec 64) (φ : Nat) (e : Bool) (M : SepProp) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
      ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗ HotCellsApp2 S x.img.tapp ∗
      HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi) ∗
    (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ LGCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    (((S + 704#64) ↦₆₄ F.lit x.kept) ∗ A.rest S B x.kept) ∗ KnotWords S lim φ e ∗ M

theorem frame_raise (U : AskUp hs K F A) (b : Bool) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (lim : BitVec 64) (φ : Nat) (e : Bool)
    (M : SepProp) :
    seenFrame K S B (raise hs b x) lim φ e M = (((S + 3768#64) ↦₆₄ (if b then A.cnt x.kept + 1#64 else A.cnt x.kept)) ∗ askFrame K F A S B x lim φ e M) := by
  cases b
  · show seenFrame K S B x lim φ e M = (((S + 3768#64) ↦₆₄ A.cnt x.kept) ∗ _)
    unfold seenFrame askFrame
    rw [F.litCells, A.cells]; ac_rfl
  · show seenFrame K S B (cnt hs x) lim φ e M = (((S + 3768#64) ↦₆₄ (A.cnt x.kept + 1#64)) ∗ _)
    unfold seenFrame askFrame
    rw [U.pi, U.hi, U.li, U.t1m, U.t2m, U.rest]
    show ((_ ∗ _ ∗ _ ∗ HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi) ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗
      (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ _) = _
    ac_rfl

theorem wholeAskUpM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    AskUp (ConLecheX86.F2.Prove.View.WholeM.wholeStk M L) (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M L) (wholeAskEnvM M L) where
  xi := fun _ => rfl
  pi := fun _ => rfl
  hi := fun _ => rfl
  li := fun _ => rfl
  t1m := fun _ => rfl
  t2m := fun _ => rfl
  rest := fun S B x => ((ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M L).litCells S B (cnt (ConLecheX86.F2.Prove.View.WholeM.wholeStk M L) x).kept).trans
    (congrArg (SepProp.sepConj _) ((wholeAskEnvM M L).cells S B (cnt (ConLecheX86.F2.Prove.View.WholeM.wholeStk M L) x).kept))

end ConLecheX86.F2.Compose.Bridge.Kept
