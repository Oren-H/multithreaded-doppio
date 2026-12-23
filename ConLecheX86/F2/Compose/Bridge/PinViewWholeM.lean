import ConLecheX86.F2.Compose.Bridge.PinViewWhole
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.Words32Bridge
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.PinViewWholeM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

section View

variable [XHost] (M : LMap) {L2 : Lim2} (L : F2.Prove.View.WholeLaws L2)

/-- **The pin ghost read off the knot's ghost at the map's view**: the store `st` (the model state's), the
knot image's store image, the environment view `fe` and its decode `env`, ENV's image, the H cells, the fuel word
`f`, the limit word, the stack bottom (`PinViewWhole.pinArgs` at `WholeM.wholeKView M L`). -/
def pinArgsM (S B : BitVec 64) (st : Store) (fe : EnvV) (env : Env)
    (x : F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (f : Nat) (lim lo : BitVec 64) :
    ConLecheX86.F2.Prove.F9.PinsB.PArgs :=
  ⟨S, B, st, x.img, fe, env, x.env, x.hs, f, lim, lo⟩

/-- **The knot's cells no check holds, at the map's view**: the store's other tables, the kept tables (the map's
`WholeM.keptCellsW M`, whose limb space is `limbW M S`), the tower word `S_EAGER`. -/
def pinFrameM (S B : BitVec 64) (x : F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (e : Bool) : SepProp :=
  (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells S x.tv ∗ ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B x.kept ∗
    ConLecheX86.Prove.F7.TowerCell S e

/-- **The knot's cells and words ARE the checks' cells and the frame, at the map's view**, at every fuel word
`f` (the pre at the call's fuel, the post at the check's `f'`). The H area is written with the store's `↦₃₂*`
in `KCells` and with the heap's in `PCells` (`Words32Bridge.words32_eq`); every other factor is the same up to
unfolding, the kept factor at the map's limb space. The reassociation is `PinViewWhole.pv_ac`, which names
variables only and therefore no map. -/
theorem kcells_splitM (S B lim lo : BitVec 64) (f : Nat) (e : Bool) (st : Store) (fe : EnvV) (env : Env)
    (x : F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :
    F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x ∗
        ConLecheX86.Prove.F7.KnotWords S lim f e =
      ConLecheX86.F2.Prove.F9.PinsB.PCells (pinArgsM M L S B st fe env x f lim lo) f ∗
        pinFrameM M L S B x e := by
  show (StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells S x.tv ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells S B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells S B x.kept) ∗
      (ConLecheX86.Prove.F7.LimitCell S lim ∗ ConLecheX86.Prove.F7.FuelCell S f ∗
        ConLecheX86.Prove.F7.TowerCell S e) = _
  rw [ConLecheX86.Prove.F9.Pin.words32_eq]
  exact ConLecheX86.F2.Compose.Bridge.PinViewWhole.pv_ac (StoreCells2 B S x.img)
    ((ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells S x.tv)
    (ConLecheX86.Prove.Env.EnvCells S x.env) (X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs)
    (ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B x.kept) (ConLecheX86.Prove.F7.LimitCell S lim)
    (ConLecheX86.Prove.F7.FuelCell S f) (ConLecheX86.Prove.F7.TowerCell S e)

/-- **The checks' access facts from the knot's, at the map's view** (the three factors read are the store's,
ENV's and the H area's; the kept factor, the only one the map moves, is not read). -/
theorem pacc_of_kaccM {S B lim lo : BitVec 64} {f : Nat} {st : Store} {fe : EnvV} {env : Env}
    {x : F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)}
    (hk : F2.Prove.F7.KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x) :
    ConLecheX86.F2.Prove.F9.PinsB.PAcc (pinArgsM M L S B st fe env x f lim lo) :=
  ⟨hk.1, hk.2.2.1, hk.2.2.2.1⟩

/-- **`EnvOKV` of the knot's view at the map** from `KRep`, given that every overlay entry decodes (`hov`, the
field `EnvOKW.ovlDec`). The argument is `PinViewWhole.envOKV_ovl`, which names no view. -/
theorem okv_of_krepM {fe : EnvV} {x : F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)} {σ : RState}
    (hk : F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ)
    (hov : ∀ c ∈ fe.ovl, (σ.store.decCI c).isSome = true) : ∃ env, EnvOKV σ.store fe env := by
  have hwf : σ.store.WF := hk.1.wf
  have hE : F2.Prove.F7.EnvOKW fe σ.store x.img x.env := hk.2.2.1
  have hH : HOKW fe σ.store x.hs := hk.2.2.2.1
  obtain ⟨env, hd⟩ := Option.isSome_iff_exists.mp hE.envDec
  obtain ⟨os, hos⟩ := PinViewWhole.pv_mapM_some hov
  exact ⟨_, PinViewWhole.envOKV_ovl hwf hE.rep hd hos hH.wkOK⟩

/-- **`EnvOKV` of the knot's view at the map from `KRep` alone**: the overlay fact is `EnvOKW.ovlDec`. -/
theorem okv_of_krepM' {fe : EnvV} {x : F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)} {σ : RState}
    (hk : F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ) : ∃ env, EnvOKV σ.store fe env :=
  okv_of_krepM M L hk
    (hk.2.2.1 : F2.Prove.F7.EnvOKW fe σ.store x.img x.env).ovlDec

/-- **The checks' representation from the knot's, at the map's view**: the store image, ENV's relation, the H
area's pinned table, the fuel bound, the stack slack, and the view's `EnvOKV` (`okv_of_krepM`). -/
theorem prep_of_krepM {S B lim lo : BitVec 64} {f : Nat} {fe : EnvV} {env : Env}
    {x : F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)} {σ : RState}
    (hk : F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ) (hokv : EnvOKV σ.store fe env)
    (hf : f ≤ ConLecheX86.Prove.F7.fuelTop)
    (hsl : lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ lim.toNat) :
    ConLecheX86.F2.Prove.F9.PinsB.PRep (pinArgsM M L S B σ.store fe env x f lim lo) := by
  have hE : F2.Prove.F7.EnvOKW fe σ.store x.img x.env := hk.2.2.1
  have hH : HOKW fe σ.store x.hs := hk.2.2.2.1
  refine ⟨hk.1, hE.rep, hokv, hH.bi, ?_, hsl⟩
  show f < 2 ^ 64
  exact Nat.lt_of_le_of_lt hf (by unfold ConLecheX86.Prove.F7.fuelTop; decide)

end View

end ConLecheX86.F2.Compose.Bridge.PinViewWholeM

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
