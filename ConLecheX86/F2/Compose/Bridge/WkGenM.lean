import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.BvarView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.Bridge.WkGenM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

def tgenWholeM [XHost] {L2 : Lim2} (M : LMap) (L : F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Bridge.TGen (F2.Prove.View.WholeM.wholeKView M L) where
  gen i := i.gen
  fr S i := BvarCells S i.bv
  cells S i := by
    show BvarCells S i.bv ∗ GenCells S i.gen ⊢ GenCells S i.gen ∗ BvarCells S i.bv
    exact fun hp hh => (sepConj_comm _ _ ▸ hh)
  ok h := h.2.1
  acc h := h.2
  upd i g := { i with gen := g }
  upd_cells S i g := by
    show GenCells S g ∗ BvarCells S i.bv ⊢ BvarCells S i.bv ∗ GenCells S g
    exact fun hp hh => (sepConj_comm _ _ ▸ hh)
  made {st st' img img' i v h g'} htok hso0 hv hfix hint _ hgo hpo _ _ :=
    ⟨htok.1.of_intern2 hso0.wf (fun j hj => by subst hj; simp [inGen, genFixed, genVar] at hv)
      ((ConLecheX86.Model.Store.internC2_fixed hfix).symm.trans hint), hgo, hpo⟩
  upd_acc {S i g} hta hgb hgl := by
    refine ⟨hta.1, ?_⟩
    show WrOK g.base (8 * 2 ^ g.lg)
    rw [hgb, hgl]
    exact hta.2
  upd_geom {i g} hgb hgl := ⟨rfl, hgb, hgl⟩

end ConLecheX86.F2.Compose.Bridge.WkGenM

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
