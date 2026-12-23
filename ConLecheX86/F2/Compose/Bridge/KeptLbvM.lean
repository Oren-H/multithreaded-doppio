import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Prove.Kept.ModelT12
import ConLecheX86.Compose.Bridge.KeptLbv
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.LitView
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.View
open ConLecheX86.Compose.Bridge.Kept
open_if_ns ConLecheX86.F2.Compose.Bridge.Kept
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.KeptM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## The frame: the kept tail without LBV's two cells, over the map -/

def keptTailNoLbvWM (M : LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ ConLecheX86.F2.Prove.View.irTailW S k

omit [XHost] in
theorem keptOKW_lbvM {M : LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) :
    k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
      k.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 ∧ k.lbvI.OK σ.store :=
  ⟨h.1.lbvLen, h.1.lbvFit, h.1.lbvOK⟩

theorem keptAccW_lbvM {M : LMap} {S : BitVec 64} (B : BitVec 64) {k : ConLecheX86.F2.Prove.View.KeptW}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : k.lbvI.acc S :=
  h.2.2.2.2.2.2.2.2.2.2.1

omit [XHost] in
theorem keptOKW_setLbvM {M : LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (ws : List (BitVec 64))
    (hl : ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hok : ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨k.lbvB, ws⟩ σ.store) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img { k with lbv := ws } σ :=
  ⟨{ h.1 with lbvLen := hl, lbvOK := hok }, { h.2 with }⟩

/-! ## LBV's view of the whole view, over the map -/

def wholeKeptLbvM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (wholeKeptKRelM M L) where
  lbvI k := k.lbvI
  krest S _ k := keptTailNoLbvWM M S k
  cells S _ k := by
    show keptTailWM M S k = (k.lbvI.cells S ∗ keptTailNoLbvWM M S k)
    unfold keptTailWM keptTailNoLbvWM
    ac_rfl
  ok hk := keptOKW_lbvM hk
  acc := fun {_S B _k} ha => keptAccW_lbvM (B := B) ha
  back ws hk hl hok :=
    ⟨_, keptOKW_setLbvM hk ws hl hok, ConLecheX86.F2.Prove.View.keptGeomW_setLbv _ ws,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-! ## The ties the types DO allow: field by field at the full map -/

end ConLecheX86.F2.Compose.Bridge.KeptM
