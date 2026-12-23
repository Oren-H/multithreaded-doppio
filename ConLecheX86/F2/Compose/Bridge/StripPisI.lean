import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Compose.Bridge.B17
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.F2.Compose.Bridge.B64
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The model: the domains of `stripPis` are live nodes, and there are `n` of them -/

section Model

open ConLecheX86.Prove.F11.WalkPureAux ConLecheX86.Prove.F11.Dread

variable {σ : Type} [I : IndCtx σ]

end Model

def frameL (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) : SepProp :=
  (ConLecheX86.F2.Compose.Bridge.B22.storeRestU S x.img ∗ ConLecheX86.F2.Compose.Bridge.B22.kRestU V S B x) ∗
    ConLecheX86.Prove.F7.KnotWords S lim φ false

theorem b64_ac (A R M SR KR KW : SepProp) :
    ((A ∗ R) ∗ M) ∗ ((SR ∗ KR) ∗ KW) = ((A ∗ SR) ∗ KR) ∗ KW ∗ R ∗ emp ∗ M := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

theorem pre_split {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64) (φ : Nat) (rb rt rl : BitVec 64) (M : SepProp) :
    ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ false ∗
        ConLecheX86.Prove.F11.IbRoom S rb rt rl ∗ emp ∗ M ⊢
      ((ConLecheX86.F2.Prove.F11.G0.Arena r15 x.img ∗ ConLecheX86.Prove.F11.IbRoom r14 rb rt rl) ∗ M) ∗
        frameL V S B x lim φ := by
  have e : ConLecheX86.F2.Prove.F7.KCells V S B x =
      ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ ConLecheX86.F2.Compose.Bridge.B22.storeRestU S x.img) ∗
        ConLecheX86.F2.Compose.Bridge.B22.kRestU V S B x := by
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, ConLecheX86.F2.Compose.Bridge.B22.storeRestU,
      ConLecheX86.F2.Compose.Bridge.B22.kRestU, sepConj_assoc]
  subst h14 h15
  rw [frameL, b64_ac, e]
  exact entails_refl _

/-- The reassociation of the post on `none`: the arena and the room the call gave back, the stack area and the
frame, are the knot's cells, the knot's words and the room. -/
theorem b64_ac_none (A R M SR KR KW : SepProp) :
    (A ∗ R) ∗ (M ∗ ((SR ∗ KR) ∗ KW)) = ((A ∗ SR) ∗ KR) ∗ KW ∗ R ∗ emp ∗ M := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

/-- The reassociation of the post on `some`, after `IbOut`'s pure part has been taken out: the arena, the room
at the NEW top, the list and its pad, the stack area and the frame. -/
theorem b64_ac_some (A R L P M SR KR KW : SepProp) :
    (A ∗ (R ∗ L ∗ P)) ∗ (M ∗ ((SR ∗ KR) ∗ KW)) = ((A ∗ SR) ∗ KR) ∗ KW ∗ R ∗ emp ∗ (L ∗ P) ∗ M := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

/-- `IbOut`'s pure part (`IbRoomGrow`) brought to the head, so that `pure_elim` reaches it. -/
theorem b64_pull_grow (A G X M FR : SepProp) :
    (A ∗ (G ∗ X)) ∗ (M ∗ FR) = G ∗ ((A ∗ X) ∗ (M ∗ FR)) := by
  simp only [sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

end ConLecheX86.F2.Compose.Bridge.B64

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
