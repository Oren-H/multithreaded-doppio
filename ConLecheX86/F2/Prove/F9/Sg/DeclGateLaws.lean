import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLeche.Kernel.CoreDefs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC

variable [XHost] (A : ArmsIR)

/-- **The ENV_TOP word stands for the environment table**: a grown layout of a state with the same table has the same
word. -/
def TopKeep : Prop :=
  ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (σ' : DS A.C) (g' : A.G), A.Grows σ g σ' g' → σ'.env = σ.env →
    A.Inv σ g → A.Inv σ' g' → A.top S B g' = A.top S B g

/-- **The word `S_LIT_RES`** (`S + 704`): the view holds it, and where its bit 2 is set the environment that the view
stands for has the constants of a byte array literal. -/
def LitByteLaw : Prop :=
  ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G), VHeldR A S B σ g → ∃ (w : BitVec 64) (F : SepProp),
    A.V S B σ g = (((S + 704#64) ↦₆₄ w) ∗ F) ∧
      (w.toNat / 4 % 2 = 1 → ∀ env, EnvOKV (stOR A σ) (A.fv σ g) env → byteLitStored env = true)

end

end ConLecheX86.F2.Prove.F9.Sg
