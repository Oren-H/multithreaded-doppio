import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Models.LamWanted
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

variable [XHost] (V : KView)

/-- The plain read of the ghost `a` is the lasting kept type of `h`. -/
def KeptRead (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (h : Nat) (σ : RState) : Prop :=
  (ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 →
    keptTypeH false h σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), σ)) ∧
  (ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 → keptTypeH false h σ = .ok (none, σ))

/-- **`T1Inline` with the kept read**: the same ghost also says what `keptTypeH false` reads. -/
def T1InlineK (probeT : EnvV → Bool → Handle → RM (Option Handle)) : Prop :=
  ∀ (S B lim : BitVec 64) (φ : Nat) (fe : EnvV) (x : KImg V) (σ : RState) (h : Nat) (M : SepProp),
    KRep V fe x σ → LiveE σ.store h → KAcc V S B x →
    ∃ (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp),
      ((KCells V S B x ∗ KnotWords S lim φ false ∗ M) = (ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B a ∗ Fr) ∧
      a.h = h ∧ a.e = false ∧ h + 2 < a.us.length ∧
      (ConLecheX86.F2.Prove.Kept.smallU a.us h = false → h + 5 < a.us.length) ∧ a.us.length ≤ 2 ^ 32 ∧
      SideOK a.t1 ∧ a.n < 2 ^ 64 ∧ RdOK B (4 * a.us.length) ∧ RdOK a.t1.base (8 * a.t1.slots.length) ∧
      (ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 →
        probeT fe false h σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), σ) ∧
        LiveE σ.store (ConLecheX86.F2.Prove.Kept.TypeGet.plain a)) ∧
      (ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 → a.n = 0 → probeT fe false h σ = .ok (none, σ))) ∧
      KeptRead a h σ

theorem T1InlineK.t1Inline {probeT : EnvV → Bool → Handle → RM (Option Handle)} (h : T1InlineK V probeT) :
    T1Inline V probeT := by
  intro S B lim φ fe x σ i M h1 h2 h3
  obtain ⟨a, Fr, h4, -⟩ := h S B lim φ fe x σ i M h1 h2 h3
  exact ⟨a, Fr, h4⟩

end ConLecheX86.F2.Prove.F7.Infer.Entry
