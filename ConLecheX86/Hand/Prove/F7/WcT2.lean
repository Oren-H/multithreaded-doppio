import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KeyNoVar
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.Prove.F7.WhnfCoreModel

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.WcT2

variable [XHost]

/-- **The knot view's plain whnfCore read at tower `false`**, what `whnf_core`'s inline copy of `kr_wcore_get`'s
plain arms stands on (see the module's head). -/
def WcT2 (W : ConLecheX86.F2.Prove.F7.KView) (probeW : EnvV → Bool → Handle → RM (Option Handle)) : Prop :=
  ∀ (S B lim : BitVec 64) (φ : Nat) (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg W) (σ : RState) (h : Nat)
    (M : SepProp),
    ConLecheX86.F2.Prove.F7.KRep W fe x σ → ConLecheX86.Prove.F7.LiveE σ.store h → ConLecheX86.F2.Prove.Kept.isFv σ.store h = false →
    ConLecheX86.F2.Prove.F7.KAcc W S B x →
    ∃ (a : ConLecheX86.F2.Prove.Kept.WcoreGet.Args) (Fr : SepProp),
      (ConLecheX86.F2.Prove.F7.KCells W S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ false ∗ M) =
        (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B a ∗ Fr) ∧
      a.h = h ∧ a.e = false ∧ a.us = x.img.us ∧ h + 2 < a.us.length ∧
      (ConLecheX86.F2.Prove.Kept.smallU a.us h = false → h + 5 < a.us.length) ∧ a.us.length ≤ 2 ^ 32 ∧
      T2OK a.t2 ∧ a.n < 2 ^ 64 ∧ RdOK B (4 * a.us.length) ∧ RdOK a.t2.base (8 * a.t2.slots.length) ∧
      (ConLecheX86.F2.Prove.Kept.WcoreGet.plain a ≠ 0 →
        probeW fe false h σ = .ok (some (ConLecheX86.F2.Prove.Kept.WcoreGet.plain a), σ) ∧
        ConLecheX86.Prove.F7.LiveE σ.store (ConLecheX86.F2.Prove.Kept.WcoreGet.plain a)) ∧
      (ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = 0 → a.n = 0 → probeW fe false h σ = .ok (none, σ))

end ConLecheX86.Hand.Prove.F7.WcT2
