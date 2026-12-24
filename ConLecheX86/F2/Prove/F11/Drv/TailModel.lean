import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.TailModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Drv.TailModel
open_if_ns ConLecheX86.Prove.F11.Drv.TailModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

section Flags

variable {σ : Type} [IndCtx σ]

end Flags

/-! ## The whole model as the text's sequence of calls -/

section Whole

open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-- **The tail's model, step by step** (at `RState`): the flags' check, the bound, the index sorts, the generated
recursors at the constructors' view (`fe₂b`, `out`), the K check, the stream's recursors (against `ruleOutAll out` at
a block without rules), the tables at `fe₂b`; the answer `fe₂b`. -/
theorem tail_ok (I : IndCtx RState) (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass)
    (Q : List ProjTableH) {σ0 σ1 σ2 σ3 σ4 σ5 σ6 σ7 : RState} {fe2b : EnvV}
    {out : List (CValH × TargetMajor × List Handle)} {u : Unit}
    (h1 : (@checkBlockFlags RState I q : RM Unit) σ0 = .ok ((), σ1))
    (h2 : (@checkBlockBoundF2 RState I mode q.env1 q.p : RM Unit) σ1 = .ok ((), σ2))
    (h3 : (@checkBlockIdxSortsF2 RState I mode q.env1 q.p q.p.members : RM Unit) σ2 = .ok ((), σ3))
    (h4 : (@checkBlockRecF2 RState I mode (consBlockCtors q.p.nP q.p.ctorGroups q.env1) q.p
      (blockNestedBit q.p q.kinds) q.params q.tbl q.rd q.cls block : RM _)
      (Nat.repeat (@IndCtx.bumpGen RState I) (q.p.ctorGroups.foldl (fun n g => n + g.2.length) 0) σ3)
        = .ok ((fe2b, out), σ4))
    (h5 : (streamKCheck (σ := RState) q.p q.p.recs out : RM Unit) σ4 = .ok ((), σ5))
    (h6 : ((if q.p.noRules then @streamRecsCheckF2 RState I mode (consBlockRecsBareTemp q.p 0 out fe2b []).1 q.p.recs
        (ruleOutAll out) else @streamRecsCheckF2 RState I mode (consBlockRecsBareTemp q.p 0 out fe2b []).1 q.p.recs out)
        : RM Unit)
      (Nat.repeat (@IndCtx.bumpGen RState I) (consBlockRecsBareTemp q.p 0 out fe2b []).2.length σ5) = .ok (u, σ6))
    (h7 : (@checkBlockTablesF2 RState I fe2b Q : RM Unit)
      (Nat.repeat (@IndCtx.bumpGen RState I)
        (if (consBlockRecsBareTemp q.p 0 out fe2b []).2.isEmpty then 0 else 1) σ6) = .ok ((), σ7)) :
    (@checkBlockTailF2 RState I mode block q Q : RM EnvV) σ0 = .ok (fe2b, σ7) := by
  unfold checkBlockTailF2
  simp only [flushCaches]
  have hp : ∀ σ : RState, (pure () : RM Unit) σ = .ok ((), σ) := fun _ => rfl
  have hb : ∀ (n : Nat) (σ : RState),
      (bumpLGenN (σ := RState) n : RM Unit) σ = .ok ((), Nat.repeat (@IndCtx.bumpGen RState I) n σ) := fun _ _ => rfl
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3,
    RM.bind_ok (hb (q.p.ctorGroups.foldl (fun n g => n + g.2.length) 0) σ3),
    RM.bind_ok (hp _), RM.bind_ok h4]
  dsimp only
  rw [RM.bind_ok h5,
    RM.bind_ok (hb (consBlockRecsBareTemp q.p 0 out fe2b []).2.length σ5), RM.bind_ok (hp _),
    RM.bind_ok h6,
    RM.bind_ok (hb (if (consBlockRecsBareTemp q.p 0 out fe2b []).2.isEmpty then 0 else 1) σ6),
    RM.bind_ok (hp _), ConLecheX86.Prove.F11.Drv.TailModel.tail_fe3, RM.bind_ok h7]
  rfl

end Whole

end ConLecheX86.F2.Prove.F11.Drv.TailModel
