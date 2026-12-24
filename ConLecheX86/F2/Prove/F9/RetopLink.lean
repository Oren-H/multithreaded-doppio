import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M2.FlushEnv
import ConLecheX86.M4a.Final
import ConLecheX86.M4a.Real
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.RetopLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Arms ConLecheX86.Link
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Link

namespace ConLecheX86.F2.Link.Kept
open_if_ns ConLecheX86.Link ConLecheX86.Link.Kept

/-- A declaration-level state with its store retopped (`retopSt`'s form, at any top `t` and capacity `c`). -/
abbrev retopDS {L2 : Lim2} {mkB : EnvV → Bodies} (t c : Nat) (σ : DS (knotCoreF2 L2 mkB)) :
    DS (knotCoreF2 L2 mkB) :=
  { σ with core := { σ.core with
      store := σ.core.store.restrict (fun h => decide (h < σ.core.store.top)) t c } }

/-- **The boundary invariant is kept by the retop** (top not lower, at most the capacity, capacity at most
`2^32`): the knot's invariant with `LOK` beside it (`KOKL.retop`), the table's decode, the facts and `EnvWF` of the same prefix, the
inline handles. -/
theorem BInv.retop {L2 : Lim2} {mkB : EnvV → Bodies} {σ : DS (knotCoreF2 L2 mkB)} {P : Env}
    {b : Bool} (h : BInv (knotCoreF2 L2 mkB) (KOKB b) σ P) {t c : Nat} (ht : σ.core.store.top ≤ t) (htc : t ≤ c)
    (hc : c ≤ 2 ^ 32) : BInv (knotCoreF2 L2 mkB) (KOKB b) (retopDS t c σ) P := by
  have hwf : σ.core.store.WF := h.kok.up.wf
  exact ⟨⟨h.kok.flag, h.kok.closed, ConLecheX86.Link.Kept.KOKL.retop h.kok.up ht htc hc⟩,
    (ConLecheX86.Link.Kept.retop_envOK hwf t c h.kok.up.base).decode, h.facts, h.envWF,
    ⟨(ConLecheX86.Link.retop_decodeN hwf t c _).trans h.inl.anon,
     (ConLecheX86.Link.retop_decodeL hwf t c _).trans h.inl.lzero, h.inl.ctx⟩⟩

end ConLecheX86.F2.Link.Kept

namespace ConLecheX86.F2.Link
open_if_ns ConLecheX86.Link
open_if_ns ConLecheX86.Link

/-! ## The links of the working model as one value -/

end ConLecheX86.F2.Link
