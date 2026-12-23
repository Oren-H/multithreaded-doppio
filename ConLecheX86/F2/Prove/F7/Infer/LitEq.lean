import ConLecheX86.F2.Roots.Prove.F7.Infer.LitEq
import ConLecheX86.F2.Prove.F7.Infer.Simple
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F7.Infer.LitEq

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche (natName natZeroName natSuccName)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LitEq

/-! ## The find-first name intern of an existing name (by induction on the name) -/

/-- **Under `WF`, interning a name that `h` decodes to returns `h` and the store
unchanged.** -/
theorem le_rin_hit {st : Store} (hwf : st.WF) :
    ∀ (N : ConLeche.Name) {h : Handle}, st.decodeN h = some N → Red.internNameF2 st N = some (h, st) := by
  intro N
  induction N with
  | anonymous =>
    intro h hd
    have hv : st.viewN? h = some .anonymous := decodeN_inv hd
    exact le_intern_hit hwf (node?_of_viewN hv)
  | str p x ih =>
    intro h hd
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
    have hxs : st.internS2 x = some (xh, st) := le_intern_hit hwf (node?_of_viewS hx)
    have hns : st.mkNStr2 ph xh = some (h, st) := le_intern_hit hwf (node?_of_viewN hv)
    simp [Red.internNameF2, Red.internName._fF2, ih hp, hxs, hns]
  | num p k ih =>
    intro h hd
    obtain ⟨ph, hv, -, hp⟩ := decodeN_inv hd
    have hns : st.mkNNum2 ph k = some (h, st) := le_intern_hit hwf (node?_of_viewN hv)
    simp [Red.internNameF2, Red.internName._fF2, ih hp, hns]

/-! ## The lookups in the monad -/

theorem le_nameH_hit {σ : RState} (hwf : σ.store.WF) {N : ConLeche.Name} {h : Handle}
    (hd : σ.store.decodeN h = some N) : Red.nameHF2 N σ = .ok (h, σ) :=
  ConLecheX86.Prove.F7.Infer.Body.LitEq.le_runW_hit (f := fun st => Red.internNameF2 st N) (le_rin_hit hwf N hd)

theorem le_findName_hit {fe : EnvV} {σ : RState} (hwf : σ.store.WF) {N : ConLeche.Name} {h : Handle}
    (hd : σ.store.decodeN h = some N) : Red.findNameF2 fe N σ = .ok (fe.findV σ.store h, σ) := by
  unfold Red.findNameF2
  rw [RM.bind_ok (le_nameH_hit hwf hd)]
  rfl

/-- `Red.natLitHF2` is M4a's `natLitH` at the well-known table, the store unchanged. -/
theorem le_natLit {fe : EnvV} {σ : RState} (hwf : σ.store.WF) (hwk : WkOK σ.store fe.wk) :
    Red.natLitHF2 fe σ = .ok (ConLecheX86.Model.natLitH σ.store fe fe.wk, σ) := by
  unfold Red.natLitHF2
  rw [RM.bind_ok (le_findName_hit (N := natName) hwf (hwk .natName)),
    RM.bind_ok (le_findName_hit (N := natZeroName) hwf (hwk .natZeroName)),
    RM.bind_ok (le_findName_hit (N := natSuccName) hwf (hwk .natSuccName))]
  rfl

/-! ## The equality -/

/-- **`lit_ok`'s model at the `Nat` mask is M3b's literal test**, as a run on any state whose store is well formed and
holds the well-known table: the same run (answer and state). -/
theorem litOkM_eq {fe : EnvV} {σ : RState} (hwf : σ.store.WF) (hwk : WkOK σ.store fe.wk) (e : Bool) :
    ConLecheX86.F2.Prove.F7.litOkM ⟨1⟩ fe e σ = fe.natLitH σ := by
  show Red.natLitHF2 fe σ = fe.natLitH σ
  rw [le_natLit hwf hwk]
  rfl

theorem litOkEq [XHost] (W : ConLecheX86.F2.Prove.F7.KView)
    (hwk : ∀ fe x σ, ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ →
      WkOK σ.store fe.wk) :
    ConLecheX86.F2.Prove.F7.Infer.Body.Simple.LitOkEq W := by
  intro fe x σ σ1 b e hrep hrun
  rw [← litOkM_eq hrep.1.wf (hwk fe x σ hrep) e]
  exact hrun

end ConLecheX86.F2.Prove.F7.Infer.Body.LitEq
