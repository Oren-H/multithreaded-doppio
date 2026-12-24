import ConLecheX86.M3a.Abstract
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase
import ConLecheX86.M3k.ContextRen

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.F2.FvrLink

/-- The clause of bit 11 of an expression node, from its view. -/
theorem fvrW_of_view {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : Bit11W (hdrAt us h) us (.e v) := by
  obtain ⟨ent, hent, hn⟩ := node?_eq_some (node?_of_viewE hv)
  have hF := har.fvr h ent hent
  rw [hn] at hF
  exact hF.1

/-- **Bit 11 of an expression node's header unit is `fvr8R` of its term with nothing open** (the bit was set by the numbers in the nodes). -/
theorem ArenaOK2.bit11_eq_fvr8R {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us)
    {h : Handle} {E : Expr} (hd : (st.withCtx []).decodeE h = some E) : bit11 us h = fvr8R E := by
  have _ := hwf
  induction E generalizing h with
  | bvar i =>
    have hF : bit11 us h = false := fvrW_of_view har (decodeE_bvar_inv (st := st.withCtx []) hd)
    rw [hF]; rfl
  | fvar idx' ety _ =>
    obtain ⟨idx, ty, hcode, hv, -, -⟩ := decodeE_fvar_inv hd
    have hF : bit11 us h = decide (8 ≤ idx) := fvrW_of_view har hv
    rw [hF, hcode]
    show decide (8 ≤ idx) = decide (8 ≤ Store.numIn [] h idx)
    by_cases hi : idx < 2 ^ 29
    · rw [Store.numIn_nil hi]
    · have h1 : 8 ≤ Store.numIn [] h idx := by
        unfold Store.numIn; rw [if_neg hi]; simp only [List.idxOf?_nil]; omega
      rw [decide_eq_true h1, decide_eq_true (by omega : 8 ≤ idx)]
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    have hF : bit11 us h = false := fvrW_of_view har hv
    rw [hF]; rfl
  | const n ls =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    have hF : bit11 us h = false := fvrW_of_view har hv
    rw [hF]; rfl
  | app ef ea ihf iha =>
    obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
    have hF : bit11 us h = (bit11 us f || bit11 us a) := fvrW_of_view har hv
    rw [hF, ihf hf, iha ha]; rfl
  | lam et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
    have hF : bit11 us h = (bit11 us t || bit11 us b) := fvrW_of_view har hv
    rw [hF, iht ht, ihb hb]; rfl
  | forallE et eb iht ihb =>
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
    have hF : bit11 us h = (bit11 us t || bit11 us b) := fvrW_of_view har hv
    rw [hF, iht ht, ihb hb]; rfl
  | letE et ev eb iht ihv ihb =>
    obtain ⟨t, v, b, hv, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
    have hF : bit11 us h = (bit11 us t || bit11 us v || bit11 us b) := fvrW_of_view har hv
    rw [hF, iht ht, ihv hv', ihb hb]; rfl
  | lit l =>
    cases l with
    | natVal v =>
      have hF : bit11 us h = decide (2 ^ 64 ≤ v) := fvrW_of_view har (decodeE_natLit_inv (st := st.withCtx []) hd)
      rw [hF]; rfl
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      have hF : bit11 us h = false := fvrW_of_view har hv
      rw [hF]; rfl
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      have hF : bit11 us h = false := fvrW_of_view har hv
      rw [hF]; rfl
  | proj n i ee ih =>
    obtain ⟨nh, eh, hv, -, -, -, he⟩ := decodeE_proj_inv hd
    have hF : bit11 us h = bit11 us eh := fvrW_of_view har hv
    rw [hF, ih he]; rfl

/-- **Bit 11 of an expression node's header unit is the model's `fvrOf`**. -/
theorem ArenaOK2.bit11_eq_fvrOf {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us)
    {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : bit11 us h = fvrOf st h := by
  obtain ⟨E', hE'⟩ := decodeE_some (G := st.ctx) hwf.toWF hd []
  have h1 : ({ st with ctx := [] } : Store).decodeE h = some E' := hE'
  rw [ArenaOK2.bit11_eq_fvr8R hwf har hE', fvrOf, h1]

end ConLecheX86.Hand.F2.FvrLink
