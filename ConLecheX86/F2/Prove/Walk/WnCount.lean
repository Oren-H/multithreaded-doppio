import ConLecheX86.F2.Prove.Walk.TabTail
import ConLecheX86.F2.Models.Head.ForceLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Link.Head (bounded_iff)

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-- **The count of the live values does not matter for a term whose variables are below both counts.** -/
theorem revGo_count {As : Array Expr} {args : Array Handle} {n k k' : Nat} (hn : n ≤ args.size) (hk : k ≤ n) : ∀ (h d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS),
    RevInv As args (vsOf As n k) s → s.st.decodeE h = some E → E.looseBVarsBounded (d + k) = true → E.looseBVarsBounded (d + k') = true → k' ≤ n →
    instRevGoF2 memoNever args n k h d s = some (r, s') → instRevGoF2 memoNever args n k' h d s = some (r, s') := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E r s' hi hd hb hb' hk' hrun
  have hsp : ∀ c, GoSpecAtF2 memoNever As args n k c := instRevGo_specF2 hn k hk
  have henter : ∀ {c d : Nat} {s : WS} {C : Expr} {r : Handle} {s' : WS}, c < h → RevInv As args (vsOf As n k) s → s.st.decodeE c = some C →
      C.looseBVarsBounded (d + k) = true → C.looseBVarsBounded (d + k') = true → instRevEnterF2 memoNever args n k c d s = some (r, s') →
      instRevEnterF2 memoNever args n k' c d s = some (r, s') ∧ RevInv As args (vsOf As n k) s' ∧ Ext s.st s'.st := by
    intro c d s C r s' hc hi hC h1 h2 hr
    have hp := enter_specF2 (hsp c) hi hC hr
    refine ⟨?_, hp.1, hp.2.1.ext⟩
    rw [instRevEnterF2] at hr ⊢
    split at hr
    · rename_i hcut; rw [ite_eq_left hcut]; exact hr
    · rename_i hcut; rw [ite_eq_right hcut]; exact ihh c hc d s C r s' hi hC h1 h2 hk' hr
  have hbody : ∀ {c d : Nat} {s : WS} {C : Expr} {r : Handle} {s' : WS}, c < h → RevInv As args (vsOf As n k) s → s.st.decodeE c = some C →
      C.looseBVarsBounded (d + k + 1) = true → C.looseBVarsBounded (d + k' + 1) = true →
      (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) s else some (c, s)) = some (r, s') →
      (if d < satLbr then instRevEnterF2 memoNever args n k' c (d + 1) s else some (c, s)) = some (r, s') := by
    intro c d s C r s' hc hi hC h1 h2 hr
    split at hr
    · rename_i hl
      rw [ite_eq_left hl]
      exact (henter hc hi hC (by rw [show d + 1 + k = d + k + 1 by omega]; exact h1) (by rw [show d + 1 + k' = d + k' + 1 by omega]; exact h2) hr).1
    · rename_i hl; rw [ite_eq_right hl]; exact hr
  rw [instRevGoF2] at hrun ⊢
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb hb'
    simp only [hv] at hrun ⊢
    by_cases hlt : i < d
    · rw [ite_eq_left hlt] at hrun ⊢; exact hrun
    rw [ite_eq_right hlt] at hrun ⊢
    have h1 : i - d < k := by omega
    have h2 : i - d < k' := by omega
    rw [dite_eq_left h1] at hrun
    rw [dite_eq_left h2]; exact hrun
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb hb'
    simp only [hv, dite_eq_left hfl, dite_eq_left hal, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i f' s₁ hr₁
    obtain ⟨e₁, hi₁, hx₁⟩ := henter hfl hi hf hb.1 hb'.1 hr₁
    split at hrun
    · cases hrun
    rename_i a' s₂ hr₂
    obtain ⟨e₂, -, -⟩ := henter hal hi₁ (decodeE_ext hx₁ ha) hb.2 hb'.2 hr₂
    simp only [e₁, e₂]; exact hrun
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hbd⟩ := decodeE_lam_inv hd
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb hb'
    simp only [hv, dite_eq_left htl, dite_eq_left hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨e₁, hi₁, hx₁⟩ := henter htl hi ht hb.1 hb'.1 hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    have e₂ := hbody hbl hi₁ (decodeE_ext hx₁ hbd) hb.2 hb'.2 hr₂
    simp only [e₁, e₂]; exact hrun
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hbd⟩ := decodeE_forallE_inv hd
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb hb'
    simp only [hv, dite_eq_left htl, dite_eq_left hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨e₁, hi₁, hx₁⟩ := henter htl hi ht hb.1 hb'.1 hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    have e₂ := hbody hbl hi₁ (decodeE_ext hx₁ hbd) hb.2 hb'.2 hr₂
    simp only [e₁, e₂]; exact hrun
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hxx, hbd⟩ := decodeE_letE_inv hd
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb hb'
    simp only [hv, dite_eq_left htl, dite_eq_left hxl, dite_eq_left hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨e₁, hi₁, hx₁⟩ := henter htl hi ht hb.1.1 hb'.1.1 hr₁
    split at hrun
    · cases hrun
    rename_i x' s₂ hr₂
    obtain ⟨e₂, hi₂, hx₂⟩ := henter hxl hi₁ (decodeE_ext hx₁ hxx) hb.1.2 hb'.1.2 hr₂
    split at hrun
    · cases hrun
    rename_i b' s₃ hr₃
    have e₃ := hbody hbl hi₂ (decodeE_ext (Ext.trans hx₁ hx₂) hbd) hb.2 hb'.2 hr₃
    simp only [e₁, e₂, e₃]; exact hrun
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, -, he⟩ := decodeE_proj_inv hd
    simp only [Expr.looseBVarsBounded] at hb hb'
    simp only [hv, dite_eq_left hel, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i e' s₁ hr₁
    obtain ⟨e₁, -, -⟩ := henter hel hi he hb hb' hr₁
    simp only [e₁]; exact hrun
  | fvar idx T => obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd; simp only [hv] at hrun ⊢; exact hrun
  | sort u => obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd; simp only [hv] at hrun ⊢; exact hrun
  | const nm us => obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd; simp only [hv] at hrun ⊢; exact hrun
  | lit l =>
    cases l with
    | natVal v => have hv := decodeE_natLit_inv hd; simp only [hv] at hrun ⊢; exact hrun
    | strVal x => obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd; simp only [hv] at hrun ⊢; exact hrun
    | byteArrayVal x => obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd; simp only [hv] at hrun ⊢; exact hrun

/-- **The same as an equation of runs**: from a store where the term decodes, the walk with `k` live values is the walk with `k'` of them. -/
theorem revGo_count_eq {As : Array Expr} {args : Array Handle} {n k k' : Nat} (hn : n ≤ args.size) (hkk : k ≤ k') (hk' : k' ≤ n) {e d : Nat} {st : Store} {E : Expr}
    (hwf : st.WF) (ha : ArgsDec st args As) (hd : st.decodeE e = some E) (hb : E.looseBVarsBounded (d + k) = true) :
    instRevGoF2 memoNever args n k e d { st := st } = instRevGoF2 memoNever args n k' e d { st := st } := by
  have hb' : E.looseBVarsBounded (d + k') = true := bounded_iff.mpr (Nat.le_trans (bounded_iff.mp hb) (by omega))
  have hk : k ≤ n := Nat.le_trans hkk hk'
  cases h : instRevGoF2 memoNever args n k e d { st := st } with
  | some q => exact (revGo_count hn hk e d _ E q.1 q.2 ⟨hwf, ha, MemoOK.empty _ _⟩ hd hb hb' hk' h).symm
  | none =>
    cases h' : instRevGoF2 memoNever args n k' e d { st := st } with
    | none => rfl
    | some q => exact nomatch h.symm.trans (revGo_count hn hk' e d _ E q.1 q.2 ⟨hwf, ha, MemoOK.empty _ _⟩ hd hb' hb hk h')

/-- **An answer that stands for one count stands for another**, for a term whose variables are below both. -/
theorem StableAt.count {As : Array Expr} {args : Array Handle} {n k k' : Nat} (hn : n ≤ args.size) (hk : k ≤ n) (hk' : k' ≤ n) {e d : Nat} {st : Store} {E : Expr} {r : Handle}
    (hwf : st.WF) (ha : ArgsDec st args As) (hd : st.decodeE e = some E) (hb : E.looseBVarsBounded (d + k) = true) (hb' : E.looseBVarsBounded (d + k') = true)
    (h : StableAt args n k e d st r) : StableAt args n k' e d st r :=
  revGo_count hn hk e d { st := st } E r { st := st } ⟨hwf, ha, MemoOK.empty _ _⟩ hd hb hb' hk' h

/-- **The values nearest to one top**: `n` of them give what `n'` of them give, for a term whose variables are below both counts. -/
theorem stableAt_hsBelow (A : ConLecheX86.Link.Head.Area) {t n n' : Nat} (hn : n ≤ n') (ht : n' ≤ t) {As : Array Expr} {e d : Nat} {st : Store} {E : Expr} {r : Handle}
    (hwf : st.WF) (ha : ArgsDec st (A.hsBelow t n') As) (hd : st.decodeE e = some E) (hb : E.looseBVarsBounded (d + n) = true) (hb' : E.looseBVarsBounded (d + n') = true) :
    StableAt (A.hsBelow t n) n n e d st r ↔ StableAt (A.hsBelow t n') n' n' e d st r := by
  have hs : n' ≤ (A.hsBelow t n').size := by simp [ConLecheX86.Link.Head.Area.hsBelow]
  have h1 : StableAt (A.hsBelow t n) n n e d st r ↔ StableAt (A.hsBelow t n') n' n e d st r := by
    unfold StableAt; rw [revGo_tail (.hsBelow A hn ht) n (Nat.le_refl _)]
  rw [h1]
  exact ⟨fun h => h.count hs hn (Nat.le_refl _) hwf ha hd hb hb', fun h => h.count hs (Nat.le_refl _) hn hwf ha hd hb' hb⟩

end ConLecheX86.F2.Prove.Walk
