import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86.F2.Prove.F7.HeadTyRawF2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.F7.HeadTyRaw
open ConLecheX86.F2.Prove.F7.Infer.Body.App (rawMatch rawMtH)

namespace ConLecheX86.F2.Prove.Head

variable {P env : Env} {fe : EnvV}

theorem rawMatch_says {st : Store} {ks us : List Handle} {dom : Handle} {acc : Array Handle} {ta : Handle} (h : rawMatch st ks us dom acc ta = true) :
    MtSays st ks us dom acc ta := by
  unfold rawMatch at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Or.inl h
  · split at h
    · rename_i h1
      exact Or.inl ⟨h1.1, h⟩
    · exact Or.inr h

/-- **The match only reads, and calls a domain matched in these ways alone.** -/
theorem rawMtH_says {h t ta : Handle} {args : Array Handle} {s s' : RState} {b : Bool} (hr : rawMtH fe h t args ta s = .ok (b, s')) :
    s' = s ∧ (b = true → ∃ n us usL c, s.store.viewE? h = some (.const n us) ∧ s.store.viewLs? us = some usL ∧ fe.base.findH s.store n = some c ∧
      MtSays s.store c.cv.lps usL t args ta) := by
  unfold rawMtH at hr
  split at hr
  · rename_i n us h1
    split at hr
    · rename_i usL c h2 h3
      cases hr
      exact ⟨rfl, fun hb => ⟨n, us, usL, c, h1, h2, h3, rawMatch_says hb⟩⟩
    · cases hr
      exact ⟨rfl, fun hb => absurd hb (by decide)⟩
  · cases hr
    exact ⟨rfl, fun hb => absurd hb (by decide)⟩

/-- **The walk's functions in the checker's knot give what the link asks.** -/
theorem rawOK_rawF : RawOK P env fe rawF where
  first := fun hr => (Prod.mk.inj (Except.ok.inj hr)).2.symm
  mark := fun hs => markConstTy_runs hs
  lr := fun hS hP _ => lrH_piece hS hP
  mt := fun hS hP _ => mtPiece_of hS hP fun hr => rawMtH_says hr

end ConLecheX86.F2.Prove.Head
