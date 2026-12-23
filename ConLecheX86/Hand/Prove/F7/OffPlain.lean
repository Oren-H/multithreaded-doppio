import ConLecheX86.F2.Prove.F7.OffsetMeets2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.Hand.Prove.F7.OffPlain
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open_if_ns ConLecheX86.Prove.F7.Offset
open_if_ns ConLecheX86.F2.Prove.F7.Offset

/-- A plain side is not `isNatZero`. -/
theorem plain_nz {st : Store} {us : List (BitVec 32)} {fe : EnvV} (hwf : st.WF) (har : ArenaOK2 st us)
    (hp : PayloadOK2 st us) {z g a : Nat} (hz : PinnedConst st fe .natZeroName z) {v : NodeE}
    (hv : st.viewE? a = some v)
    (h : (∃ f y, v = .app f y ∧ f ≠ g) ∨ (tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 9 ∧ a ≠ z)) :
    nzV fe st v = false := by
  rcases h with ⟨f, y, rfl, -⟩ | ⟨-, h9, hne⟩
  · rfl
  · cases hc : nzV fe st v
    · rfl
    · rcases (nz_iff hwf har hp hz hv).mp hc with h | ⟨h, -⟩
      · exact absurd h hne
      · exact absurd h h9

/-- `natPred?` of a plain side is `none`, the state unchanged. -/
theorem plain_np {σ : RState} {fe : EnvV} (hwf : σ.store.WF) {z g a : Nat}
    (hg : PinnedConst σ.store fe .natSuccName g) {v : NodeE} (hv : σ.store.viewE? a = some v)
    (h : (∃ f y, v = .app f y ∧ f ≠ g) ∨ (tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 9 ∧ a ≠ z)) :
    natPredH?MkF2 fe a σ = .ok (none, σ) := by
  rcases h with ⟨f, y, rfl, hne⟩ | ⟨h5, h9, -⟩
  · exact np_notsucc hwf hv hg hne
  · exact np_other hv h9 h5

/-- **Two plain sides: `defeqOffsetH` answers `none` with the state unchanged.** -/
theorem off_plain {k : KnotH} {fe : EnvV} {d : Nat} {σ : RState} {us : List (BitVec 32)}
    (hwf : σ.store.WF) (har : ArenaOK2 σ.store us) (hp : PayloadOK2 σ.store us) {z g a b : Nat}
    (hz : PinnedConst σ.store fe .natZeroName z) (hg : PinnedConst σ.store fe .natSuccName g)
    {va vb : NodeE} (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb)
    (hpa : (∃ f y, va = .app f y ∧ f ≠ g) ∨ (tagOf (.e va) ≠ 5 ∧ tagOf (.e va) ≠ 9 ∧ a ≠ z))
    (hpb : (∃ f y, vb = .app f y ∧ f ≠ g) ∨ (tagOf (.e vb) ≠ 5 ∧ tagOf (.e vb) ≠ 9 ∧ b ≠ z)) :
    defeqOffsetHF2 k fe d a b σ = .ok (none, σ) := by
  have hn : (nzV fe σ.store va && nzV fe σ.store vb) = false := by
    rw [plain_nz hwf har hp hz ha hpa]; rfl
  rw [off_lits ha hb hn]
  cases hl : (litV va && litV vb)
  · rw [offT1_pred ha hb hl, offT2_run (plain_np hwf hg ha hpa), offT3_run (plain_np hwf hg hb hpb), offT4_nl]
  · rw [Bool.and_eq_true] at hl
    exact offT1_none ha hb hl.1 hl.2

end ConLecheX86.Hand.Prove.F7.OffPlain
