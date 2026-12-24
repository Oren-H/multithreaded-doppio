import ConLecheX86.F2.Prove.F10.FrMainPure
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Compose.FrPost.FrontModel
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.PartStream

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Store
open ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1 (bytesU)

/-! ## The name map is not empty, line by line -/

/-- One line keeps the name map non-empty. -/
theorem applyLineM_nn0 {room : Room} {p p' : PState} {r : LineRec} {n : Nat}
    (hp : 0 < p.names.size) (h : applyLineMF2 room p r n = .ok p') : 0 < p'.names.size := by
  unfold applyLineMF2 at h
  by_cases hpl : r.placed (n == 0) = true
  · rw [ite_eq_left hpl] at h
    cases r with
    | header => cases h; exact hp
    | name i x => exact (ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.nameEntry_keep_r9 h).2.2.2
    | level i x => rw [(ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.levelEntry_keep_r9 h).2.2.2]; exact hp
    | expr i x => rw [ConLecheX86.F2.Prove.F1.PgView.exprEntry_names h]; exact hp
    | decl d =>
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact hp
        · cases h
  · rw [ite_eq_right (by simpa using hpl)] at h
    cases h

end ConLecheX86.F2.Compose.Supply.PartStream
