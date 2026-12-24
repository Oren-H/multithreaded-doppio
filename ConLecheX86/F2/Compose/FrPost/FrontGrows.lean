import ConLecheX86.F2.Prove.F1.RenumLines
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.M5.Grows
import ConLecheX86.Compose.FrPost.FrontGrows
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.FrPost.Grows

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Link.Parse.Grow (Inv applyLineM_growsF2 startM_growsF2)
open ConLecheX86.Link.Kept (Grows)
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)

/-- **Records applied in order grow the store.** -/
theorem foldApp_grows {room : Room} : ∀ {rs : List LineRec} {p p' : PState} {n : Nat}, Inv p →
    ConLecheX86.Link.Renum.foldApp (applyLineMF2 room) p rs n = .ok p' → Inv p' ∧ Grows p.st p'.st
  | [], p, p', n, hp, h => by cases h; exact ⟨hp, Grows.refl _⟩
  | r :: rs, p, p', n, hp, h => by
    unfold ConLecheX86.Link.Renum.foldApp at h
    cases ha : applyLineMF2 room p r n with
    | error e => rw [ha] at h; cases h
    | ok p1 =>
      rw [ha] at h
      obtain ⟨hp1, g1⟩ := applyLineM_growsF2 hp ha
      obtain ⟨hp2, g2⟩ := foldApp_grows hp1 h
      exact ⟨hp2, g1.trans g2⟩

/-- **The input's parse grows the store**: its lines are records applied in order, their ids renumbered. -/
theorem inputM_grows {room : Room} {p p' : PState} {ls : List (List UInt8)} (hp : Inv p)
    (h : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p ls p') : Inv p' ∧ Grows p.st p'.st := by
  obtain ⟨m', h⟩ := h
  obtain ⟨rs, -, h2⟩ := ConLecheX86.Prove.F1.RenumLines.streamR_records
    (ConLecheX86.F2.Prove.F1.RenumLines.applyLineM_appSucc room) h
  obtain ⟨rs', -, h3⟩ := ConLecheX86.Link.Renum.foldR_ok h2
  exact foldApp_grows hp h3

theorem frontGrows {room : Room} {stN : Store} {p0 p1 p2 p3 : PState}
    {ls1 ls2 : List (List UInt8)}
    (hwf : stN.WF)
    (h0 : startMF2 stN = .ok p0)
    (h1 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p0 ls1 p1)
    (h2 : startMF2 p1.st = .ok p2)
    (h3 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p2 ls2 p3) :
    Inv p3 ∧ Grows stN p3.st := by
  obtain ⟨i0, g0⟩ := startM_growsF2 hwf h0
  obtain ⟨i1, g1⟩ := inputM_grows i0 h1
  obtain ⟨i2, g2⟩ := startM_growsF2 i1.wf h2
  obtain ⟨i3, g3⟩ := inputM_grows i2 h3
  exact ⟨i3, ((g0.trans g1).trans g2).trans g3⟩

end ConLecheX86.F2.Compose.FrPost.Grows
