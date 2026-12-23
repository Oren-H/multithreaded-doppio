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

/-- **One non-first line grows the store**: `applyLineMF2` at `n = 1`. -/
theorem lineStep_grows {room : Room} {p p' : PState} {l : List UInt8} (hp : Inv p)
    (h : lineStep room p l = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  unfold lineStep at h
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact applyLineM_growsF2 hp h

/-- **The header line grows the store**: the same at `n = 0`. -/
theorem headStep_grows {room : Room} {p p' : PState} {l : List UInt8} (hp : Inv p)
    (h : headStep room p l = .ok p') : Inv p' ∧ Grows p.st p'.st := by
  unfold headStep at h
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact applyLineM_growsF2 hp h

/-- **A list of non-first lines grows the store**, by induction on the list. -/
theorem linesM_grows {room : Room} : ∀ (ls : List (List UInt8)) {p p' : PState}, Inv p →
    linesM room p ls = .ok p' → Inv p' ∧ Grows p.st p'.st
  | [], p, p', hp, h => by
    rw [linesM] at h; cases h; exact ⟨hp, Grows.refl _⟩
  | l :: ls, p, p', hp, h => by
    rw [linesM] at h
    cases hs : lineStep room p l with
    | error e => rw [hs] at h; cases h
    | ok p₁ =>
      rw [hs] at h
      obtain ⟨hp₁, g₁⟩ := lineStep_grows hp hs
      obtain ⟨hp₂, g₂⟩ := linesM_grows ls hp₁ h
      exact ⟨hp₂, g₁.trans g₂⟩

/-- **A whole stream grows the store**: the header, then the rest. -/
theorem streamM_grows {room : Room} {p p' : PState} : ∀ (ls : List (List UInt8)), Inv p →
    streamM room p ls = .ok p' → Inv p' ∧ Grows p.st p'.st
  | [], hp, h => by rw [streamM] at h; cases h; exact ⟨hp, Grows.refl _⟩
  | l :: ls, hp, h => by
    rw [streamM] at h
    cases hs : headStep room p l with
    | error e => rw [hs] at h; cases h
    | ok p₁ =>
      rw [hs] at h
      obtain ⟨hp₁, g₁⟩ := headStep_grows hp hs
      obtain ⟨hp₂, g₂⟩ := linesM_grows ls hp₁ h
      exact ⟨hp₂, g₁.trans g₂⟩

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
    (h1 : streamM room p0 ls1 = .ok p1)
    (h2 : startMF2 p1.st = .ok p2)
    (h3 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p2 ls2 p3) :
    Inv p3 ∧ Grows stN p3.st := by
  obtain ⟨i0, g0⟩ := startM_growsF2 hwf h0
  obtain ⟨i1, g1⟩ := streamM_grows ls1 i0 h1
  obtain ⟨i2, g2⟩ := startM_growsF2 i1.wf h2
  obtain ⟨i3, g3⟩ := inputM_grows i2 h3
  exact ⟨i3, ((g0.trans g1).trans g2).trans g3⟩

end ConLecheX86.F2.Compose.FrPost.Grows
