import ConLecheX86.F2.Prove.F1.Rn.LineLift
import ConLecheX86.Prove.F1.FrLinesC16

open Kraken.X64

open ConLeche ConLeche.Frontend
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Renum (stepR DenseAt nameEntry_sizesF2 levelEntry_sizesF2 exprEntry_sizesF2)
open ConLecheX86.Prove.F1 (line bytesU bytesU_length)
open ConLecheX86.Prove.F1.Lines (enc enc_cons splitLines)
open ConLecheX86.Prove.F1.PgView (LImg)
open ConLecheX86.Prove.F1.PgLine (recOf plCode)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt)
open ConLecheX86.Prove.F1.RenumLines (streamR linesR lineStepR headStepR linesR_cons streamR_cons)
open ConLecheX86.Prove.F1.Rn
open ConLecheX86.Prove.F1.Apply (IdImg)
open ConLecheX86.Prove.Store (StoreImg2)
open ConLecheX86.Link.Parse ConLecheX86.Link.Parse.Entries

namespace ConLecheX86.F2.Prove.F1.Rn

/-! ## The lines in a buffer -/

theorem takeWhile_lf {hd : List UInt8} (h : (10 : UInt8) ∉ hd) (r : List UInt8) :
    (hd ++ 10 :: r).takeWhile (· != 10) = hd := by
  induction hd with
  | nil => simp
  | cons c hd ih =>
    have hc : c ≠ 10 := fun e => h (by simp [e])
    have hl : (10 : UInt8) ∉ hd := fun e => h (by simp [e])
    simp [hc, ih hl]

/-- The first of the lines at `L` is the line at `L`'s start; the others lie after its line feed. -/
theorem linesAt_head {hd : List UInt8} {rest : List (List UInt8)} {L : List (BitVec 8)} (h : LinesAt (hd :: rest) L) :
    LineAt L ∧ line L = hd ∧ LinesAt rest (L.drop (hd.length + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hlen : (enc (hd :: rest)).length = hd.length + 1 + (enc rest).length := by simp; omega
  have hL : bytesU L = hd ++ 10 :: (enc rest ++ (bytesU L).drop (enc (hd :: rest)).length) := by
    conv => lhs; rw [← List.take_append_drop (enc (hd :: rest)).length (bytesU L)]
    rw [h2, enc_cons]; simp
  have hhd : (10 : UInt8) ∉ hd := h1 hd (by simp)
  refine ⟨⟨⟨hd.length, ?_, ?_⟩, h4⟩, ?_, ⟨fun l hl => h1 l (by simp [hl]), ?_, ?_, ?_⟩⟩
  · have hlt : hd.length < L.length := by omega
    have : (bytesU L)[hd.length]? = some 10 := by rw [hL]; simp
    rw [bytesU, List.getElem?_map, List.getElem?_eq_getElem hlt] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [List.getElem?_eq_getElem hlt]
    have := congrArg UInt8.toBitVec this
    exact congrArg some this
  · omega
  · unfold line; rw [hL]; exact takeWhile_lf hhd _
  · have hd' : bytesU (L.drop (hd.length + 1)) = (bytesU L).drop (hd.length + 1) := by simp [bytesU, List.map_drop]
    rw [hd', hL]
    simp
  · simp; omega
  · simp; omega

theorem enc_cons_length (hd : List UInt8) (rest : List (List UInt8)) :
    (enc (hd :: rest)).length = hd.length + 1 + (enc rest).length := by simp; omega

/-! ## A line's step -/

/-- **A line that is not the stream's first**: its record, renumbered and applied, is the step of the fold. -/
theorem lineStepR_of {room : Room} {p p' : PState} {m : RenMap} {l : List UInt8} {base : BitVec 64}
    {L : List (BitVec 8)} {wi : LImg} {pl : LinePayload} {idx : Option (IdxKey × Nat)}
    (hr : lineRecord l = some (recOf pl idx)) (hat : RecAt base L wi pl idx) (hf : FreeIdx m idx)
    (ha : applyLineMF2 room p (recOf (renPl m pl) (renIdx m idx)) 1 = .ok p') :
    lineStepR (applyLineMF2 room) (p, m) l = .ok (p', after m idx) := by
  unfold lineStepR
  rw [hr]
  dsimp only
  unfold stepR
  dsimp only
  rw [renLine_recOf hat.ne hat.code hf]
  dsimp only
  rw [ha]

/-- A record that may stand first is the header. -/
theorem recOf_header {pl : LinePayload} {idx : Option (IdxKey × Nat)} (h : (recOf pl idx).placed true = true) :
    recOf pl idx = .header := by
  cases pl <;> first | rfl | (cases h)

/-- A record that stands later is not the header. -/
theorem code_ne_header {pl : LinePayload} {idx : Option (IdxKey × Nat)} (h : (recOf pl idx).placed false = true) :
    plCode pl ≠ 23 := by
  cases pl with
  | name r => cases r <;> simp [plCode]
  | level r => cases r <;> simp [plCode]
  | expr r => cases r <;> simp [plCode]
  | decl d => cases d <;> simp [plCode]
  | header => cases h
  | absent => simp [plCode]

/-- **The stream's first line**: the header changes nothing. -/
theorem headStepR_of {room : Room} {p : PState} {m : RenMap} {l : List UInt8} {pl : LinePayload}
    {idx : Option (IdxKey × Nat)} (hr : lineRecord l = some (recOf pl idx))
    (hp : (recOf pl idx).placed true = true) :
    headStepR (applyLineMF2 room) (p, m) l = .ok (p, m) := by
  unfold headStepR
  rw [hr, recOf_header hp]
  rfl

/-! ## The counters -/

theorem CountsAt.start {p : PState} {img : StoreImg2} {ids : IdImg} (h : DenseAt p .start)
    (hok : ConLecheX86.F2.Prove.F1.Apply.ImgOK p img ids) : CountsAt .start ids := by
  obtain ⟨h1, -, -, -⟩ := h
  have e1 : RenMap.start.names.next = p.names.size := by rw [h1]; rfl
  have e2 : RenMap.start.levels.next = p.levels.size := by rw [h1]; rfl
  have e3 : RenMap.start.exprs.next = p.exprs.size := by rw [h1]; rfl
  exact ⟨hok.nm.size.trans e1.symm, hok.lv.size.trans e2.symm, hok.ex.size.trans e3.symm⟩

/-- **The counters after a line's step.** -/
theorem CountsAt.step {room : Room} {p p' : PState} {m : RenMap} {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg}
    {pl : LinePayload} {idx : Option (IdxKey × Nat)} {img img' : StoreImg2} {ids ids' : IdImg}
    (hc : CountsAt m ids) (hat : RecAt base L wi pl idx)
    (hok : ConLecheX86.F2.Prove.F1.Apply.ImgOK p img ids) (hok' : ConLecheX86.F2.Prove.F1.Apply.ImgOK p' img' ids')
    (ha : applyLineMF2 room p (recOf (renPl m pl) (renIdx m idx)) 1 = .ok p') : CountsAt (after m idx) ids' := by
  have s1 := hok.nm.size; have s2 := hok.lv.size; have s3 := hok.ex.size
  have t1 := hok'.nm.size; have t2 := hok'.lv.size; have t3 := hok'.ex.size
  obtain ⟨c1, c2, c3⟩ := hc
  have hcode := hat.code
  have hne := hat.ne
  rcases idx with _ | ⟨_ | _ | _, i⟩
  · cases pl with
    | name r => cases r <;> cases hcode
    | level r => cases r <;> cases hcode
    | expr r => cases r <;> cases hcode
    | header => cases ha
    | absent => exact absurd rfl hne
    | decl d =>
      have hd : p'.names = p.names ∧ p'.levels = p.levels ∧ p'.exprs = p.exprs := by
        change (do
          let dh ← declOfH p (declIds m.names.word m.exprs.word d)
          if room p.decls dh then pure { p with decls := p.decls.push dh } else throw Exit.exhausted) = _ at ha
        obtain ⟨dh, -, ha⟩ := ebind_eq_ok.mp ha
        by_cases hr : room p.decls dh = true
        · rw [ite_eq_left hr] at ha
          cases epure_eq_ok.mp ha
          exact ⟨rfl, rfl, rfl⟩
        · rw [ite_eq_right hr] at ha; cases ha
      obtain ⟨d1, d2, d3⟩ := hd
      exact ⟨by rw [t1, d1, ← s1]; exact c1, by rw [t2, d2, ← s2]; exact c2, by rw [t3, d3, ← s3]; exact c3⟩
  · cases pl with
    | level r => cases r <;> cases hcode
    | expr r => cases r <;> cases hcode
    | decl d => cases d <;> cases hcode
    | header => cases hcode
    | absent => exact absurd rfl hne
    | name r =>
      obtain ⟨-, -, e1, e2, e3⟩ := nameEntry_sizesF2 (show nameEntryMkF2 p m.names.next (nameIds m.names.word r) = .ok p' from ha)
      exact ⟨by rw [t1, e1, ← s1, c1]; rfl, by rw [t2, e2, ← s2]; exact c2, by rw [t3, e3, ← s3]; exact c3⟩
  · cases pl with
    | name r => cases r <;> cases hcode
    | expr r => cases r <;> cases hcode
    | decl d => cases d <;> cases hcode
    | header => cases hcode
    | absent => exact absurd rfl hne
    | level r =>
      obtain ⟨-, -, e1, e2, e3⟩ := levelEntry_sizesF2 (show _ = Except.ok p' from ha)
      exact ⟨by rw [t1, e2, ← s1]; exact c1, by rw [t2, e1, ← s2, c2]; rfl, by rw [t3, e3, ← s3]; exact c3⟩
  · cases pl with
    | name r => cases r <;> cases hcode
    | level r => cases r <;> cases hcode
    | decl d => cases d <;> cases hcode
    | header => cases hcode
    | absent => exact absurd rfl hne
    | expr r =>
      obtain ⟨-, -, e1, e2, e3⟩ := exprEntry_sizesF2 (show _ = Except.ok p' from ha)
      exact ⟨by rw [t1, e2, ← s1]; exact c1, by rw [t2, e3, ← s2]; exact c2, by rw [t3, e1, ← s3, c3]; rfl⟩

end ConLecheX86.F2.Prove.F1.Rn
