import ConLecheX86.F2.Model2.CopyRenum
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Prove.F1.RenumLines

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Renum
open ConLecheX86.Prove.F1.Lines (splitLines)
open ConLecheX86.Prove.F1.RenumLines (lineStepR headStepR linesR streamR AppSucc linesR_cons streamR_cons
  streamR_records reads_of_lines)

namespace ConLecheX86.F2.Prove.F1.RenumLines

theorem applyLineM_appSucc (room : Room) : AppSucc (applyLineMF2 room) :=
  fun p r _ hn => ConLecheX86.F2.Prove.F1.Lines.applyLineM_succ room p r hn

/-- **One line of a stream without gaps.** -/
theorem lineStepR_of_lineStep {room : Room} {p p' : PState} {m : RenMap} {l : List UInt8} (hm : DenseAt p m)
    (h : Lines.lineStep room p l = .ok p') :
    ∃ m', lineStepR (applyLineMF2 room) (p, m) l = .ok (p', m') ∧ DenseAt p' m' := by
  unfold Lines.lineStep at h
  unfold lineStepR
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact applyLineM_denseF2 room p p' m r 1 hm h

/-- The stream's first line. -/
theorem headStepR_of_headStep {room : Room} {p p' : PState} {m : RenMap} {l : List UInt8} (hm : DenseAt p m)
    (h : Lines.headStep room p l = .ok p') :
    ∃ m', headStepR (applyLineMF2 room) (p, m) l = .ok (p', m') ∧ DenseAt p' m' := by
  unfold Lines.headStep at h
  unfold headStepR
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact applyLineM_denseF2 room p p' m r 0 hm h

/-- **The lines of a stream without gaps.** -/
theorem linesR_of_linesM {room : Room} : ∀ {ls : List (List UInt8)} {p p' : PState} {m : RenMap}, DenseAt p m →
    Lines.linesM room p ls = .ok p' → ∃ m', linesR (applyLineMF2 room) (p, m) ls = .ok (p', m') ∧ DenseAt p' m'
  | [], p, p', m, hm, h => by cases h; exact ⟨m, rfl, hm⟩
  | l :: ls, p, p', m, hm, h => by
    rw [Lines.linesM_cons] at h
    cases h1 : Lines.lineStep room p l with
    | error e => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h
      obtain ⟨m1, h2, hm1⟩ := lineStepR_of_lineStep hm h1
      obtain ⟨m2, h3, hm2⟩ := linesR_of_linesM hm1 h
      exact ⟨m2, by rw [linesR_cons, h2]; exact h3, hm2⟩

/-- **A whole stream without gaps.** -/
theorem streamR_of_streamM {room : Room} {ls : List (List UInt8)} {p p' : PState} {m : RenMap} (hm : DenseAt p m)
    (h : Lines.streamM room p ls = .ok p') :
    ∃ m', streamR (applyLineMF2 room) (p, m) ls = .ok (p', m') ∧ DenseAt p' m' := by
  cases ls with
  | nil => cases h; exact ⟨m, rfl, hm⟩
  | cons l ls =>
    rw [Lines.streamM_cons] at h
    cases h1 : Lines.headStep room p l with
    | error e => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h
      obtain ⟨m1, h2, hm1⟩ := headStepR_of_headStep hm h1
      obtain ⟨m2, h3, hm2⟩ := linesR_of_linesM hm1 h
      exact ⟨m2, by rw [streamR_cons, h2]; exact h3, hm2⟩

/-- **The start of every stream is dense.** -/
theorem denseAt_start {st : Store} {p : PState} (h : startMF2 st = .ok p) : DenseAt p .start := by
  unfold startMF2 at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, Nat.zero_le _⟩

/-- **The renumbering parse over the buffer's lines is the parse with the renumbering reader.** -/
theorem parseStream_of_streamR {room : Room} {st : Store} {p p' : PState} {m' : RenMap} {b : ByteArray}
    (hb : b.size < USize.size) (h0 : startMF2 st = .ok p)
    (h1 : streamR (applyLineMF2 room) (p, .start) (splitLines b.data.toList) = .ok (p', m')) :
    parseStreamF2 rdRen room st b = .ok (p'.st, p'.decls) := by
  obtain ⟨rs, h2, h3⟩ := streamR_records (applyLineM_appSucc room) h1
  exact parseStream_of_foldRF2 hb h0 (reads_of_lines hb 0 rs (Nat.zero_le _) h2) h3

/-- A parse without a renumbering that succeeds is also the parse with the renumbering reader. -/
theorem parseStream_ren_of_streamM {room : Room} {st : Store} {p p' : PState} {b : ByteArray}
    (hb : b.size < USize.size) (h0 : startMF2 st = .ok p)
    (h1 : Lines.streamM room p (splitLines b.data.toList) = .ok p') :
    parseStreamF2 rdRen room st b = .ok (p'.st, p'.decls) := by
  obtain ⟨m', h2, -⟩ := streamR_of_streamM (denseAt_start h0) h1
  exact parseStream_of_streamR hb h0 h2

/-- **Then con-leche parses the buffer itself**, and the records decode to con-leche's declarations, in order. -/
theorem parse_link_of_streamR {room : Room} {st : Store} {p p' : PState} {m' : RenMap} {b : ByteArray}
    (hwf : st.WF) (hb : b.size < USize.size) (h0 : startMF2 st = .ok p)
    (h1 : streamR (applyLineMF2 room) (p, .start) (splitLines b.data.toList) = .ok (p', m')) :
    p'.st.WF ∧ st ≤ p'.st ∧
      ∃ r, Frontend.parseChunks [b] = .ok r ∧ p'.decls.toList.mapM p'.st.decD = some r.decls.toList :=
  parseStream_link_renF2 hwf (parseStream_of_streamR hb h0 h1)

end ConLecheX86.F2.Prove.F1.RenumLines
