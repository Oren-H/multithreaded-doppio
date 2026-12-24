import ConLecheX86.M3k.Grow

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.Link

variable {P env : Env} {fe : EnvV} {s : RState}

theorem PWayOK.up {st : Store} {g : Nat} {bd : Prop} : ∀ {o : Option Way}, PWayOK env st g bd o → PWayOK env st (g + 1) bd o
  | none, _ => trivial
  | some _, h => ⟨Nat.le_succ_of_le h.1, h.2.1, fun _ => Nat.ne_of_lt (Nat.lt_succ_of_le h.1), fun hg => absurd hg (Nat.ne_of_lt (Nat.lt_succ_of_le h.1))⟩

/-- **A record is over**: no kept answer is newer than the new number, and the second home is empty. -/
theorem LOK.riseP (h : LOK P env fe s) : LOK P env fe s.riseP where
  view := h.view
  way0 := h.way0
  way1 := h.way1
  stamps := h.stamps
  boundary := h.boundary
  pairs i w hget := ⟨PWayOK.up (h.pairs i w hget).1, PWayOK.up (h.pairs i w hget).2⟩
  at2 := Nat.le_succ_of_le h.at2
  pairs2 he := absurd he (Nat.ne_of_lt (Nat.lt_succ_of_le h.at2))

/-- Without the second home nothing is claimed of it. -/
theorem MemoSetOK.noHome {st : Store} {eager : Bool} {ms : MemoSet} (h : MemoSetOK P eager env st ms) {f : Handle × Handle → Option Bool} (hf : ∀ k, f k = none) :
    MemoSetOK P eager env st { ms with defeq2 := ⟨f⟩ } where
  slot := h.slot
  defeq := h.defeq
  rounds := h.rounds
  want := h.want
  ways := h.ways
  defeq2 a b r hr := by rw [show (⟨f⟩ : MemoV (Handle × Handle) Bool).get? (a, b) = none from hf (a, b)] at hr; cases hr

theorem KOK.riseP (h : KOK P env fe s) : KOK P env fe s.riseP :=
  { h with
    plain := h.plain.noHome fun _ => Std.HashMap.getElem?_empty
    eagerM := h.eagerM.noHome fun _ => Std.HashMap.getElem?_empty }

theorem KOKB.riseP {b : Bool} (h : KOKB b P env fe s) : KOKB b P env fe s.riseP := ⟨h.flag, h.closed, ⟨KOK.riseP h.up.toKOK, LOK.riseP h.up.lok⟩⟩

end ConLecheX86.Link
