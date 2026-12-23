import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer)
open ConLecheX86.Model.Layout (S_PN_N S_PN_NEXT)
open ConLecheX86.Compose.OuterPins.C16 (PinsG DumpCellsR)
open ConLecheX86.F2.Compose.OuterPins.C16 (PinsPure PinsMem)

namespace ConLecheX86.F2.Compose.PinSplitC16

variable {L2 : ConLecheX86.Model.Lim2}

/-- The value `S_PN_N` holds in the pins part: the number of parsed variants of the state's pin state. -/
def pnN (s : St L2) : BitVec 64 := BitVec.ofNat 64 s.pst.parsed.size

/-- The value `S_PN_NEXT` holds in the pins part: the state's pin cursor. -/
def pnNext (s : St L2) : BitVec 64 := BitVec.ofNat 64 s.pst.next

variable [XHost]

/-- The pins part's cells less the two pin-queue words. -/
def restPins (S : BitVec 64) (s : St L2) (o : PinsG) : SepProp :=
  ⌜PinsPure s o⌝ ∗ (((S + 1416#64) ↦₆₄ o.p) ∗ ((S + 1424#64) ↦₆₄ BitVec.ofNat 64 s.pst.buf.size) ∗
    (o.p ↦ᵣ ConLecheX86.Prove.Pins.bitsOf s.pst.buf) ∗ (o.W ↦₆₄* o.recs) ∗ ((o.W + 2097152#64) ↦ₛ o.pb) ∗
    DumpCellsR S o.W o.g)

/-- **The capped outer parts' cells less the two pin-queue words.** -/
def rest (F11 Front : Outer L2) (S B : BitVec 64) (s : St L2)
    (o : (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).O) : SepProp :=
  restPins S s o.1 ∗ (F11.cells S B s o.2.1 ∗ Front.cells S B s o.2.2)

/-- **The split, as an equation**: the cells are the two pin-queue words at the state's values and `rest`. -/
theorem split_eq (F11 Front : Outer L2) (S B : BitVec 64) (s : St L2)
    (o : (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).O) :
    (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s o =
      (((S + BitVec.ofNat 64 S_PN_N) ↦₆₄ pnN s) ∗ ((S + BitVec.ofNat 64 S_PN_NEXT) ↦₆₄ pnNext s) ∗
        rest F11 Front S B s o) := by
  rw [ConLecheX86.F2.Compose.OuterAll.C16.theOuter_cells]
  simp only [ConLecheX86.F2.Compose.OuterPins.C16.cells, PinsMem, ConLecheX86.Prove.Pins.PinWords, rest,
    restPins, pnN, pnNext, S_PN_N, S_PN_NEXT]
  ac_rfl

theorem pinsPure_zero {s s' : St L2} {o : PinsG} (hp : s'.pst = { s.pst with parsed := #[], next := 0 })
    (hpins : s'.pins = s.pins) (hI : ConLecheX86.Link.InlineOK s'.rs.store s'.inl.1 s'.inl.2)
    (h : PinsPure s o) : PinsPure s' o := by
  unfold PinsPure at h ⊢
  obtain ⟨h1, h2, h3, h4, _h5, h6, _h7, h8⟩ := h
  unfold ConLecheX86.Prove.Pins.PinOK at h1
  obtain ⟨a1, _a2, _a3, a4, _a5⟩ := h1
  refine ⟨?_, h2, h3, h4, ?_, ?_, hI, ?_⟩
  · rw [hp]
    unfold ConLecheX86.Prove.Pins.PinOK
    exact ⟨a1, Nat.zero_le _, Nat.zero_le _, a4, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · rw [hp]
    exact ConLecheX86.Link.pnInit_inv s'.rs.store s.pst.buf
  · rw [hpins, hp]
    exact h6
  · unfold ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP at h8 ⊢
    rw [hp]
    exact h8

/-- **The converse at an emptied parse**: the two words at zero and `rest` at `s` give the cells at `s'`, the ghost
unchanged. F11's and the front's cells move from `s` to `s'` by the premises `hF`, `hP` (both parts are opaque). -/
theorem unsplit (F11 Front : Outer L2) {S B : BitVec 64} {s s' : St L2}
    {o : (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).O}
    (hp : s'.pst = { s.pst with parsed := #[], next := 0 }) (hpins : s'.pins = s.pins)
    (hI : ConLecheX86.Link.InlineOK s'.rs.store s'.inl.1 s'.inl.2)
    (hF : F11.cells S B s o.2.1 ⊢ F11.cells S B s' o.2.1)
    (hP : Front.cells S B s o.2.2 ⊢ Front.cells S B s' o.2.2) :
    ((S + BitVec.ofNat 64 S_PN_N) ↦₆₄ 0#64) ∗ ((S + BitVec.ofNat 64 S_PN_NEXT) ↦₆₄ 0#64) ∗
        rest F11 Front S B s o ⊢
      (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s' o := by
  have e0 : pnN s' = 0#64 := by simp [pnN, hp]
  have e1 : pnNext s' = 0#64 := by simp [pnNext, hp]
  have hb : s'.pst.buf = s.pst.buf := by rw [hp]
  rw [split_eq F11 Front S B s' o, e0, e1]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold rest restPins
  refine sepConj_mono ?_ (sepConj_mono hF hP)
  rw [hb]
  intro m hm
  simp only [pure_sepConj] at hm ⊢
  exact ⟨pinsPure_zero hp hpins hI hm.1, hm.2⟩

end ConLecheX86.F2.Compose.PinSplitC16
