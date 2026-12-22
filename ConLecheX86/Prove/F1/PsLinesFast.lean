import ConLecheX86.Prove.F1.PsLinesNext

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView

namespace ConLecheX86.Prove.F1.PsLines

variable [XHost]

/-! ## Windows -/

/-- The bytes `Z` hold `c` at `o`. -/
def Win (Z : List UInt8) (o : Nat) (c : List UInt8) : Prop := (Z.drop o).take c.length = c

/-- A load of `n = w.bytes` bytes at `o` that equals the word of `c`: the window. -/
theorem win_cmp {L : List (BitVec 8)} {o n : Nat} {w : Width} {c : List UInt8} {v : w.type}
    (hl : o + n ≤ L.length) (hn : n = w.bytes) (hc : c.length = n)
    (h : wordOfBytes w ((L.drop o).take n) = v) (hv : wordOfBytes w (c.map UInt8.toBitVec) = v) :
    Win (bytesU L) o c := by
  unfold Win
  have hb : ((L.drop o).take n).length = w.bytes := by
    rw [List.length_take, List.length_drop]; omega
  have e := wob_eq hb (hc.trans hn) (h.trans hv.symm)
  rw [bytesU_take, bytesU_drop] at e
  rw [hc]; exact e

theorem win_app {Z : List UInt8} {o : Nat} {c d : List UInt8} (h1 : Win Z o c) (h2 : Win Z (o + c.length) d) :
    Win Z o (c ++ d) := by
  unfold Win at *
  rw [List.length_append, List.take_add, h1, List.drop_drop, h2]

/-- A part of a window. -/
theorem win_sub {Z : List UInt8} {o : Nat} {c : List UInt8} (h : Win Z o c) (i : Nat) (d : List UInt8)
    (hd : (c.drop i).take d.length = d) (hi : i + d.length ≤ c.length) : Win Z (o + i) d := by
  unfold Win at *
  have e : (Z.drop (o + i)).take d.length = (c.drop i).take d.length := by
    rw [← h, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [e, hd]

/-- The bytes of a part of the lend: a window by definition. -/
theorem win_lend {L : List (BitVec 8)} {o n : Nat} (hn : n ≤ (L.drop o).length) :
    Win (bytesU L) o (bytesU ((L.drop o).take n)) := by
  unfold Win
  have hl : (bytesU ((L.drop o).take n)).length = n := by
    rw [bytesU_length, List.length_take]; omega
  rw [hl, bytesU_take, bytesU_drop]

theorem bytesU_take_length {L : List (BitVec 8)} {n : Nat} (hn : n ≤ L.length) :
    (bytesU (L.take n)).length = n := by
  simp [bytesU]; omega

/-- A window without LF at the cursor lies inside line `k`. -/
theorem win_prefix {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) {P : List UInt8} (hP : 10 ∉ P) (h : Win (bytesU L) (off ls k) P) :
    P.length ≤ ls[k].length := by
  unfold Win at h
  rw [← bytesU_drop] at h
  exact prefix_le hLA hk hP h

/-- A window without LF followed by a LF at the cursor is line `k`. -/
theorem win_line {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) {P : List UInt8} (hP : 10 ∉ P) (h : Win (bytesU L) (off ls k) (P ++ [10])) :
    ls[k] = P := by
  unfold Win at h
  rw [← bytesU_drop, List.length_append, List.length_singleton] at h
  exact canon_line hLA hk hP h

theorem nlf_bytesU {L : List (BitVec 8)} (h : 0x0A#8 ∉ L) : (10 : UInt8) ∉ bytesU L := by
  unfold bytesU
  intro hm
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
  apply h
  have e : x = 0x0A#8 := by
    have := congrArg UInt8.toBitVec he
    simpa using this
  rw [← e]; exact hx

/-! ## A number inside line `k` -/

/-- The digits `pf_nat` read at `J` bytes into line `k` (no LF among them) end inside the line. -/
theorem nat_in_line {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k J n : Nat}
    (hk : k < ls.length) (hJ : J ≤ ls[k].length) (hn : n ≤ (L.drop (off ls k + J)).length)
    (hno : 0x0A#8 ∉ (L.drop (off ls k + J)).take n) : J + n ≤ ls[k].length := by
  have hlt := off_lt hk
  have ⟨hnl, _, hE, hL⟩ := hLA
  simp only [List.length_drop] at hn
  have hd := drop_off hLA hk
  have hsplit := take_drop_add L (off ls k) J n
  have hA : (10 : UInt8) ∉ bytesU ((L.drop (off ls k)).take J) := by
    rw [bytesU_take]
    have e : (bytesU (L.drop (off ls k))).take J = ls[k].take J := by
      have e1 : ((bytesU (L.drop (off ls k))).take (ls[k].length + 1)).take J = (ls[k] ++ [10]).take J := by
        rw [hd]
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_append_of_le_length hJ] at e1
      exact e1
    rw [e]
    intro hm
    exact hnl _ (List.getElem_mem hk) (List.mem_of_mem_take hm)
  have hB : (10 : UInt8) ∉ bytesU ((L.drop (off ls k + J)).take n) := nlf_bytesU hno
  have hP : (10 : UInt8) ∉ bytesU ((L.drop (off ls k)).take (J + n)) := by
    rw [hsplit]; intro hm
    rcases List.mem_append.mp hm with h1 | h1
    · exact hA h1
    · exact hB h1
  have hlen : (bytesU ((L.drop (off ls k)).take (J + n))).length = J + n := by
    simp [bytesU]; omega
  have := prefix_le hLA hk hP (by rw [hlen, bytesU_take])
  rw [hlen] at this
  exact this

/-! ## Read access of a part of the lines -/

theorem rd_sub {base : BitVec 64} {L : List (BitVec 8)} (hr : X86WP.RdOK base L.length) {o : Nat}
    (ho : o ≤ L.length) (hlt : L.length < 2 ^ 64) :
    X86WP.RdOK (base + BitVec.ofNat 64 o) (L.drop o).length := by
  rw [List.length_drop]
  exact hr.sub o (L.length - o) (by omega)

theorem rd_at_off {base : BitVec 64} {N : Nat} (hr : X86WP.RdOK base N) {o n : Nat} (ho : o + n ≤ N)
    (hlt : N < 2 ^ 64) {a : BitVec 64} (ha : a = base + BitVec.ofNat 64 o) : X86WP.RdOK a n := by
  subst ha
  exact hr.sub o n ho

/-! ## Opening an applier's post -/

omit [XHost] in
theorem sat_open4 {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (C a b c d ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

theorem wpS_open4 {α β γ δ : Type} {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS pr Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS pr Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

/-! ## The loop's facts after a call -/

/-! ## A load inside the memory assertion of a WP goal -/

/-- A load from read-only bytes inside the memory assertion of a WP goal (the assertion read from the goal). -/
theorem wpS_rd {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

end ConLecheX86.Prove.F1.PsLines
