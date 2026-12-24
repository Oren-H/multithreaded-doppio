import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmCuts

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The place of a text in a table of 1,024 places: `imulq` by the multiplier and `shrq $54`. -/
theorem slot10_toNat (w : BitVec 64) : ((cMul * w) >>> 54).toNat = slot 10 w := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

/-- The address of place `i` of a table of `b`-byte places at the offset `o`. -/
theorem tab_adr {S r : BitVec 64} {i : Nat} (hr : r.toNat = i) (b o : Nat) (h : b * i + o < 2 ^ 64) (hb : b < 2 ^ 64) :
    S + r * BitVec.ofNat 64 b + BitVec.ofNat 64 o = S + BitVec.ofNat 64 (b * i + o) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h2 : i * b = b * i := Nat.mul_comm _ _
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr, Nat.mod_eq_of_lt hb]
  rw [h2, Nat.mod_eq_of_lt (by omega : b * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]

/-- The same address from the start of the list. -/
theorem tab_place {S r : BitVec 64} {i : Nat} (hr : r.toNat = i) (b o o' n : Nat) (h : b * i + o < 2 ^ 64) (hb : b < 2 ^ 64)
    (hn : b * i + o = o' + n) : S + r * BitVec.ofNat 64 b + BitVec.ofNat 64 o = S + BitVec.ofNat 64 o' + BitVec.ofNat 64 n := by
  rw [tab_adr hr b o h hb, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hn]

/-- A load of place `j` of a list of words of 64 bits. -/
theorem rd64_place {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (he : ea = a + BitVec.ofNat 64 (8 * j)) (hj : j < ws.length) : X86WP.MemRd (SepProp.Satisfies P) ea .W64 (ws.getD j 0#64) := by
  have := MemRd.of_words64_word (o := 0) (w := .W64) h (by decide) hj
  rw [he]
  simpa [Width.bits] using this

/-- A load of place `j` of a list of words of 32 bits. -/
theorem rd32_place {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 32)} {j : Nat} (h : P ⊢ (X86WP.Heap.pointsToWords32 a ws) ∗ F)
    (he : ea = a + BitVec.ofNat 64 (4 * j)) (hj : j < ws.length) (h64 : 4 * j < 2 ^ 64) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (ws.getD j 0#32) := by
  have hk : (ea - a).toNat = 4 * j := by rw [he, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  have := MemRd.of_words32_in h hk (by omega) (by omega : 4 * j / 4 < ws.length)
  rwa [show 4 * j / 4 = j by omega] at this

/-- A store into place `j` of a list of words of 64 bits. -/
theorem wr64_place {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (he : ea = a + BitVec.ofNat 64 (8 * j)) (hj : j < ws.length) :
    X86WP.MemWr (SepProp.Satisfies P) ea .W64 v (SepProp.Satisfies ((a ↦₆₄* ws.set j v) ∗ F)) := by
  rw [he]; exact MemWr.of_words64_word64 h hj

/-- A store into place `j` of a list of words of 32 bits. -/
theorem wr32_place {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 32)} {j : Nat} {v : BitVec 32}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a ws) ∗ F) (he : ea = a + BitVec.ofNat 64 (4 * j)) (hj : j < ws.length) (h64 : 4 * j < 2 ^ 64) :
    X86WP.MemWr (SepProp.Satisfies P) ea .W32 v (SepProp.Satisfies ((X86WP.Heap.pointsToWords32 a (ws.set j v)) ∗ F)) := by
  have hk : (ea - a).toNat = 4 * j := by rw [he, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  have := MemWr.of_words32_in (v := v) h hk (by omega) (by omega : 4 * j / 4 < ws.length)
  rwa [show 4 * j / 4 = j by omega] at this

/-- A store the proof states itself, given to the stepper. -/
theorem wpS_wr2 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop} (hw : MemWr (Satisfies P) a w v M)
    (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

/-- The text `w` put into the table of name ids at its place, with its handle and its length. -/
abbrev Rd.putNam (g : Rd) (w : BitVec 64) (v n : BitVec 32) : Rd :=
  { g with km := g.km.set (slot 10 w) w, vm := (g.vm.set (2 * slot 10 w) v).set (2 * slot 10 w + 1) n }

/-- A load the proof states itself, given to the stepper. -/
theorem wpS_rd2 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : X86WP.MemRd (Satisfies P) a w v)
    (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

variable {V : ConLecheX86.Prove.Store.Tables2} {W : ConLecheX86.F2.Prove.F1.PsView.RestView} [XHost]

/-- Inside a name line with another table of name ids. -/
theorem NmIn.tab {LG : ConLecheX86.Model.Parse.PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : ConLecheX86.Model.Parse.Room} {dc : Nat}
    {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : ConLecheX86.Model.Parse.PState} {q : ConLecheX86.F2.Prove.F1.PsView.PImg V (withTab W)} {g : Rd}
    {r10 : BitVec 64} {sI : List UInt8} {s : MachineData} (h : NmIn LG room dc x t j p q g r10 sI s) (hl : g.lim ≠ 0#64)
    {km : List (BitVec 64)} {vm : List (BitVec 32)} (ht : Tab (NumGood p.names.size (nmAt q.ids)) 10 km vm) :
    NmIn LG room dc x t j p q { g with km := km, vm := vm } r10 sI s := by
  have e : gNorm { g with km := km, vm := vm } = { gNorm g with km := km, vm := vm } := by
    unfold gNorm; split <;> rfl
  have el : (gNorm g).lim = g.lim := by unfold gNorm; split <;> rfl
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩, hb, hr, hP⟩, k2, k3, k4, k5, k6⟩ := h
  refine ⟨?_, k2, k3, k4, k5, k6⟩
  rw [e]
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, ht, h20.lst, h20.lim, fun h0 => absurd (el.symm.trans h0) hl⟩⟩, hb, hr, hP⟩

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
