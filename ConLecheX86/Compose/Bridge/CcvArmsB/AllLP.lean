import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.PinsB.Forms
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F9.LpRO
import ConLecheX86.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpCall
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F9.LpMark
import ConLecheX86.Prove.F9.LpLift
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Compose.Views
import X86WP.Heap.LendContract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt u32At lpsWords)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Pin (halves halves_length words64_halves lends_words32 halves_getD)
open ConLecheX86.Prove.Walk (aWords StampsLe LiveFrom)
open ConLecheX86.Model.Layout (C_STACK_SLACK)

namespace ConLecheX86.Compose.Bridge.CcvArmsB.AllLP

/-! ## 1. BLOCK's slice and its u32 halves -/

/-- The list's u32 cells inside the slice: the first `n + 1` halves (the count, then the `n` names). -/
def pvOf (sl : List (BitVec 64)) (n : Nat) : List (BitVec 32) := (halves sl).take (n + 1)

/-- The halves of the slice after the list (0 or 1 of them). -/
def tailOf (sl : List (BitVec 64)) (n : Nat) : List (BitVec 32) := (halves sl).drop (n + 1)

theorem pvOf_length {sl : List (BitVec 64)} {n : Nat} (h : n + 1 ≤ 2 * sl.length) : (pvOf sl n).length = n + 1 := by
  unfold pvOf
  rw [List.length_take, halves_length]
  omega

theorem pvOf_getD {sl : List (BitVec 64)} {n i : Nat} (hi : i < n + 1) :
    ((pvOf sl n).getD i 0#32).toNat = u32At sl 0 i := by
  have e := halves_getD sl 0 i
  rw [Nat.mul_zero, Nat.zero_add] at e
  rw [← e]
  unfold pvOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

/-- A word of the slice is the word of the whole list. -/
theorem getD_slice (ws : List (BitVec 64)) (l k j : Nat) (hj : j < k) :
    ((ws.drop l).take k).getD j 0#64 = ws.getD (l + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

/-- A u32 of the slice is the u32 of BLOCK at the list's word. -/
theorem u32At_slice (ws : List (BitVec 64)) (j K i : Nat) (hi : i / 2 < K) :
    u32At ((ws.drop j).take K) 0 i = u32At ws j i := by
  unfold u32At
  rw [Nat.zero_add, getD_slice ws j K (i / 2) hi]

/-- **The names of the lent halves are the list's handles.** -/
theorem names_pv {sl : List (BitVec 64)} {lps : List Handle} (hlen : lps.length + 1 ≤ 2 * sl.length)
    (h : ∀ i (hi : i < lps.length), u32At sl 0 (i + 1) = lps[i]) :
    ConLecheX86.Prove.F9.Lp.names (pvOf sl lps.length) = lps := by
  have hpl := pvOf_length (n := lps.length) hlen
  unfold ConLecheX86.Prove.F9.Lp.names
  apply List.ext_getElem
  · rw [List.length_map, List.length_drop, hpl]; omega
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_drop]
    have hi1 : 1 + i < (pvOf sl lps.length).length := by rw [hpl]; omega
    have e := pvOf_getD (sl := sl) (n := lps.length) (i := 1 + i) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at e
    rw [e, Nat.add_comm 1 i]
    exact h i h2

/-- The lent halves are a counted list (`PsOK`): the count half is `n`. -/
theorem psOK_pv {sl : List (BitVec 64)} {n : Nat} (hlen : n + 1 ≤ 2 * sl.length) (h0 : u32At sl 0 0 = n) :
    ConLecheX86.Prove.F9.Lp.PsOK (pvOf sl n) := by
  have hpl := pvOf_length (n := n) hlen
  refine ⟨by rw [hpl]; omega, ?_⟩
  rw [pvOf_getD (sl := sl) (n := n) (i := 0) (by omega), h0, hpl]

/-- **The slice is the lent halves and the trailing ones.** -/
theorem slice_split (a : BitVec 64) (sl : List (BitVec 64)) (n : Nat) (h : n + 1 ≤ 2 * sl.length) :
    (a ↦₆₄* sl) = ((a ↦₃₂* pvOf sl n) ∗ ((a + BitVec.ofNat 64 (4 * (n + 1))) ↦₃₂* tailOf sl n)) := by
  have e := WordList.words32_append a (pvOf sl n) (tailOf sl n)
  rw [pvOf_length h] at e
  rw [words64_halves, ← e]
  unfold pvOf tailOf
  rw [List.take_append_drop]

/-- A word list split at word `l` and again `k` words further. -/
theorem words3 (a : BitVec 64) (ws : List (BitVec 64)) (l k : Nat) (hl : l ≤ ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take l) ∗ ((a + BitVec.ofNat 64 (8 * l)) ↦₆₄* (ws.drop l).take k) ∗
      ((a + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * ((ws.drop l).take k).length)) ↦₆₄* (ws.drop l).drop k) := by
  have e1 : (ws.take l).length = l := by rw [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop l ws, ← List.take_append_drop k (ws.drop l)]
  rw [WordList.words_append, WordList.words_append, e1]

/-- DECL / BLOCK without the slice of BLOCK from word `l`, `k` words long. -/
def declRest (S : BitVec 64) (d : DeclImg) (l k : Nat) : SepProp :=
  ((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
    ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
    ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (d.db ↦₆₄* d.dw) ∗ (d.bb ↦₆₄* d.bw.take l) ∗
    ((d.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * ((d.bw.drop l).take k).length)) ↦₆₄*
      (d.bw.drop l).drop k)

theorem declCells_split (S : BitVec 64) (d : DeclImg) (l k : Nat) (hl : l ≤ d.bw.length) :
    DeclCells S d = (((d.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄* (d.bw.drop l).take k) ∗ declRest S d l k) := by
  simp only [DeclCells, declRest]
  rw [words3 d.bb d.bw l k hl]
  ac_rfl

/-! ## 2. The answer -/

theorem resZ_of_toNat {s : MachineData} {b : Bool} (h : s.regs.rax.toBitVec.toNat = b.toNat) :
    (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true := by
  have e : s.regs.rax.toBitVec = (if b then 1#64 else 0#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [h]
    cases b <;> simp
  rw [e]
  cases b <;> decide

end ConLecheX86.Compose.Bridge.CcvArmsB.AllLP
