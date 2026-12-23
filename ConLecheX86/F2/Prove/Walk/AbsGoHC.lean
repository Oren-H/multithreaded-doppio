import ConLecheX86.F2.Prove.Walk.AbsGoC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-- **The text's cutoff** at depth `d`: from `d = 8` the node's F_FVR bit (bit 11) clear, below it the F_FVAR bit
clear (`fvCut`). -/
def absTCut (st : Store) (d : Nat) (h : Handle) : Bool := if 8 ≤ d then !fvrOf st h else fvCut st h

/-- The model cuts wherever the text cuts. -/
theorem absCut_of_absTCut {st : Store} {d : Nat} {h : Handle} (hc : absTCut st d h = true) :
    absCut st d h = true := by
  unfold absTCut at hc
  by_cases h8 : 8 ≤ d
  · rw [ite_eq_left h8] at hc
    simp only [absCut, hc, decide_eq_true h8, Bool.and_self, Bool.or_true]
  · rw [ite_eq_right h8] at hc
    simp only [absCut, hc, Bool.true_or]

/-- Below `d = 8` the text's cut is `fvCut`. -/
theorem absTCut_lt {st : Store} {d : Nat} {h : Handle} (h8 : d < 8) : absTCut st d h = fvCut st h := by
  unfold absTCut; rw [ite_eq_right (by omega)]

/-- From `d = 8` the text's cut is the F_FVR bit clear. -/
theorem absTCut_ge {st : Store} {d : Nat} {h : Handle} (h8 : 8 ≤ d) : absTCut st d h = !fvrOf st h := by
  unfold absTCut; rw [ite_eq_left h8]

/-- **The entry clause of `abs_goh`**: the text's cut, or a depth below `8`. -/
def absHCut (st : Store) (d : Nat) (h : Handle) : Bool := absTCut st d h || !decide (8 ≤ d)

theorem absHCut_8 {st : Store} {d : Nat} {h : Handle} (hc : absHCut st d h = false) : 8 ≤ d := by
  unfold absHCut at hc
  simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
  exact hc.2

theorem absHCut_t {st : Store} {d : Nat} {h : Handle} (hc : absHCut st d h = false) : absTCut st d h = false := by
  unfold absHCut at hc
  simp only [Bool.or_eq_false_iff] at hc
  exact hc.1

theorem absHCut_false {st : Store} {d : Nat} {h : Handle} (hc : absTCut st d h = false) (h8 : 8 ≤ d) :
    absHCut st d h = false := by
  unfold absHCut
  simp only [hc, decide_eq_true h8, Bool.not_true, Bool.or_self]

variable [XHost]

/-- **The contract of `abs_goh`** at the reservation `dd`, the makers' reservation `m`: `absGoC` with the entry
clause `absHCut`. -/
def absGoHC (V : Tables2) (m dd : Nat) : Contract (AbsArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.d + x.k * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ x.k < 2 ^ 32 ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < absLim ∧ absHCut x.st x.d t.regs.rdi.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (AbsP x.d x.k x.st) absWalkKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜awrE x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (AbsP x.d x.k st') absWalkKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords)

end ConLecheX86.F2.Prove.Walk
