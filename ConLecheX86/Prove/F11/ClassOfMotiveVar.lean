import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.M4b.ClassRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.ClassOfMotiveVar

open ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Code.IbClassReadMinor (code code_eq_text)

/-! ## The contract -/

/-- The ghost values of a call: the motive positions' address and u32 cells. -/
structure Args where
  m : BitVec 64
  ms : List (BitVec 32)

/-- The caller-saved registers `ib_class_of_motive_var` does not write (it writes `rax r10 r11` and the flags). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
  s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

/-- The answer register for an `Option Nat`: the ordinal, or all ones (`-1`). -/
def optReg : Option Nat → BitVec 64
  | some c => BitVec.ofNat 64 c
  | none => BitVec.allOnes 64

/-- The motive positions as numbers. -/
abbrev posOf (ms : List (BitVec 32)) : List Nat := ms.map BitVec.toNat

/-- **The contract of `ib_class_of_motive_var`** (System V: `rdi` nP, `rsi` motPos, `rdx` nmot as a 64-bit count,
`rcx` p; all 64-bit values). The list is lent read-only. -/
def comvC [XHost] : Contract Args where
  pre x _ := x.m ↦₃₂ᵣ* x.ms
  args x t := t.regs.rsi.toBitVec = x.m ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 x.ms.length ∧
    x.ms.length < 2 ^ 60
  post x _ _ := x.m ↦₃₂ᵣ* x.ms
  res x t s := s.regs.rax.toBitVec =
      optReg (classOfMotiveVar t.regs.rdi.toBitVec.toNat (posOf x.ms) t.regs.rcx.toBitVec.toNat) ∧
    Untouched t s
  acc x _ := X86WP.RdOK x.m (4 * x.ms.length)

/-! ## The model's answer -/

theorem findIdx_some {l : List Nat} {v c : Nat} (hc : c < l.length) (heq : l[c] = v)
    (hne : ∀ j (hj : j < c), l[j]'(by omega) ≠ v) : l.findIdx? (· == v) = some c := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hc, by simpa using heq, fun j hj => by simpa using hne j hj⟩

theorem findIdx_none {l : List Nat} {v : Nat} (hne : ∀ j (hj : j < l.length), l[j] ≠ v) :
    l.findIdx? (· == v) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simpa using hne j hj

theorem posOf_getElem {ms : List (BitVec 32)} {j : Nat} (hj : j < ms.length) :
    (posOf ms)[j]'(by simpa using hj) = (ms.getD j 0#32).toNat := by
  simp [posOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-! ## The cut table -/

inductive Cut | entry | loop

variable [XHost]

/-- What holds at the loop head besides the counter `rax`. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rsi.toBitVec = x.m ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 x.ms.length ∧ x.ms.length < 2 ^ 60 ∧
  t.regs.rdi.toBitVec.toNat ≤ t.regs.rcx.toBitVec.toNat ∧
  s.regs.r11.toBitVec.toNat = t.regs.rcx.toBitVec.toNat - t.regs.rdi.toBitVec.toNat ∧
  X86WP.RdOK s.regs.rsi.toBitVec (4 * x.ms.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_class_of_motive_var" | .loop => "ib_class_of_motive_var__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ comvC.args x s ∧ comvC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ s.regs.rax.toBitVec.toNat ≤ x.ms.length ∧
        ∀ j (hj : j < s.regs.rax.toBitVec.toNat), (x.ms.getD j 0#32).toNat ≠
          t.regs.rcx.toBitVec.toNat - t.regs.rdi.toBitVec.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (comvC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((s.regs.rsi.toBitVec ↦₃₂ᵣ* x.ms) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.ms.length - s.regs.rax.toBitVec.toNat

/-- A return of `ib_class_of_motive_var`. -/
theorem comv_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec =
      optReg (classOfMotiveVar t.regs.rdi.toBitVec.toNat (posOf x.ms) t.regs.rcx.toBitVec.toNat))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((x.m ↦₃₂ᵣ* x.ms) ∗ R)) :
    comvC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [comvC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

end ConLecheX86.Prove.F11.ClassOfMotiveVar
