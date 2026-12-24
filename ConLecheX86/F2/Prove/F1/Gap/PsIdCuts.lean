import ConLecheX86.F2.Prove.F1.Gap.FarOK
import ConLecheX86.Hand.Prove.F1.PsIdRead
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Prove.F1.Swar (IsD val)
open ConLecheX86.Prove.F1.Apply (IdImg)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots)
open ConLecheX86.Hand.Prove.F1.PsId (code Digits)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

/-- The kind's word at the call: the kind, 256 more for the line's own number. -/
def kindWord (y : IdA) : Nat := y.κ + if y.own then 256 else 0

/-- **What the result says**, with the mark, the list and the far numbers at the return. -/
def Good (y : IdA) (g' : Bool) (F' : FarImg) (fs' : Fars) (p : Nat) : Prop :=
  FarOK y.m y.r y.ids g' y.cs F' fs' ∧ F'.base = y.F.base ∧ F'.ws.length = y.F.ws.length ∧ (y.g = true → g' = true) ∧
    Stands (renAt y.m y.κ) (renAt y.r y.κ) (numOf y.a.L) p ∧ (y.own = false → g' = y.g ∧ F' = y.F ∧ fs' = y.fs) ∧
    (y.own = true → Own (farAt fs' y.κ) (numOf y.a.L) p ∨ y.ids.cap ≤ p)

/-- The list behind the first gap, as this call has it: an operand found it so. -/
structure Cur (y : IdA) (F : FarImg) (fs : Fars) : Prop where
  ok : FarOK y.m y.r y.ids true y.cs F fs
  base : F.base = y.F.base
  len : F.ws.length = y.F.ws.length
  op : y.own = false → y.g = true ∧ F = y.F ∧ fs = y.fs

/-- What every point keeps: the call's facts, the callee-saved registers, the number read. -/
structure Base (y : IdA) (t s : MachineData) (n : Nat) : Prop where
  args : psIdC.args y t.noMem
  acc : psIdC.acc y t.noMem
  stk : StackOK 40 t
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s
  rsi : s.regs.rsi = t.regs.rsi
  rdi : s.regs.rdi = t.regs.rdi
  rdx : s.regs.rdx.toBitVec = y.a.p + BitVec.ofNat 64 n
  le : n ≤ y.a.L.length
  nolf : 0x0A#8 ∉ y.a.L.take n
  parse : ConLeche.Json.parseNumber (line y.a.L) = some ((numOf y.a.L : Int), (line y.a.L).drop n)

/-- The four registers that the far way pushes. -/
def Regs4 (t s : MachineData) : Prop := s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The number and its value in `rax`: of at most 19 digits, or a longer one with its digits. -/
def Key (y : IdA) (s : MachineData) (lng : Bool) (n : Nat) : Prop :=
  if lng then 19 < n ∧ Digits y.a n ∧ numOf y.a.L = val y.a.L n else numOf y.a.L < 10 ^ 19 ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (numOf y.a.L)

/-- The contract's cells. -/
def Core (y : IdA) (S : BitVec 64) (g : Bool) (F : FarImg) : SepProp := (y.a.p ↦ᵣ y.a.L) ∗ chunkCells y.cs ∗ GCells S y.ids g ∗ FarCells S F

/-- The memory while nothing is on the stack. -/
def M1 (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Bool) (F : FarImg) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 40 ∗ Core y t.regs.r14.toBitVec g F ∗ R

/-- The memory with the four registers on the stack. -/
def M2 (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Bool) (F : FarImg) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.r8.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r9.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r10.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r11.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ Core y t.regs.r14.toBitVec g F ∗ R

/-- What stands beside the line while the number is read. -/
def Rest (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 40 ∗ (chunkCells y.cs ∗ GCells t.regs.r14.toBitVec y.ids y.g ∗ FarCells t.regs.r14.toBitVec y.F) ∗ R

/-- The words of the look: the entry's low half in `r9`. -/
def lowWord (y : IdA) (lng : Bool) (n : Nat) : Nat := if lng then y.κ + 4 + 8 * n else y.κ

/-- The key's slot `d` steps from its home. -/
noncomputable def slotOf (y : IdA) (F : FarImg) (d : Nat) : Nat := slotAt hm (F.ws.length / 2) (y.κ, numOf y.a.L) d

inductive Cut
  | few (n : Nat)
  | many (n : Nat)
  | far (lng : Bool) (n : Nat)
  | inn (lng : Bool) (n : Nat) (F : FarImg) (fs : Fars)
  | look (n : Nat) (F : FarImg) (fs : Fars) (d : Nat)
  | hash (n : Nat) (F : FarImg) (fs : Fars) (i : Nat)
  | llook (n : Nat) (F : FarImg) (fs : Fars) (d : Nat)
  | bytes (n : Nat) (F : FarImg) (fs : Fars) (d j : Nat)
  | none (lng : Bool) (n : Nat) (F : FarImg) (fs : Fars) (d : Nat)
  | out (n : Nat) (F : FarImg) (fs : Fars) (p : Nat)

/-- The far way's points: 32 bytes of stack, the kind's word in `r8`. -/
def FarPt (y : IdA) (t s : MachineData) (n : Nat) (F : FarImg) (fs : Fars) : Prop :=
  Base y t s n ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 32#64 ∧ Cur y F fs

/-- The words of the walk: the kind's word, the entry's low half. -/
def Walk (y : IdA) (s : MachineData) (lng : Bool) (n : Nat) : Prop :=
  s.regs.r8.toBitVec = BitVec.ofNat 64 (kindWord y + if lng then 8 else 0) ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (lowWord y lng n) ∧
    lowWord y lng n < 2 ^ 32

/-! ## The stack -/

/-- The 40 bytes below the return cell: the four registers' cells, and 8 bytes. -/
theorem stk_split (T : BitVec 64) : memRegion (T - 40#64) 40 =
    memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗ memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 := by
  have h1 := memRegion_split (T - 40#64) 32 8 (by decide)
  have h2 := memRegion_split (T - 40#64) 24 8 (by decide)
  have h3 := memRegion_split (T - 40#64) 16 8 (by decide)
  have h4 := memRegion_split (T - 40#64) 8 8 (by decide)
  rw [show T - 40#64 + BitVec.ofNat 64 32 = T - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show T - 40#64 + BitVec.ofNat 64 24 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show T - 40#64 + BitVec.ofNat 64 16 = T - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h3
  rw [show T - 40#64 + BitVec.ofNat 64 8 = T - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h4
  refine h1.trans ?_
  show memRegion (T - 40#64) (24 + 8) ∗ _ = _
  rw [h2]
  show (memRegion (T - 40#64) (16 + 8) ∗ _) ∗ _ = _
  rw [h3]
  show ((memRegion (T - 40#64) (8 + 8) ∗ _) ∗ _) ∗ _ = _
  rw [h4]
  ac_rfl

/-- The memory at the reading's end. -/
theorem mem_M1 {y : IdA} {R : SepProp} {ra : Int64} {t : MachineData} : ConLecheX86.Hand.Prove.F1.PsId.Mem y.a (Rest y R ra t) = M1 y R ra t y.g y.F := by
  unfold ConLecheX86.Hand.Prove.F1.PsId.Mem Rest M1 Core
  ac_rfl

/-! ## The two ways out -/

/-- **A return**, with the result. -/
theorem back {y : IdA} {R : SepProp} {ra : Int64} {t st : MachineData} {n p : Nat} {g' : Bool} {F' : FarImg} {fs' : Fars} (B : Base y t st n)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hr : Regs4 t st) (hp : st.regs.rax.toBitVec.toNat = p) (hg : Good y g' F' fs' p)
    (hm : st.dmem ⊨ M1 y R ra t g' F') : psIdC.Outcome 40 y R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, B.df, B.saved, ?_⟩, B.kept, ⟨⟨n, B.rdx, B.le, B.nolf, B.parse⟩, B.rsi, B.rdi, hr⟩⟩
  apply sysv_ret_mem (by lia)
  subst hp
  refine Satisfies.mono ?_ hm
  unfold M1 Core
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))
  exact Entails.sepExists_right y.ids (Entails.sepExists_right g' (Entails.sepExists_right F' (Entails.sepExists_right fs' (SepProp.pure_intro ⟨Or.inl rfl, hg⟩))))

/-- **A give-up.** -/
theorem gone {y : IdA} {R A : SepProp} {ra a : Int64} {t st : MachineData} (ha : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hk : Kept t st) (hm : st.dmem ⊨ A ∗ R) : psIdC.Outcome 40 y R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hk⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm⟩

/-! ## The cut table -/

/-- The kind's word at a point, and 8 more for a long number. -/
def KindAt (y : IdA) (s : MachineData) (lng : Bool) : Prop := s.regs.rcx.toBitVec = BitVec.ofNat 64 (kindWord y + if lng then 8 else 0)

/-- The table as it stands. -/
abbrev tab (y : IdA) (F : FarImg) : List (Option ((Nat × Nat) × Nat)) := slots (dec y.cs) F.ws

def Way (y : IdA) (F : FarImg) (d : Nat) : Prop := Path hm (F.ws.length / 2) (tab y F) (y.κ, numOf y.a.L) d

/-- The number is no near one. -/
def IsFar (y : IdA) (fs : Fars) : Prop := (farAt fs y.κ).bound ≤ numOf y.a.L

def cuts (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .few _ => "ps_id__val"
    | .many _ => "ps_id__long"
    | .far _ _ => "ps_id__far8"
    | .inn _ _ _ _ => "ps_id__in"
    | .look _ _ _ _ => "ps_id__look"
    | .hash _ _ _ _ => "ps_id__lh"
    | .llook _ _ _ _ => "ps_id__llook"
    | .bytes _ _ _ _ _ => "ps_id__lc"
    | .none _ _ _ _ _ => "ps_id__none"
    | .out _ _ _ _ => "ps_id__out"
  pre
    | .few n => fun s => Base y t s n ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧ Regs4 t s ∧ Key y s false n
    | .many n => fun s => Base y t s n ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧ Regs4 t s ∧ Key y s true n
    | .far lng n => fun s => Base y t s n ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧ Regs4 t s ∧ Key y s lng n ∧ KindAt y s lng ∧
        (y.g = false → y.own = true ∧ cntAt y.ids y.κ < numOf y.a.L)
    | .inn lng n F fs => fun s => FarPt y t s n F fs ∧ Key y s lng n ∧ KindAt y s lng
    | .look n F fs d => fun s => FarPt y t s n F fs ∧ Key y s false n ∧ Walk y s false n ∧ IsFar y fs ∧ Way y F d ∧
        s.regs.r10.toBitVec.toNat % (F.ws.length / 2) = slotOf y F d
    | .hash n F fs i => fun s => FarPt y t s n F fs ∧ Key y s true n ∧ Walk y s true n ∧ IsFar y fs ∧ i < n ∧ s.regs.r11.toBitVec = y.a.p + BitVec.ofNat 64 i ∧
        s.regs.r10.toBitVec.toNat = (y.a.L.take i).foldl (fun h b => (h * 1821285621 + b.toNat) % 2 ^ 64) (y.κ + 4 + 8 * n)
    | .llook n F fs d => fun s => FarPt y t s n F fs ∧ Key y s true n ∧ Walk y s true n ∧ IsFar y fs ∧ Way y F d ∧
        s.regs.r10.toBitVec.toNat % (F.ws.length / 2) = slotOf y F d
    | .bytes n F fs d j => fun s => Base y t s n ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ Cur y F fs ∧ Key y s true n ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 (lowWord y true n) ∧ lowWord y true n < 2 ^ 32 ∧ IsFar y fs ∧ Way y F d ∧ s.regs.r10.toBitVec.toNat = slotOf y F d ∧
        s.regs.r11.toBitVec = F.base + BitVec.ofNat 64 (16 * slotOf y F d) ∧ j < n ∧ s.regs.rax.toBitVec = y.a.p + BitVec.ofNat 64 j ∧
        ∃ ds, readAt y.cs (F.ws.getD (2 * slotOf y F d) 0#64) n = some ds ∧ ds.take j = y.a.L.take j ∧
          (F.ws.getD (2 * slotOf y F d + 1) 0#64).toNat % 2 ^ 32 = lowWord y true n ∧ s.regs.rcx.toBitVec = F.ws.getD (2 * slotOf y F d) 0#64 + BitVec.ofNat 64 j
    | .none lng n F fs d => fun s => FarPt y t s n F fs ∧ Walk y s lng n ∧ IsFar y fs ∧ Way y F d ∧ F.ws.getD (2 * slotOf y F d + 1) 0#64 = 0#64 ∧
        s.regs.r11.toBitVec = F.base + BitVec.ofNat 64 (16 * slotOf y F d) ∧
        (if lng then 19 < n ∧ Digits y.a n ∧ numOf y.a.L = val y.a.L n ∧ s.regs.rax.toBitVec = y.a.p else numOf y.a.L < 10 ^ 19 ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (numOf y.a.L))
    | .out n F fs p => fun s => Base y t s n ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 32#64 ∧ Good y true F fs p ∧ s.regs.rax.toBitVec.toNat = p
  mem
    | .few _ => fun _ => Satisfies (M1 y R ra t y.g y.F)
    | .many _ => fun _ => Satisfies (M1 y R ra t y.g y.F)
    | .far .. => fun _ => Satisfies (M1 y R ra t y.g y.F)
    | .inn _ _ F _ => fun _ => Satisfies (M2 y R ra t true F)
    | .look _ F _ _ => fun _ => Satisfies (M2 y R ra t true F)
    | .hash _ F _ _ => fun _ => Satisfies (M2 y R ra t true F)
    | .llook _ F _ _ => fun _ => Satisfies (M2 y R ra t true F)
    | .none _ _ F _ _ => fun _ => Satisfies (M2 y R ra t true F)
    | .out _ F _ _ => fun _ => Satisfies (M2 y R ra t true F)
    | .bytes n F _ _ _ => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.r8.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r9.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r10.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r11.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 (kindWord y + 8)) ∗ Core y t.regs.r14.toBitVec true F ∗ R)
  meas
    | .few _ => fun _ => 2 ^ 62
    | .many _ => fun _ => 2 ^ 62
    | .far .. => fun _ => 2 ^ 61
    | .inn .. => fun _ => 2 ^ 60
    | .hash n _ _ i => fun _ => 2 ^ 59 + (n - i)
    | .look _ F _ d => fun _ => 2 ^ 40 + (F.ws.length - d)
    | .llook n F _ d => fun _ => 2 ^ 40 + (F.ws.length - d) * (n + 2)
    | .bytes n F _ d j => fun _ => 2 ^ 40 + (F.ws.length - d) * (n + 2) - 1 - j
    | .none .. => fun _ => 1
    | .out .. => fun _ => 0

end ConLecheX86.F2.Prove.F1.Gap.PsId
