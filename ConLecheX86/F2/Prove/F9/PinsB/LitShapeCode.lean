import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeVals
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.F9.PinRO.Spec2
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons)
open ConLecheX86.Prove.F11 (LpsRO)

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB

/-! ## The code -/

def b0 : Program := ⸨prog|
lit_shape_ok:
  movl (%rsi), %ecx
  cmpl 8204(%r14), %edi
  je lit_shape_ok__sort1
  cmpl 8208(%r14), %edi
  je lit_shape_ok__natzero
  cmpl 8212(%r14), %edi
  je lit_shape_ok__natsucc
  cmpl 8256(%r14), %edi
  je lit_shape_ok__sort1
  cmpl 8592(%r14), %edi
  je lit_shape_ok__strofba
  cmpl 8264(%r14), %edi
  je lit_shape_ok__list
  cmpl 8268(%r14), %edi
  je lit_shape_ok__listnil
  cmpl 8272(%r14), %edi
  je lit_shape_ok__listcons
  cmpl 8568(%r14), %edi
  je lit_shape_ok__sort1
  cmpl 8572(%r14), %edi
  je lit_shape_ok__bamk
  cmpl 8576(%r14), %edi
  je lit_shape_ok__list
  cmpl 8580(%r14), %edi
  je lit_shape_ok__arrmk
  cmpl 8584(%r14), %edi
  je lit_shape_ok__sort1
  cmpl 8588(%r14), %edi
  je lit_shape_ok__u8ofnat
  movl $1, %eax
  retq⸩

def b1 : Program := ⸨prog|
lit_shape_ok__sort1:
  movl 8484(%r14), %eax
  jmp lit_shape_ok__k0⸩

def b2 : Program := ⸨prog|
lit_shape_ok__natzero:
  movl 8468(%r14), %eax
  jmp lit_shape_ok__k0⸩

def b3 : Program := ⸨prog|
lit_shape_ok__natsucc:
  movl 8488(%r14), %eax
  jmp lit_shape_ok__k0⸩

def b4 : Program := ⸨prog|
lit_shape_ok__strofba:
  movl 15008(%r14), %eax
  jmp lit_shape_ok__k0⸩

def b5 : Program := ⸨prog|
lit_shape_ok__bamk:
  movl 14976(%r14), %eax
  jmp lit_shape_ok__k0⸩

def b6 : Program := ⸨prog|
lit_shape_ok__u8ofnat:
  movl 14984(%r14), %eax⸩

def b7 : Program := ⸨prog|
lit_shape_ok__k0:
  testl %ecx, %ecx
  jne lit_shape_ok__no
  cmpl %eax, %edx
  jne lit_shape_ok__no
  movl $1, %eax
  retq⸩

def b8 : Program := ⸨prog|
lit_shape_ok__list:
  movl 8500(%r14), %eax
  jmp lit_shape_ok__k1⸩

def b9 : Program := ⸨prog|
lit_shape_ok__arrmk:
  movl 14980(%r14), %eax
  jmp lit_shape_ok__k1⸩

def b10 : Program := ⸨prog|
lit_shape_ok__listnil:
  movl 8504(%r14), %eax
  jmp lit_shape_ok__k1⸩

def b11 : Program := ⸨prog|
lit_shape_ok__listcons:
  movl 8508(%r14), %eax⸩

def b12 : Program := ⸨prog|
lit_shape_ok__k1:
  cmpl $1, %ecx
  jne lit_shape_ok__no
  subq $24, %rsp
  movq $1, (%rsp)
  leaq 8512(%r14), %rcx
  movq %rcx, 8(%rsp)
  leaq 4(%rsi), %rcx
  movq %rcx, 16(%rsp)
  movq %rdx, %rdi
  movl %eax, %esi
  movq %rsp, %rdx
  callq pin_eqe
  addq $24, %rsp
  retq⸩

def b13 : Program := ⸨prog|
lit_shape_ok__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.lit_shape_ok := by rfl

/-! ## The answer on handles -/

/-- The handle in slot `i` of the H area. -/
def slotN (hs : List (BitVec 32)) (i : Nat) : Nat := (hs.getD i 0#32).toNat

/-- The first row whose name slot holds `n`. -/
def look (hs : List (BitVec 32)) (n : Nat) : List Shape → Option Shape
  | [] => none
  | s :: l => if n = slotN hs s.n then some s else look hs n l

/-- The compare at one level parameter, with the pinned type in slot `i`: `none` where the pin or the names do not
decode. -/
def k1M (st : Store) (hs : List (BitVec 32)) (i : Nat) (cv : CValH) : Option Bool :=
  match st.decodeE (slotN hs i), cv.lps.mapM st.decodeN with
  | some E, some ps =>
    some (decide (cv.lps.length = 1) && st.pinEqE cv.type (ConLecheX86.F2.Prove.F9.PinEq.subE [uN] ps E))
  | _, _ => none

/-- **`lit_shape_ok`'s answer on handles.** -/
def litShapeM (st : Store) (hs : List (BitVec 32)) (cv : CValH) : Option Bool :=
  match look hs cv.name shapes with
  | none => some true
  | some s =>
    if s.u then k1M st hs s.t cv
    else some (decide (cv.lps.length = 0) && decide (cv.type = slotN hs s.t))

theorem litShapeM_none {st : Store} {hs : List (BitVec 32)} {cv : CValH} (h : look hs cv.name shapes = none) :
    litShapeM st hs cv = some true := by
  unfold litShapeM; rw [h]

theorem litShapeM_k0 {st : Store} {hs : List (BitVec 32)} {cv : CValH} {i : Nat}
    (h : ∃ n, look hs cv.name shapes = some ⟨n, i, false⟩) :
    litShapeM st hs cv = some (decide (cv.lps.length = 0) && decide (cv.type = (hs.getD i 0#32).toNat)) := by
  obtain ⟨n, h⟩ := h
  unfold litShapeM; rw [h]; rfl

theorem litShapeM_k1 {st : Store} {hs : List (BitVec 32)} {cv : CValH} {i : Nat}
    (h : ∃ n, look hs cv.name shapes = some ⟨n, i, true⟩) : litShapeM st hs cv = k1M st hs i cv := by
  obtain ⟨n, h⟩ := h
  unfold litShapeM; rw [h]; rfl

theorem k1M_eq {st : Store} {hs : List (BitVec 32)} {cv : CValH} {i : Nat} {E : Expr} {ps : List Name}
    (hE : st.decodeE (hs.getD i 0#32).toNat = some E) (hp : cv.lps.mapM st.decodeN = some ps) :
    k1M st hs i cv =
      some (decide (cv.lps.length = 1) && st.pinEqE cv.type (ConLecheX86.F2.Prove.F9.PinEq.subE [uN] ps E)) := by
  have hE' : st.decodeE (slotN hs i) = some E := hE
  unfold k1M; rw [hE', hp]

/-- **What the code asks of the H area**: 4096 slots, the name `u` in slot 80, and the types of the four rows at one
level parameter decode. -/
def PinSlots (st : Store) (hs : List (BitVec 32)) : Prop :=
  hs.length = 4096 ∧ st.decodeN (hs.getD 80 0#32).toNat = some uN ∧
    ∀ i ∈ [77, 78, 79, 1697], ∃ E, st.decodeE (hs.getD i 0#32).toNat = some E

/-! ## Machine words: the count word, the u32 compares, the frame -/

/-- The count is a u32. -/
theorem cnt_lt {lw : List (BitVec 64)} {o n : Nat} (h : ConLecheX86.Prove.F1.Decl.u32At lw o 0 = n) : n < 2 ^ 32 := by
  rw [← h]; exact Nat.mod_lt _ (by decide)

theorem sw32_64 (c : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 c) = c := by
  apply BitVec.eq_of_toNat_eq
  have := c.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (by decide)), Nat.mod_eq_of_lt this]

/-- A compare of the low half of a register with a u32 cell: the handle's equality. -/
theorem nm_eq {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) {b : BitVec 32}
    (h : r.setWidth 32 = b) : n = b.toNat := by
  rw [← h, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn]

/-- The compare's other answer. -/
theorem nm_nb {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) {b : BitVec 32}
    (h : (r.setWidth 32 == b) = false) : n ≠ b.toNat := by
  intro he; apply beq_eq_false_iff_ne.mp h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn, he]

/-- **A name compare that misses** goes to the next row. -/
theorem look_miss {hs : List (BitVec 32)} {n : Nat} {s : Shape} {l : List Shape} {r : BitVec 64} (hr : r.toNat = n)
    (hn : n < 2 ^ 32) (h : (r.setWidth 32 == hs.getD s.n 0#32) = false) : look hs n (s :: l) = look hs n l :=
  ite_eq_right (nm_nb hr hn h)

/-- **A name compare that hits** decides the row. -/
theorem look_hit {hs : List (BitVec 32)} {n : Nat} {s : Shape} {l : List Shape} {r : BitVec 64} (hr : r.toNat = n)
    (hn : n < 2 ^ 32) (h : r.setWidth 32 = hs.getD s.n 0#32) : look hs n (s :: l) = some s :=
  ite_eq_left (nm_eq hr hn h)

/-- The row from the branch facts of the name compares. -/
macro "ls_look " hr:ident hn:ident : tactic =>
  `(tactic| (unfold shapes
             repeat first
               | exact look_hit $hr $hn ‹_›
               | refine (look_miss $hr $hn ‹_›).trans ?_))

/-- The frame of the 24-byte map block and `pin_eqe`'s return cell, given back to the stack area. -/
theorem frame_close32 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) (v1 v2 v3 : BitVec 64) :
    ((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- The 32 bytes below `r`, untouched, given back to the stack area. -/
theorem region_close32 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo ((r - 32#64).toNat - lo.toNat) ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗
      memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  xent

/-! ## The contract on the cells the code reads -/

structure SArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  hs : List (BitVec 32)
  lim : BitVec 64
  lo : BitVec 64
  A : BitVec 64
  cv : CValH

variable [XHost]

/-- The cells: the arena, the stack-limit word, the H area, the counted list read-only, the stack area below `rsp`. -/
def SCells (x : SArgs) (rsp : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ X86WP.Heap.pointsToWords32 (x.S + 8192#64) x.hs ∗
    LpsRO x.A x.cv.lps ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- **The contract of `lit_shape_ok` on the cells it reads**: `rax` = `litShapeM` (1 or 0), every cell as it was (the
stack area's contents any). It uses 32 bytes of stack below the entry's `rsp` (the 24-byte map block and `pin_eqe`'s
return cell); `pin_eqe` guards its own frames. -/
def litShapeSC : Contract SArgs where
  pre x t := SCells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    (t.regs.rdi.toBitVec.toNat = x.cv.name ∧ t.regs.rsi.toBitVec = x.A ∧ t.regs.rdx.toBitVec.toNat = x.cv.type) ∧
    (x.cv.name < 2 ^ 32 ∧ x.cv.type < 2 ^ 32 ∧ ∃ v, x.st.decCV x.cv = some v) ∧ PinSlots x.st x.hs ∧
    (x.st.WF2 ∧ ArenaOK2 x.st x.us) ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + 48 ≤ x.lim.toNat
  post x t _ := SCells x t.regs.rsp.toBitVec
  res x _ s := ∃ b, litShapeM x.st x.hs x.cv = some b ∧ resB b s
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-- The facts at the two pin compares: `rcx` = the number of level parameters, `rax` = the handle in the type slot. -/
def AtPin0 (x : SArgs) (s : MachineData) : Prop :=
  x.cv.lps.length < 2 ^ 32 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.cv.lps.length ∧
  ∃ i, s.regs.rax.toBitVec = (x.hs.getD i 0#32).setWidth 64 ∧
    litShapeM x.st x.hs x.cv = some (decide (x.cv.lps.length = 0) && decide (x.cv.type = (x.hs.getD i 0#32).toNat))

def AtPin1 (x : SArgs) (s : MachineData) : Prop :=
  x.cv.lps.length < 2 ^ 32 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.cv.lps.length ∧
  ∃ i, s.regs.rax.toBitVec = (x.hs.getD i 0#32).setWidth 64 ∧ litShapeM x.st x.hs x.cv = k1M x.st x.hs i x.cv ∧
    ∃ E, x.st.decodeE (x.hs.getD i 0#32).toNat = some E

/-! ## The counted list, read-only -/

theorem map_toNat_inj : ∀ {ws vs : List (BitVec 32)}, ws.map BitVec.toNat = vs.map BitVec.toNat → ws = vs :=
  F2.Prove.F9.PinEq.RO.map_toNat_inj

/-- With the names' cells `vs` in hand (they stand for `l`, the count fits, the list is readable), `LpsRO A l` is the
list `count :: vs` at `A`. -/
theorem lpsRO_eq {A : BitVec 64} {l : List Handle} {vs : List (BitVec 32)}
    (hv : vs.map BitVec.toNat = l) (h32 : l.length < 2 ^ 32) (hrd : RdOK A (4 * (l.length + 1))) :
    LpsRO A l = (A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: vs)) := by
  apply SepProp.Entails.antisymm
  · unfold LpsRO
    refine sepExists_elim fun ws => ?_
    refine pure_elim fun hw => ?_
    have e : ws = vs := map_toNat_inj (hw.1.trans hv.symm)
    subst e
    exact entails_refl _
  · unfold LpsRO
    exact entails_trans (pure_intro (P := A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: vs)) ⟨hv, h32, hrd⟩)
      (sepExists_intro (P := fun ws : List (BitVec 32) =>
        ⌜ws.map BitVec.toNat = l ∧ l.length < 2 ^ 32 ∧ RdOK A (4 * (l.length + 1))⌝ ∗
          (A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: ws))) vs)

/-- **Opening `LpsRO` in a WP goal**. -/
theorem wpS_lpsRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {A : BitVec 64} {l : List Handle} (hP : P ⊢ LpsRO A l ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.map BitVec.toNat = l → l.length < 2 ^ 32 → RdOK A (4 * (l.length + 1)) →
      wpS p Q E s (SepProp.Satisfies ((A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: vs)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono hP hm
  unfold LpsRO at hm'
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨vs, hvs⟩, hk⟩ := hm'
  dsimp only at hvs
  rw [sepConj_assoc, pure_sepConj] at hvs
  exact h vs hvs.1.1 hvs.1.2.1 hvs.1.2.2 m ⟨hh, hvs.2, hk⟩

omit [XHost] in
/-- The count cell, zero-extended, is the list's length. -/
theorem cntRO {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
