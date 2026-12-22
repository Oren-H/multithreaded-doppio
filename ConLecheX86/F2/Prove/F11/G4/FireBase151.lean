import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

def b0 : Program := ⸨prog|
ib_aux_rule_fire:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbp
  movl 4(%rdi), %r12d
  movl 8(%rdi), %eax
  movq %rax, 0(%rsp)
  movq 24(%rdi), %rbx
  movq 8(%r15,%r12,4), %rcx
  leaq 1(%rcx), %rdx
  andq $-2, %rdx
  leaq 2(%rax), %rdi
  andq $-2, %rdi
  addq %rdx, %rdi
  leaq 8(,%rdi,4), %rdi
  callq ib_alloc
  movq %r12, %rdx
  movq %rax, %r12
  movq 8(%r15,%rdx,4), %rcx
  movq %rcx, %rsi
  shlq $32, %rsi
  orq $1, %rsi
  movq %rsi, 0(%rax)
  leaq 16(%r15,%rdx,4), %rdx
  leaq 8(%rax), %r8⸩

def b1 : Program := ⸨prog|
ib_aux_rule_fire__lev:
  testq %rcx, %rcx
  je ib_aux_rule_fire__levend
  movl 0(%rdx), %eax
  movl %eax, 0(%r8)
  addq $4, %rdx
  addq $4, %r8
  subq $1, %rcx
  jmp ib_aux_rule_fire__lev⸩

def b2 : Program := ⸨prog|
ib_aux_rule_fire__levend:
  testq $4, %r8
  je ib_aux_rule_fire__levpad
  movl $0, 0(%r8)
  addq $4, %r8⸩

def b3 : Program := ⸨prog|
ib_aux_rule_fire__levpad:
  movq 0(%rsp), %rax
  movl %eax, 0(%r8)
  leaq 4(%r8), %r13⸩

def b4 : Program := ⸨prog|
ib_aux_rule_fire__pin:
  cmpq $0, 0(%rsp)
  je ib_aux_rule_fire__pinend
  movl 0(%rbx), %edi
  xorl %esi, %esi
  movq %rbp, %rdx
  xorl %ecx, %ecx
  callq abs_range
  movl %eax, 0(%r13)
  addq $4, %rbx
  addq $4, %r13
  subq $1, 0(%rsp)
  jmp ib_aux_rule_fire__pin⸩

def b5 : Program := ⸨prog|
ib_aux_rule_fire__pinend:
  testq $4, %r13
  je ib_aux_rule_fire__done
  movl $0, 0(%r13)⸩

def b6 : Program := ⸨prog|
ib_aux_rule_fire__done:
  movq %r12, %rax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_aux_rule_fire := by rfl

/-! ## Two u32 cells as one word -/

/-! ## The ghost quantities read off the class -/

section Ghosts

variable (T : TierI)

def lvs (y : IArgs T FireArgs) : List Handle := (y.σ.store.viewLs? y.a.M.lvls).getD []

/-- The number of levels. -/
abbrev nL (y : IArgs T FireArgs) : Nat := (lvs T y).length

/-- The number of pins (= the number of parameter domains). -/
abbrev nP (y : IArgs T FireArgs) : Nat := y.a.M.ds.length

/-- The u32 cell at which the pin part starts (`FireAt`'s `q`). -/
abbrev qOf (y : IArgs T FireArgs) : Nat := 2 + 2 * ((nL T y + 1) / 2)

abbrev nbOf (y : IArgs T FireArgs) : Nat := 8 + 4 * (2 * ((nL T y + 1) / 2) + 2 * ((nP T y + 2) / 2))

/-- Word 0's two u32 cells: `CREC_FIRE_NESTED` and the level count. -/
def hd2 (y : IArgs T FireArgs) : List (BitVec 32) := [1#32, BitVec.ofNat 32 (nL T y)]

/-- The level cells: the handles as u32, with the pad cell when their number is odd. -/
def levCells (us : List Handle) : List (BitVec 32) :=
  us.map (BitVec.ofNat 32) ++ (if us.length % 2 = 1 then [0#32] else [])

/-- The cells written at the level loop's cut after `j` levels. -/
def csLev (y : IArgs T FireArgs) (j : Nat) : List (BitVec 32) :=
  hd2 T y ++ ((lvs T y).take j).map (BitVec.ofNat 32)

def csPad (y : IArgs T FireArgs) : List (BitVec 32) := hd2 T y ++ levCells (lvs T y)

/-- The cells written at the pin loop's cut after the pins `xs`. -/
def csPin (y : IArgs T FireArgs) (xs : List Handle) : List (BitVec 32) :=
  csPad T y ++ (BitVec.ofNat 32 (nP T y) :: xs.map (BitVec.ofNat 32))

/-- The cells of the whole record (the final pad included). -/
def csEnd (y : IArgs T FireArgs) (xs : List Handle) : List (BitVec 32) :=
  csPin T y xs ++ (if xs.length % 2 = 0 then [0#32] else [])

end Ghosts

section Helpers

variable [XHost]

omit [XHost] in
theorem igeom_refl (T : TierI) (x : KImg T.V) : IGeom T x x :=
  ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

omit [XHost] in
/-- The top 8 bytes of a stack area `[lo, r)` beside the rest. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
/-- The function's five frame words at the top of the stack area. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A record of the chunks is readable. -/
theorem roRd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hA : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROAcc] at hA
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hA.1.sub _ _ (by omega)
    · exact ih hA.2 ⟨c', hc', o, rfl, hl, hr⟩

/-- A pure prefix stripped off a `wpS` goal's assertion. -/
theorem wpS_pure_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := hm
  exact h hφ m ⟨hh, hp, hk⟩

omit [XHost] in
/-- A 64-bit word's low half, as the normaliser writes a 32-bit store of it. -/
theorem sw32_ofNat (n : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : (2 : Nat) ^ 32 ∣ 2 ^ 64)]

omit [XHost] in
theorem addr_norm (b : BitVec 64) (m n : Nat) :
    b + BitVec.ofNat 64 m + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

end Helpers

/-! ## The cuts -/

inductive Cut (V : ConLecheX86.F2.Prove.F7.KView) where
  | entry
  | lev
  | levpad
  | pin (xs : List Handle) (σc : RState) (xc : KImg V) (φc : Nat)

section Table

variable (T : TierI) [XHost]

/-- The saved registers and the one local at the frame's base `b` (`= rsp` at the cuts). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) (cnt : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ cnt)

def Rec (y : IArgs T FireArgs) (cs : List (BitVec 32)) : SepProp :=
  (X86WP.Heap.pointsToWords32 y.rt cs) ∗ memRegion (y.rt + BitVec.ofNat 64 (4 * cs.length)) (nbOf T y - 4 * cs.length)

/-- What the pin cut carries of the model: the pins made, the state they were made in, and the fact that the
run from the call's state reaches it. -/
def PinRun (y : IArgs T FireArgs) (xs : List Handle) (σc : RState) (xc : KImg T.V) (φc : Nat) : Prop :=
  xs.length ≤ nP T y ∧ @abstractPrefixListF2 RState T.I y.a.rP (y.a.M.ds.take xs.length) y.σ = .ok (xs, σc) ∧
    KRep T.V y.fe xc σc ∧ IGeom T y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧ KAcc T.V y.S y.B xc ∧
    ∀ x ∈ xs, x < 2 ^ 32

end Table

section Lengths

variable (T : TierI)

theorem levCells_length (us : List Handle) : (levCells us).length = 2 * ((us.length + 1) / 2) := by
  simp only [levCells, List.length_append, List.length_map]
  split <;> rename_i h <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem csLev_length (y : IArgs T FireArgs) (j : Nat) (hj : j ≤ nL T y) :
    (csLev T y j).length = 2 + j := by
  have hj' : j ≤ (lvs T y).length := hj
  simp only [csLev, hd2, List.length_append, List.length_map, List.length_take, List.length_cons,
    List.length_nil]
  omega

theorem csPad_length (y : IArgs T FireArgs) : (csPad T y).length = qOf T y := by
  simp only [csPad, hd2, List.length_append, List.length_cons, List.length_nil, levCells_length]

theorem csPin_length (y : IArgs T FireArgs) (xs : List Handle) :
    (csPin T y xs).length = qOf T y + 1 + xs.length := by
  simp only [csPin, List.length_append, List.length_cons, List.length_map, csPad_length]
  omega

/-- The pin part takes at least two cells (the count and the pad), so the level part ends well inside. -/
theorem q4_lt (y : IArgs T FireArgs) : 4 * qOf T y + 8 ≤ nbOf T y := by
  show 4 * (2 + 2 * ((nL T y + 1) / 2)) + 8 ≤ 8 + 4 * (2 * ((nL T y + 1) / 2) + 2 * ((nP T y + 2) / 2))
  have h1 : 1 ≤ (nP T y + 2) / 2 := Nat.one_le_div_iff (by decide) |>.2 (by omega)
  omega

/-- The free bytes at the level part's end hold the count cell and more. -/
theorem nb_q_split (L P : Nat) :
    8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) - 4 * (2 + 2 * ((L + 1) / 2)) =
      4 + (8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) - 4 * (2 + 2 * ((L + 1) / 2)) - 4) := by
  have h1 : 1 ≤ (P + 2) / 2 := Nat.one_le_div_iff (by decide) |>.2 (by omega)
  omega

theorem nb_q_le (NB Q : Nat) (h : NB ≤ 2 ^ 64) : 4 + (NB - 4 * Q - 4) ≤ 2 ^ 64 := by omega

theorem sub_q1 (NB Q : Nat) : NB - 4 * (Q + 1 + 0) = NB - 4 * Q - 4 := by omega

theorem mul4_succ (Q : Nat) : 4 * (Q + 1) = 4 * Q + 4 := by omega

theorem q1_eq (Q : Nat) : 4 * (Q + 1 + 0) = 4 * Q + 4 := by omega

end Lengths

end ConLecheX86.F2.Prove.F11.G4.AuxFire151
