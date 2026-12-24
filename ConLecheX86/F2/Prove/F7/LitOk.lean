import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche
open ConLecheX86.Prove.F7.LitOk ConLecheX86.F2.Prove.F7.LitC

namespace ConLecheX86.F2.Prove.F7.LitOk
open_if_ns ConLecheX86.Prove

/-! ## The code -/

def b0 : Program := ⸨prog|
lit_ok:
    movl 704(%r14), %eax
    testl %edi, %eax
    jne lit_ok__yes
    cmpq $0, 536(%r14)
    jne lit_ok__ovl
    xorl %eax, %eax
    retq⸩

def b1 : Program := ⸨prog|
lit_ok__yes:
    movl $1, %eax
    retq⸩

def b2 : Program := ⸨prog|
lit_ok__ovl:
    pushq %rbx
    movl %edi, %ebx
    movl 8204(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8208(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8212(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    testl $1, %ebx
    jne lit_ok__found
    movl 8568(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8572(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8576(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8580(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8584(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8588(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8264(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8268(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8272(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    testl $2, %ebx
    je lit_ok__found
    movl 8256(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8592(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8280(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no⸩

def b3 : Program := ⸨prog|
lit_ok__found:
    movl $1, %eax
    popq %rbx
    retq⸩

def b4 : Program := ⸨prog|
lit_ok__no:
    xorl %eax, %eax
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The bit of `S_LIT_RES` that a mask tests. -/
def bitOf (mask : Nat) : Nat := if mask = 4 then 2 else mask - 1

/-- The mask of a literal kind. -/
abbrev MaskOK (mask : Nat) : Prop := mask = 1 ∨ mask = 2 ∨ mask = 4

/-! ## Lemmas on the slots -/

theorem nat_in {mask : Nat} {p : Nat × Name} (hp : p ∈ natSlots) : p ∈ slotsOf mask := by
  unfold slotsOf; split
  · exact hp
  · split
    · exact List.mem_append_left _ hp
    · exact List.mem_append_left _ (List.mem_append_left _ hp)

theorem byte_in {mask : Nat} (hm : mask ≠ 1) {p : Nat × Name} (hp : p ∈ byteSlots) : p ∈ slotsOf mask := by
  unfold slotsOf; rw [ite_eq_right hm]; split
  · exact List.mem_append_right _ hp
  · exact List.mem_append_left _ (List.mem_append_right _ hp)

theorem str_in {p : Nat × Name} (hp : p ∈ strSlots) : p ∈ slotsOf 2 :=
  List.mem_append_right _ hp

/-- `rdi` after `movl 4i(H), %edi`: the slot's handle. -/
theorem setw_slot (hs : List (BitVec 32)) (i : Nat) : (BitVec.setWidth 64 (hs.getD i 0#32)).toNat = slotH hs i := by
  show (BitVec.setWidth 64 (hs.getD i 0#32)).toNat = (hs.getD i 0#32).toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (hs.getD i 0#32).isLt; lia)]

/-- One slot not found: the answer is `false`. -/
theorem found_false {st : Store} {V : EnvV} {hs : List (BitVec 32)} {sl : List (Nat × Name)} {p : Nat × Name}
    (hp : p ∈ sl) (h : V.findV st (slotH hs p.1) = none) : found st V hs sl = false := by
  unfold found
  rw [List.all_eq_false]
  exact ⟨p, hp, by simp [h]⟩

theorem found_append {st : Store} {V : EnvV} {hs : List (BitVec 32)} {sl sl' : List (Nat × Name)}
    (h : found st V hs sl = true) (h' : found st V hs sl' = true) : found st V hs (sl ++ sl') = true := by
  unfold found at h h' ⊢
  rw [List.all_append, h, h']; rfl

theorem found_nat {st : Store} {V : EnvV} {hs : List (BitVec 32)}
    (h3 : V.findV st (slotH hs 3) ≠ none) (h4 : V.findV st (slotH hs 4) ≠ none)
    (h5 : V.findV st (slotH hs 5) ≠ none) : found st V hs natSlots = true := by
  simp only [found, natSlots, List.all_cons, List.all_nil, Option.isSome_iff_ne_none.mpr h3,
    Option.isSome_iff_ne_none.mpr h4, Option.isSome_iff_ne_none.mpr h5, Bool.and_true]

theorem found_byte {st : Store} {V : EnvV} {hs : List (BitVec 32)}
    (h94 : V.findV st (slotH hs 94) ≠ none) (h95 : V.findV st (slotH hs 95) ≠ none)
    (h96 : V.findV st (slotH hs 96) ≠ none) (h97 : V.findV st (slotH hs 97) ≠ none)
    (h98 : V.findV st (slotH hs 98) ≠ none) (h99 : V.findV st (slotH hs 99) ≠ none)
    (h18 : V.findV st (slotH hs 18) ≠ none) (h19 : V.findV st (slotH hs 19) ≠ none)
    (h20 : V.findV st (slotH hs 20) ≠ none) : found st V hs byteSlots = true := by
  simp only [found, byteSlots, List.all_cons, List.all_nil, Option.isSome_iff_ne_none.mpr h94,
    Option.isSome_iff_ne_none.mpr h95, Option.isSome_iff_ne_none.mpr h96, Option.isSome_iff_ne_none.mpr h97,
    Option.isSome_iff_ne_none.mpr h98, Option.isSome_iff_ne_none.mpr h99, Option.isSome_iff_ne_none.mpr h18,
    Option.isSome_iff_ne_none.mpr h19, Option.isSome_iff_ne_none.mpr h20, Bool.and_true]

theorem found_str {st : Store} {V : EnvV} {hs : List (BitVec 32)}
    (h16 : V.findV st (slotH hs 16) ≠ none) (h100 : V.findV st (slotH hs 100) ≠ none)
    (h22 : V.findV st (slotH hs 22) ≠ none) : found st V hs strSlots = true := by
  simp only [found, strSlots, List.all_cons, List.all_nil, Option.isSome_iff_ne_none.mpr h16,
    Option.isSome_iff_ne_none.mpr h100, Option.isSome_iff_ne_none.mpr h22, Bool.and_true]

/-! ## Helpers -/

section Helpers
variable [XHost]

theorem rdok_at {base ea : BitVec 64} {N : Nat} (h : RdOK base N) (o n : Nat)
    (hea : ea = base + BitVec.ofNat 64 o) (hon : o + n ≤ N) (hN : N < 2 ^ 64) : RdOK ea n :=
  h.within (by
    rw [hea, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)

omit [XHost] in
theorem node_of_decodeN {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have := ConLecheX86.Link.decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN this⟩
  | str p x =>
    obtain ⟨ph, xh, hv, -⟩ := this
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p k =>
    obtain ⟨ph, hv, -⟩ := this
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

end Helpers

/-! ## Bits of `S_LIT_RES` -/

theorem and_pow_eq_zero (x i : Nat) : x &&& 2 ^ i = 0 ↔ x / 2 ^ i % 2 = 0 := by
  constructor
  · intro h
    have : Nat.testBit (x &&& 2 ^ i) i = Nat.testBit 0 i := by rw [h]
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit,
      Nat.testBit_eq_decide_div_mod_eq] at this
    simp only [decide_eq_false_iff_not] at this
    lia
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hij : i = j
    · subst hij; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hij]

/-- `testl %edi, %eax` with `eax = S_LIT_RES`, `edi = mask`: zero iff the mask's bit of `S_LIT_RES` is clear. -/
theorem bit_test (lr r : BitVec 64) (mask : Nat) (hm : MaskOK mask) (hr : r.toNat % 2 ^ 32 = mask) :
    (BitVec.setWidth 32 lr &&& BitVec.setWidth 32 r = 0#32) ↔ lr.getLsbD (bitOf mask) = false := by
  unfold bitOf
  rw [← BitVec.toNat_inj, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr, Nat.zero_mod, decide_eq_false_iff_not]
  rcases hm with rfl | rfl | rfl
  · rw [show (1 : Nat) = 2 ^ 0 from rfl, and_pow_eq_zero]; simp <;> lia
  · rw [show (2 : Nat) = 2 ^ 1 from rfl, and_pow_eq_zero]; simp <;> lia
  · rw [show (4 : Nat) = 2 ^ 2 from rfl, and_pow_eq_zero]; simp <;> lia

/-- `testl $1, %ebx` with `ebx = mask`: zero iff the mask is not that of a `Nat` literal. -/
theorem mask_test1 (r : BitVec 64) {mask : Nat} (hm : MaskOK mask) (hr : r.toNat % 2 ^ 32 = mask) :
    (BitVec.setWidth 32 r &&& 1#32 = 0#32) ↔ mask ≠ 1 := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr]
  rcases hm with rfl | rfl | rfl <;> decide

/-- `testl $2, %ebx` with `ebx = mask`: zero iff the mask is not that of a string literal. -/
theorem mask_test2 (r : BitVec 64) {mask : Nat} (hm : MaskOK mask) (hr : r.toNat % 2 ^ 32 = mask) :
    (BitVec.setWidth 32 r &&& 2#32 = 0#32) ↔ mask ≠ 2 := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr]
  rcases hm with rfl | rfl | rfl <;> decide

theorem basis_mask {st : Store} {V : EnvV} {lr : BitVec 64} {hs : List (BitVec 32)} {mask : Nat}
    (hb : LitBasis st V lr hs) (hm : MaskOK mask) :
    lr.getLsbD (bitOf mask) = foundBase st V hs (slotsOf mask) := by
  rcases hm with rfl | rfl | rfl
  · exact hb.1
  · exact (Prod.mk.inj hb.2).1
  · exact (Prod.mk.inj hb.2).2

/-! ## The frame -/

theorem frame16 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 16) 16 = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 := by
  rw [region_top_split (n := 8) (by lia) (by lia), show 16 - 8 = 8 by lia,
    show r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem mem_plain {r w : BitVec 64} {C : SepProp} {m : DataMem}
    (hm : m ⊨ (r ↦₆₄ w) ∗ memRegion (r - 16#64) 16 ∗ C) :
    m ⊨ memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 16) 16 ∗ C :=
  Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

theorem mem_pushed {r v w : BitVec 64} {C : SepProp} {m : DataMem}
    (hm : m ⊨ ((r - 8#64) ↦₆₄ v) ∗ memRegion (r - 16#64) 8 ∗ (r ↦₆₄ w) ∗ C) :
    m ⊨ memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 16) 16 ∗ C := by
  rw [frame16]
  have hm1 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (pointsTo64_memRegion _ _)))) hm1
  xsep hm2

theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem ne_none {α : Type} {a : BitVec 64} {o : Option α} (hz : a = 0#64 ↔ o = none) (h : (a == 0#64) = false) :
    o ≠ none := fun ho => beq_eq_false_iff_ne.mp h (hz.mpr ho)

theorem bit_ne {a : BitVec 32} (h : (a == 0#32) = false) : ¬ a = 0#32 := beq_eq_false_iff_ne.mp h

section Proof
variable [XHost]

/-! ## `envFindC` at a call: its fields as rfl facts (no unfolding of another module's definitions) -/

theorem find_pre (X : ConLecheX86.F2.Prove.Env.FindArgs) (s : MachineData) (r : Int64) :
    ConLecheX86.F2.Prove.Env.envFindX.pre X (callEntry s r).noMem = StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec X.img ∗
      EnvCells s.regs.r14.toBitVec X.e ∗ ConLecheX86.Prove.Env.FuelCell s.regs.r14.toBitVec X.f := rfl

theorem find_post (X : ConLecheX86.F2.Prove.Env.FindArgs) (s : MachineData) (r : Int64) (s2 : MachineData) :
    ConLecheX86.F2.Prove.Env.envFindX.post X (callEntry s r).noMem s2 = ∃∗ f' : Nat, ⌜f' ≤ X.f⌝ ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec X.img ∗ EnvCells s.regs.r14.toBitVec X.e ∗
        ConLecheX86.Prove.Env.FuelCell s.regs.r14.toBitVec f') := rfl

/-- `rax` after `env_find`: 0 iff the name is not found at the view. -/
theorem find_res1 {X : ConLecheX86.F2.Prove.Env.FindArgs} {t s : MachineData} (hrep : EnvRep X.st X.V X.img X.e)
    (h : ConLecheX86.F2.Prove.Env.envFindX.res X t s) : (s.regs.rax.toBitVec = 0#64 ↔ X.V.findV X.st X.n = none) := by
  have hr : (match X.V.findV X.st X.n with
      | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
      | some c => CRecAt X.e c s.regs.rax.toBitVec s.regs.rdx.toBitVec) := h.1
  revert hr
  cases X.V.findV X.st X.n with
  | none => intro hr; exact ⟨fun _ => rfl, fun _ => hr.1⟩
  | some c => intro hr; exact ⟨fun h0 => absurd h0 (ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep hr), fun h => by cases h⟩

/-- The memory on the overlay path between the calls: `rbx` pushed below the return address, the call slot
free. -/
def LoP (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x f ∗ R)

/-- What is known between two segments of the overlay path: the frame of the pushed `rbx`, the kept registers, the
mask in `ebx`. -/
def Mid (μ : Nat) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.rbx.toBitVec.toNat % 2 ^ 32 = μ

/-- The memory between two segments, named from the segment's own state. -/
def MidP (x : Args) (R : SepProp) (ra : Int64) (t u : MachineData) (f : Nat) : SepProp :=
  (u.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (u.regs.rsp.toBitVec - 8#64) 8 ∗
    ((u.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (Cells u.regs.r15.toBitVec u.regs.r14.toBitVec x f ∗ R)

omit [XHost] in
theorem midP_eq {μ : Nat} {x : Args} {R : SepProp} {ra : Int64} {t u : MachineData} {f : Nat} (h : Mid μ t u) :
    MidP x R ra t u f = LoP x R ra t f := by
  obtain ⟨hsp, h14, h15, -⟩ := h
  unfold MidP LoP
  rw [h14, h15, hsp, show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The facts of the entry that every segment uses. -/
structure Env (μ : Nat) (x : Args) (t : MachineData) : Prop where
  find : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find")
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  stk : StackOK 16 t
  ok : StoreImgOK2 x.st x.img
  rep : EnvRep x.st x.V x.img x.e
  f64 : x.f < 2 ^ 64
  len : x.hs.length = 4096
  maskOK : MaskOK μ
  names : NamesAt x.st x.hs (slotsOf μ)
  sa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  ea : EnvAcc x.e
  ha : RdOK (t.regs.r14.toBitVec + 8192#64) 16384

/-- **One `call env_find`** on the overlay path, from `envFindC`: the fuel goes down, and `rax` is 0 iff the name is not
found at the view. The rest runs from ANY state with `Mid`. -/
theorem lo_call {μ : Nat} {x : Args} {R P : SepProp} {ra : Int64} {t s : MachineData} {f : Nat} (p : Nat × Name) {aw : Width}
    {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (he : Env μ x t)
    (htgt : ∀ m, X86WP.Heap.SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find").toBitVec)
    (hmid : Mid μ t s) (hP : P = LoP x R ra t f) (hf : f ≤ x.f) (hp : p ∈ slotsOf μ)
    (hdi : s.regs.rdi.toBitVec.toNat = slotH x.hs p.1)
    (hE : ∀ a' s', ConLecheX86.Prove.Exit.GiveUpAt t a' s' → a' = Kraken.Labels.label! "cl_exhausted" → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hcont : ∀ u f', Mid μ t u → f' ≤ x.f →
      (u.regs.rax.toBitVec = 0#64 ↔ x.V.findV x.st (slotH x.hs p.1) = none) →
      wpS rest Q E u (X86WP.Heap.SepProp.Satisfies (MidP x R ra t u f'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (X86WP.Heap.SepProp.Satisfies P) := by
  obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := hmid
  have hal := he.al
  have hstk := he.stk
  have hsa := he.sa
  have e1 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine X86WP.wpS_callHe (x := (⟨x.st, x.V, x.img, x.e, slotH x.hs p.1, 0, f⟩ : ConLecheX86.F2.Prove.Env.FindArgs))
    (F := ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LitCell t.regs.r14.toBitVec x.lr ∗ X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs) ∗ R))
    htgt he.find (by lia) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hmem =>
    rw [find_pre, get64_rsp, memRegion_zero, emp_sepConj, e1, h14, h15, hP]
    simp only [LoP, Cells]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  case hal =>
    have := t.regs.rsp.toBitVec.isLt
    rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => exact hdf
  case hargs => exact ⟨⟨he.ok, he.rep, node_of_decodeN (he.names p hp), hdi⟩, Nat.lt_of_le_of_lt hf he.f64⟩
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ EnvAcc x.e
    rw [h14, h15]; exact ⟨hsa, he.ea⟩
  case hstk =>
    have e : s.regs.get64 .rsp - 8 - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by
      show s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 = _
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    refine ⟨?_, ?_⟩ <;> rw [e]
    · exact hstk.rd (by decide) (by decide) (by decide)
    · exact hstk.wr (by decide) (by decide) (by decide)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨⟨ha', h14', h15', hdf', hk'⟩, hx⟩ := hends
    exact hE a' s' ⟨ha', h14'.trans h14, h15'.trans h15, hdf',
      hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩ hx
      (any_absorb (any_absorb (any_absorb hm')))
  case hret =>
    intro s' hres
    have hz := find_res1 (X := (⟨x.st, x.V, x.img, x.e, slotH x.hs p.1, 0, f⟩ : ConLecheX86.F2.Prove.Env.FindArgs))
      he.rep hres
    have hmid' : Mid μ t (afterCall s s') := ⟨hsp, h14, h15, rfl, hkept, hbp, h12, h13, hbx⟩
    intro m hm
    rw [find_post] at hm
    obtain ⟨f', hf', hm'⟩ := sat_open1 hm
    refine hcont (afterCall s s') f' hmid' (Nat.le_trans hf' hf) hz m ?_
    rw [midP_eq hmid']
    rw [get64_rsp, memRegion_zero, emp_sepConj, e1, h14, h15] at hm'
    simp only [LoP, Cells]
    xsep hm'

/-! ## The cut table: the entry only (no loop) -/

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lit_ok"
  pre | .entry => fun s => s = t
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗
        (Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.f ∗ R))
  meas | .entry => fun _ => 0

/-- A return of `lit_ok`: the contract's outcome from the answer and the frame. -/
theorem lo_ret {μ : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hf' : f' ≤ x.f)
    (hres : st.regs.rax.toBitVec = if found x.st x.V x.hs (slotsOf μ) then 1#64 else 0#64)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗
      (Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x f' ∗ R)) :
    (litOkX μ).Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right f' (SepProp.pure_intro hf')

/-- A return from the overlay path: `rbx` popped at the frame of `u`. -/
theorem lo_back {μ : Nat} {x : Args} {R : SepProp} {ra : Int64} {t u st : MachineData} {f' : Nat} {b : Bool} (hmid : Mid μ t u)
    (hrsp : st.regs.rsp.toBitVec = u.regs.rsp.toBitVec + 16#64) (hdf : st.df = false)
    (hbx : st.regs.rbx = t.regs.rbx) (hbp : st.regs.rbp = u.regs.rbp)
    (h12 : st.regs.r12 = u.regs.r12) (h13 : st.regs.r13 = u.regs.r13) (h14 : st.regs.r14 = u.regs.r14)
    (h15 : st.regs.r15 = u.regs.r15) (hkept : Kept u st) (hf' : f' ≤ x.f)
    (hb : found x.st x.V x.hs (slotsOf μ) = b)
    (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ MidP x R ra t u f') : (litOkX μ).Outcome 16 x R ra t ⟨st, ra⟩ := by
  rw [midP_eq hmid] at hm
  obtain ⟨gsp, g14, g15, -, gk, gbp, g12, g13, -⟩ := hmid
  refine lo_ret (f' := f') (by rw [hrsp, gsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
    ⟨hbx, hbp.trans gbp, h12.trans g12, h13.trans g13, h14.trans g14, h15.trans g15⟩
    ⟨hkept.1.trans gk.1, hkept.2.1.trans gk.2.1, hkept.2.2.1.trans gk.2.2.1, hkept.2.2.2.trans gk.2.2.2⟩ hf' ?_
    (mem_pushed (by unfold LoP at hm; exact hm))
  rw [hb]; exact hres

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (μ : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 16 t) (hdf : t.df = false)
    (hargs : (litOkX μ).args x t.noMem) (hacc : (litOkX μ).acc x t.noMem)
    (hfind : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find")) :
    (cuts x R ra t).Region ((litOkX μ).Outcome 16 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨⟨hok, hrep, hf, hlen, hbasis⟩, hmask, hdi, hnames⟩ := hargs
  obtain ⟨hsa, hea, hba⟩ := hacc
  have h704 : RdOK (s.regs.r14.toBitVec + 704#64) 4 :=
    rdok_at (N := 4096) (RdOK.of_wr hsa.1) 704 4 rfl (by lia) (by lia)
  have h536 : RdOK (s.regs.r14.toBitVec + 536#64) 8 :=
    rdok_at (N := 4096) (RdOK.of_wr hsa.1) 536 8 rfl (by lia) (by lia)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by
    simpa using hstk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
  have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := hstk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hstk.wr (j := 8) (n := 8) (by decide) (by decide) (by decide)
  have hh8204 : RdOK (s.regs.r14.toBitVec + 8204#64) 4 :=
    rdok_at hba 12 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
  have hE : ∀ a' s', ConLecheX86.Prove.Exit.GiveUpAt s a' s' → a' = Kraken.Labels.label! "cl_exhausted" → s'.dmem ⊨ anyHeap ∗ R →
      Runs a' s' ((cuts x R ra s).Tgt ((litOkX μ).Outcome 16 x R ra s) 0) :=
    fun a' s' hg hx hm => Runs.done (Or.inl (Or.inr ⟨⟨hg, hx⟩, hm⟩))
  have he : Env μ x s := ⟨hfind, hal, hstk, hok, hrep, hf, hlen, hmask, hnames, hsa, hea, hba⟩
  simp only [Cells] at hmem ⊢
  delta EnvCells LitCell at hmem ⊢
  xrun hk
  ·
    rename_i _ hbit hn0 _
    have hn : x.e.n = 0 := by
      have h1 := congrArg BitVec.toNat hn0
      have h2 := hrep.n_le
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold COVL at h2; lia)] at h1
      exact h1
    have hov : x.V.ovl = [] := List.eq_nil_of_length_eq_zero (hrep.ovl_len.trans hn)
    have hb0 : x.lr.getLsbD (bitOf μ) = false := (bit_test x.lr s.regs.rdi.toBitVec μ hmask hdi).1 hbit
    have hfb : foundBase x.st x.V x.hs (slotsOf μ) = false := by
      rw [← basis_mask hbasis hmask]; exact hb0
    have hfound : found x.st x.V x.hs (slotsOf μ) = false := by rw [found_nil hov]; exact hfb
    refine exit_end fun m hm => lo_ret (f' := x.f) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      (Nat.le_refl _) ?_ (mem_plain hm)
    rw [hfound]; rfl
  ·
    rename_i _ hbit
    have hb1 : x.lr.getLsbD (bitOf μ) = true := by
      have : ¬ (BitVec.setWidth 32 x.lr &&& BitVec.setWidth 32 s.regs.rdi.toBitVec = 0#32) := by
        simpa using hbit
      have h0 := (not_congr (bit_test x.lr s.regs.rdi.toBitVec μ hmask hdi)).mp this
      simpa using h0
    have hfound : found x.st x.V x.hs (slotsOf μ) = true :=
      found_of_base ((basis_mask hbasis hmask).symm.trans hb1)
    refine exit_end fun m hm => lo_ret (f' := x.f) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      (Nat.le_refl _) ?_ (mem_plain hm)
    rw [hfound]; rfl
  ·
    rename_i _ hbit hn0
    clear hbit hn0 h704 h536 hh8204 hw8 hr8 hr0 hbasis hmem
    refine lo_call (3, natName) he (by xtgt)
      ⟨rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩ rfl (Nat.le_refl _) (nat_in (by simp [natSlots]))
      (setw_slot x.hs 3) hE ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat % 2 ^ 32 = μ
      have hd : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = μ := hdi
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
    clear hal hstk hok hrep hf hlen hmask hdi hnames hsa hea hba hdf
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8208#64) 4 := by
      rw [h14]; exact rdok_at he.ha 16 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      4 8208 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (nat_in (by simp [natSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h3 : x.V.findV x.st (slotH x.hs 3) ≠ none := ne_none hz ‹_›
    refine lo_call (4, natZeroName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (nat_in (by simp [natSlots]))
      (by exact setw_slot x.hs 4) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8212#64) 4 := by
      rw [h14]; exact rdok_at he.ha 20 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      5 8212 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (nat_in (by simp [natSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h4 : x.V.findV x.st (slotH x.hs 4) ≠ none := ne_none hz ‹_›
    refine lo_call (5, natSuccName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (nat_in (by simp [natSlots]))
      (by exact setw_slot x.hs 5) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8568#64) 4 := by
      rw [h14]; exact rdok_at he.ha 376 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      94 8568 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (nat_in (by simp [natSlots])) (hz.mp ‹_›)) rfl hm)
      | exact (exit_end fun m hm => lo_back (f' := f) (b := true) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (by
        rw [show μ = 1 from Decidable.not_not.mp
          (fun h => bit_ne ‹_› ((mask_test1 u.regs.rbx.toBitVec he.maskOK hbx).mpr h)), slotsOf_one]
        exact found_nat h3 h4 (ne_none hz ‹_›)) rfl hm)
      | skip
    have h5 : x.V.findV x.st (slotH x.hs 5) ≠ none := ne_none hz ‹_›
    have hm1 : μ ≠ 1 := (mask_test1 u.regs.rbx.toBitVec he.maskOK hbx).mp ‹_›
    refine lo_call (94, byteArrayName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 94) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8572#64) 4 := by
      rw [h14]; exact rdok_at he.ha 380 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      95 8572 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h94 : x.V.findV x.st (slotH x.hs 94) ≠ none := ne_none hz ‹_›
    refine lo_call (95, byteArrayMkName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 95) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8576#64) 4 := by
      rw [h14]; exact rdok_at he.ha 384 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      96 8576 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h95 : x.V.findV x.st (slotH x.hs 95) ≠ none := ne_none hz ‹_›
    refine lo_call (96, arrayName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 96) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8580#64) 4 := by
      rw [h14]; exact rdok_at he.ha 388 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      97 8580 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h96 : x.V.findV x.st (slotH x.hs 96) ≠ none := ne_none hz ‹_›
    refine lo_call (97, arrayMkName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 97) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8584#64) 4 := by
      rw [h14]; exact rdok_at he.ha 392 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      98 8584 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h97 : x.V.findV x.st (slotH x.hs 97) ≠ none := ne_none hz ‹_›
    refine lo_call (98, uint8Name) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 98) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8588#64) 4 := by
      rw [h14]; exact rdok_at he.ha 396 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      99 8588 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h98 : x.V.findV x.st (slotH x.hs 98) ≠ none := ne_none hz ‹_›
    refine lo_call (99, uint8OfNatName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 99) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8264#64) 4 := by
      rw [h14]; exact rdok_at he.ha 72 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      18 8264 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h99 : x.V.findV x.st (slotH x.hs 99) ≠ none := ne_none hz ‹_›
    refine lo_call (18, listName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 18) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8268#64) 4 := by
      rw [h14]; exact rdok_at he.ha 76 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      19 8268 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h18 : x.V.findV x.st (slotH x.hs 18) ≠ none := ne_none hz ‹_›
    refine lo_call (19, listNilName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 19) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8272#64) 4 := by
      rw [h14]; exact rdok_at he.ha 80 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      20 8272 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h19 : x.V.findV x.st (slotH x.hs 19) ≠ none := ne_none hz ‹_›
    refine lo_call (20, listConsName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (byte_in hm1 (by simp [byteSlots]))
      (by exact setw_slot x.hs 20) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8256#64) 4 := by
      rw [h14]; exact rdok_at he.ha 64 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      16 8256 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (byte_in hm1 (by simp [byteSlots])) (hz.mp ‹_›)) rfl hm)
      | exact (exit_end fun m hm => lo_back (f' := f) (b := true) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (by
        have hm4 : μ = 4 := (he.maskOK.resolve_left hm1).resolve_left
          ((mask_test2 u.regs.rbx.toBitVec he.maskOK hbx).mp ‹_›)
        rw [hm4, slotsOf_four]
        exact found_append (found_nat h3 h4 h5) (found_byte h94 h95 h96 h97 h98 h99 h18 h19 (ne_none hz ‹_›))) rfl hm)
      | skip
    have h20 : x.V.findV x.st (slotH x.hs 20) ≠ none := ne_none hz ‹_›
    have hm2 : μ = 2 := Decidable.not_not.mp
      (fun h => bit_ne ‹_› ((mask_test2 u.regs.rbx.toBitVec he.maskOK hbx).mpr h))
    refine lo_call (16, stringName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (by rw [hm2]; exact str_in (by simp [strSlots]))
      (by exact setw_slot x.hs 16) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8592#64) 4 := by
      rw [h14]; exact rdok_at he.ha 400 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      100 8592 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (by rw [hm2]; exact str_in (by simp [strSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h16 : x.V.findV x.st (slotH x.hs 16) ≠ none := ne_none hz ‹_›
    refine lo_call (100, stringOfByteArrayName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (by rw [hm2]; exact str_in (by simp [strSlots]))
      (by exact setw_slot x.hs 100) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    have hh : RdOK (u.regs.r14.toBitVec + 8280#64) 4 := by
      rw [h14]; exact rdok_at he.ha 88 4 (by rw [BitVec.add_assoc]; rfl) (by lia) (by lia)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslotH (S := u.regs.r14.toBitVec) (hs := x.hs)
      22 8280 (by xent) (by lia) rfl (by decide)) (fun rdS => ?_)
    xrun hk
    all_goals clear rdS
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (by rw [hm2]; exact str_in (by simp [strSlots])) (hz.mp ‹_›)) rfl hm)
      | skip
    have h100 : x.V.findV x.st (slotH x.hs 100) ≠ none := ne_none hz ‹_›
    refine lo_call (22, charOfNatName) he (by xtgt) (by exact hmid) (by exact midP_eq hmid) hfu (by rw [hm2]; exact str_in (by simp [strSlots]))
      (by exact setw_slot x.hs 22) hE ?_
    clear hmid hfu hz hsp h14 h15 hdf hkept hbp h12 h13 hbx hr0 hr8 hh hlen
    intro u f hmid hfu hz
    obtain ⟨hsp, h14, h15, hdf, hkept, hbp, h12, h13, hbx⟩ := id hmid
    have hlen := he.len
    have hr0 : RdOK u.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact he.stk.rd (j := 8) (n := 8) (by decide) (by decide) (by decide)
    have hr8 : RdOK (u.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, BitVec.sub_add_cancel]; simpa using he.stk.rd (j := 0) (n := 8) (by decide) (by decide) (by decide)
    simp only [MidP, Cells]
    delta EnvCells LitCell
    xrun hk
    all_goals first
      | exact (exit_end fun m hm => lo_back (f' := f) (b := false) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (found_false (by rw [hm2]; exact str_in (by simp [strSlots])) (hz.mp ‹_›)) rfl hm)
      | exact (exit_end fun m hm => lo_back (f' := f) (b := true) hmid rfl hdf rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hfu (by
        rw [hm2, slotsOf_two]
        exact found_append (found_append (found_nat h3 h4 h5) (found_byte h94 h95 h96 h97 h98 h99 h18 h19 h20))
          (found_str h16 h100 (ne_none hz ‹_›))) rfl hm)

/-- **`lit_ok` meets `litOkX` at every mask** (reservation 16: the pushed `rbx` and the call slot of `env_find`), from `env_find`'s
contract. -/
theorem litOk_meets_code {k : Nat} (hk : XInfixAt code k) (μ : Nat)
    (hfind : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find")) :
    (litOkX μ).Meets 16 (Kraken.Labels.label! "lit_ok") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
    | .entry => r_entry hk μ x R ra t hal hstk hdf hargs hacc hfind)
    .entry rfl rfl hmem

/-! ## One contract for every mask -/

/-- The ghost of a call: `litOkX`'s, and the mask. -/
structure MArgs where
  x : Args
  mask : Nat

/-- **`litOkX` with the mask as a ghost value**: the form that the knot's bridge refines. -/
def litOkC : Contract MArgs where
  pre c t := (litOkX c.mask).pre c.x t
  args c t := (litOkX c.mask).args c.x t
  acc c t := (litOkX c.mask).acc c.x t
  post c t s := (litOkX c.mask).post c.x t s
  res c t s := (litOkX c.mask).res c.x t s
  ends c t a s := (litOkX c.mask).ends c.x t a s

/-- `litOkX` at every mask gives `litOkC`. -/
theorem litOkC_of_X {d : Nat} {e : Int64} (h : ∀ μ, (litOkX μ).Meets d e) : litOkC.Meets d e :=
  fun c => h c.mask c.x

end Proof

end ConLecheX86.F2.Prove.F7.LitOk
