import ConLecheX86.Prove.PinsC16.DumpLemmas
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Rules.Window
import Kraken.X64.Parser
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.PinsC16.Dump
open ConLecheX86.Prove.Pins

def b0 : Program := ⸨prog|
pn_dump:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %r12
  movq %rdx, %rbp
  movq %rsi, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  movl $47, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $47, %rdx
  movl $16, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $63, %rdx
  movl $14, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rbx
  leaq 864(%r14), %rax
  movq (%rax), %rdi
  movq 8(%rax), %rsi
  callq st_intern_str
  movq %rax, 0(%r12)
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $77, %rdx
  movl $16, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $93, %rdx
  movl $16, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $109, %rdx
  movl $19, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_sarr
  movq %rax, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $128, %rdx
  movl $17, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_sarr
  movq %rax, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $145, %rdx
  movl $20, %ecx
  callq pn_lit
  movq %rax, %rbx
  cmpb $93, (%rbx)
  je pn_dump__resend⸩

def b1 : Program := ⸨prog|
pn_dump__res:
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $165, %rdx
  movl $6, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $171, %rdx
  movl $12, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_sarr
  movq %rax, %rbx
  cmpb $44, 1(%rbx)
  jne pn_dump__reslast
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $183, %rdx
  movl $3, %ecx
  callq pn_lit
  movq %rax, %rbx
  jmp pn_dump__res⸩

def b2 : Program := ⸨prog|
pn_dump__reslast:
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $186, %rdx
  movl $2, %ecx
  callq pn_lit
  movq %rax, %rbx⸩

def b3 : Program := ⸨prog|
pn_dump__resend:
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $188, %rdx
  movl $11, %ecx
  callq pn_lit
  movq %rax, %rbx
  xorl %r13d, %r13d⸩

def b4 : Program := ⸨prog|
pn_dump__op:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  movq %r13, %rcx
  callq pn_op
  movq %rax, %rbx
  addq $1, %r13
  cmpq $11, %r13
  je pn_dump__opend
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $183, %rdx
  movl $3, %ecx
  callq pn_lit
  movq %rax, %rbx
  jmp pn_dump__op⸩

def b5 : Program := ⸨prog|
pn_dump__opend:
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_dump__lits(%rip), %rdx
  addq $199, %rdx
  movl $6, %ecx
  callq pn_lit
  cmpq %rbp, %rax
  jne cl_exhausted
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

variable [XHost]

/-! ## The frame -/

omit [XHost] in
theorem room_call (r : BitVec 64) {G d : Nat} (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 G) G =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - BitVec.ofNat 64 d) d ∗
        memRegion (r - BitVec.ofNat 64 G) (G - 8 - d)) := by
  rw [memRegion_split_top (n := 8) (by lia) hG]
  have e1 : r - BitVec.ofNat 64 G = (r - 8#64) - BitVec.ofNat 64 (G - 8) := by
    have : BitVec.ofNat 64 G = BitVec.ofNat 64 (G - 8) + 8#64 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel (by lia)]
    rw [this]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, memRegion_split_top (r := r - 8#64) (n := d) (d := G - 8) (by lia) (by lia)]

theorem stack_call {r : BitVec 64} {G d : Nat} (hd : 8 + d ≤ G) (hG : G < 2 ^ 64)
    (hr : X86WP.RdOK (r - BitVec.ofNat 64 G) G) (hw : X86WP.WrOK (r - BitVec.ofNat 64 G) G) :
    StackAt d (r - 8#64) := by
  have ho : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - 8 - d := by
    have e : (r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G) = BitVec.ofNat 64 (G - 8 - d) := by
      have : BitVec.ofNat 64 G = BitVec.ofNat 64 (G - 8 - d) + BitVec.ofNat 64 d + 8#64 := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1; lia
      rw [this]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat]; lia
  exact ⟨hr.within (by lia), hw.within (by lia)⟩

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (k : X86WP.wpS p Q E s (SepProp.Satisfies P')) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  X86WP.wpS_conseq (fun _ hm => SepProp.Satisfies.mono h hm) k

omit [XHost] in
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

omit [XHost] in
theorem kept_trans {t s' : MachineData} (h1 h2 : Kept t s') (s : MachineData := t) : Kept t s' :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
theorem sat_ex2 {α β : Type} {A B F : SepProp} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, C a b) ∗ F)) : ∃ a b, m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  exact ⟨a, b, h, hh, hk⟩

theorem wpS_ex2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {C : α → β → SepProp}
    (h : ∀ a b, wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hm'⟩ := sat_ex2 hm; h a b m hm'

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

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

theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

theorem off_add2 (p : BitVec 64) (c n : Nat) : p + BitVec.ofNat 64 c + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (c + n) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

abbrev litsA : BitVec 64 := (Kraken.Labels.label! "pn_dump__lits").toBitVec

/-! ## The calls -/

theorem slot_eq {g : DumpG} (hg : DumpOK g) : g.slot = [g.slot.getD 0 0, g.slot.getD 1 0] := by
  have hl := hg.2.1
  match g.slot, hl with
  | [a, b], _ => rfl

theorem dumpAcc_keep {S W : BitVec 64} {g g' : DumpG} (hk : DumpKeep g g') (h : DumpAcc S W g) :
    DumpAcc S W g' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, hp⟩ := h
  refine ⟨⟨a1, a2, a3, a4, a5, ?_, a7, a8⟩, hp⟩
  simp only [envOf, DumpKeep] at a6 hk ⊢
  rw [hk.1, hk.2.2]; exact a6

theorem wpS_open3b {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B X F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ (X ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ X) ∗ F))) := by
  rw [sepConj_assoc (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) X F]
  exact wpS_open3 h

/-- The ghost of the readers' cells from their `Env`. -/
def gOf (e : Env) : DumpG := ⟨e.scr, e.slot, e.sbase, e.sbuf, e.lr, e.cap⟩

omit [XHost] in
theorem envOf_gOf {W : BitVec 64} {e : Env} (h : e.W = W) : envOf W (gOf e) = e := by
  cases e; simp only [envOf, gOf] at h ⊢; rw [h]

/-! ## The cuts -/

/-! ## Helpers of the regions -/

omit [XHost] in
theorem off_succ (p : BitVec 64) (a : Nat) : p + BitVec.ofNat 64 a + 1#64 = p + BitVec.ofNat 64 (a + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The op loop's helpers -/

omit [XHost] in
theorem r13_lt {v : BitVec 64} {j : Nat} (h : (v + 1#64 == 11#64) = false) (hv : v.toNat = j) (hj : j < 11) :
    j + 1 < 11 := by
  have hne : v + 1#64 ≠ 11#64 := by simpa using h
  rcases Nat.lt_or_ge (j + 1) 11 with h1 | h1
  · exact h1
  · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, hv, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem r13_eq {v : BitVec 64} {j : Nat} (h : v + 1#64 = 11#64) (hv : v.toNat = j) (hj : j < 11) : j + 1 = 11 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, hv, BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
theorem r13_succ {v : BitVec 64} {j : Nat} (hv : v.toNat = j) (hj : j + 1 < 11) : (v + 1#64).toNat = j + 1 := by
  simp only [BitVec.toNat_add, hv, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem ofNat_inj {a b : Nat} (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

omit [XHost] in
theorem getD_app_lt {α : Type} (l l' : List α) (d : α) {i : Nat} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [XHost] in
theorem getD_app_len {α : Type} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

/-- The record after op object `j`: the earlier blocks kept, block `j` new. -/
theorem blocks_snoc {rws rws' : List (BitVec 64)} {hs : List OpH} {oh : OpH} {j : Nat} (hj : j < 11)
    (hhl : hs.length = j)
    (hblk : ∀ i, i < j → OpBlockOK rws (opBlock (fieldAt.getD i 0)) (hs.getD i default).pin
      (hs.getD i default).proofs (hs.getD i default).typePins)
    (hblk' : OpBlockOK rws' (opBlock (fieldAt.getD j 0)) oh.pin oh.proofs oh.typePins)
    (hother : ∀ q, (q < opBlock (fieldAt.getD j 0) ∨ opBlock (fieldAt.getD j 0) + 16 ≤ q) →
      rws'.getD q 0 = rws.getD q 0) :
    ∀ i, i < j + 1 → OpBlockOK rws' (opBlock (fieldAt.getD i 0)) ((hs ++ [oh]).getD i default).pin
      ((hs ++ [oh]).getD i default).proofs ((hs ++ [oh]).getD i default).typePins := by
  intro i hi
  rcases Nat.lt_or_ge i j with h | h
  · rw [getD_app_lt hs [oh] default (by lia)]
    refine opBlockOK_congr (hblk i h) (fun q h1 h2 => hother q ?_)
    have hne := field_ne i (by lia) j hj (by lia)
    unfold opBlock at h1 h2 ⊢
    lia
  · have e : i = hs.length := by lia
    rw [e, getD_app_len]
    rw [hhl]; exact hblk'

omit [XHost] in
theorem names_snoc {hs : List OpH} {oh : OpH} {o : POp} {j : Nat} (hhl : hs.length = j)
    (hnames : ∀ i, i < j → (hs.getD i default).op = opNameAt.getD i "") (hoh : oh.op = o.op)
    (hon : o.op = opNameAt.getD j "") :
    ∀ i, i < j + 1 → ((hs ++ [oh]).getD i default).op = opNameAt.getD i "" := by
  intro i hi
  rcases Nat.lt_or_ge i j with h | h
  · rw [getD_app_lt hs [oh] default (by lia)]; exact hnames i h
  · have e : i = hs.length := by lia
    rw [e, getD_app_len, hoh, hon, hhl]

omit [XHost] in
theorem frame_regions (r : BitVec 64) {G : Nat} (hG : G + 40 < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 (G + 40)) (G + 40) =
      memRegion (r - BitVec.ofNat 64 G) G ∗ memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
        memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
  have e0 : r + 40#64 - BitVec.ofNat 64 (G + 40) = r - BitVec.ofNat 64 G := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : r - BitVec.ofNat 64 G + BitVec.ofNat 64 G = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : ∀ (a : BitVec 64) (k : Nat), 8 + k ≤ 2 ^ 64 →
      memRegion a (8 + k) = memRegion a 8 ∗ memRegion (a + 8#64) k := fun a k hk => memRegion_split a 8 k hk
  rw [e0, memRegion_split _ G 40 (by lia), e1, h8 r 32 (by lia), h8 (r + 8#64) 24 (by lia),
    h8 (r + 8#64 + 8#64) 16 (by lia), h8 (r + 8#64 + 8#64 + 8#64) 8 (by lia)]
  have a2 : r + 8#64 + 8#64 = r + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : r + 16#64 + 8#64 = r + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : r + 24#64 + 8#64 = r + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2, a3, a4]

end ConLecheX86.Prove.PinsC16.Dump
