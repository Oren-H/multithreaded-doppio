import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.G2.ConsEnvKeep
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.ConsCtors

open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf

variable [XHost]

def b0 : Program := ⸨prog|
ib_cons_ctors:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq 48(%rbx), %rbp
  movl 0(%rbx), %r13d⸩

def b1 : Program := ⸨prog|
ib_cons_ctors__mem:
  testq %r13, %r13
  je ib_cons_ctors__done
  movl 16(%rbp), %r12d
  imulq $24, %r12, %r12
  addq 56(%rbx), %r12
  movl 20(%rbp), %eax
  movq %rax, 0(%rsp)⸩

def b2 : Program := ⸨prog|
ib_cons_ctors__ctor:
  cmpq $0, 0(%rsp)
  je ib_cons_ctors__next
  movl $64, %edi
  callq ib_alloc
  movq $5, 0(%rax)
  movl 0(%r12), %ecx
  movl %ecx, 8(%rax)
  movl 4(%r12), %ecx
  movl %ecx, 12(%rax)
  movq 16(%r12), %rcx
  movq %rcx, 16(%rax)
  movl 8(%r12), %ecx
  shlq $32, %rcx
  movl 12(%rbx), %edx
  orq %rdx, %rcx
  movq %rcx, 24(%rax)
  movl 0(%rbp), %ecx
  movq %rcx, 32(%rax)
  movq $0, 40(%rax)
  movq $0, 48(%rax)
  movq $0, 56(%rax)
  xorl %edi, %edi
  movq %rax, %rsi
  callq ib_crec_make
  movq %rax, %rdi
  callq ovl_push
  addq $24, %r12
  decq 0(%rsp)
  jmp ib_cons_ctors__ctor⸩

def b3 : Program := ⸨prog|
ib_cons_ctors__next:
  addq $40, %rbp
  decq %r13
  jmp ib_cons_ctors__mem⸩

def b4 : Program := ⸨prog|
ib_cons_ctors__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## Small facts -/

omit [XHost] in
theorem take_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ ROCells R ∗ Q) : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hin)) ?_
  xent

omit [XHost] in
theorem give_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) : m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hin))
  xent

omit [XHost] in
theorem take2_sat {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (hm : m ⊨ ROCells R ∗ Q) :
    m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q)) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take h1)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take h2))) ?_
  xent

omit [XHost] in
theorem give2_sat {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (hm : m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q))) :
    m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give h1))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give h2)))
  xent

omit [XHost] in
theorem take3_sat {R : RO} {a1 a2 a3 : BitVec 64} {r1 r2 r3 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (h3 : InRO R a3 r3) (hm : m ⊨ ROCells R ∗ Q) :
    m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ ((a3 ↦₆₄ᵣ* r3) ∗ (ROCells R ∗ Q))) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take h1)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take h2))) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left (ro_take h3)))) ?_
  xent

omit [XHost] in
theorem give3_sat {R : RO} {a1 a2 a3 : BitVec 64} {r1 r2 r3 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (h3 : InRO R a3 r3)
    (hm : m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ ((a3 ↦₆₄ᵣ* r3) ∗ (ROCells R ∗ Q)))) :
    m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give h1))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give h2)))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left (ro_give h3))))
  xent

omit [XHost] in
/-- The pushed cells given back to the stack area as bytes (the local cell already a region). -/
theorem weak_frame {A M0 Rest : SepProp} {a1 a2 a3 a4 a5 v1 v2 v3 v4 v5 : BitVec 64} :
    A ∗ (a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ (a3 ↦₆₄ v3) ∗ (a4 ↦₆₄ v4) ∗ (a5 ↦₆₄ v5) ∗ M0 ∗ Rest ⊢
      A ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ memRegion a5 8 ∗ M0 ∗ Rest :=
  sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _))))))

theorem ro_acc {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (hin : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := hin
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hacc.1.sub _ _ (by lia)
    · exact ih hacc.2 hc

omit [XHost] in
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
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e8]
  simp only [sepConj_assoc]

omit [XHost] in
theorem getD_of_lt {α : Type} [Inhabited α] {l : List α} {i : Nat} (hi : i < l.length) :
    l.getD i default = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

omit [XHost] in
theorem u32_toNat (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

omit [XHost] in
/-- A name that decodes is a NAME node (`ovl_push`'s fact). -/
theorem LiveNm.node {st : Store} {h : Handle} (hl : LiveNm st h) : ∃ v, st.node? h = some (.n v) := by
  unfold LiveNm at hl
  cases hn : st.node? h with
  | none =>
    have hv : st.viewN? h = none := by simp only [Store.viewN?, hn]
    rw [Store.decodeN, hv] at hl; cases hl
  | some nd =>
    cases nd with
    | n v => exact ⟨v, rfl⟩
    | _ =>
      have hv : st.viewN? h = none := by simp only [Store.viewN?, hn]
      rw [Store.decodeN, hv] at hl; cases hl

/-! ## The memory around the calls -/

/-- A pure fact at the front of the memory assertion, taken out. -/
theorem wpS_pure_mem {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
/-- The descriptor's 64 bytes as the stores write them (word 1 as two halves). -/
theorem desc_split (D : BitVec 64) :
    memRegion D 64 = memRegion D 8 ∗ (memRegion (D + 8#64) 4 ∗ (memRegion (D + 12#64) 4 ∗
      (memRegion (D + 16#64) 8 ∗ (memRegion (D + 24#64) 8 ∗ (memRegion (D + 32#64) 8 ∗
        (memRegion (D + 40#64) 8 ∗ (memRegion (D + 48#64) 8 ∗ memRegion (D + 56#64) 8))))))) := by
  have s1 := memRegion_split D 8 56 (by decide)
  have s2 := memRegion_split (D + 8#64) 4 52 (by decide)
  have s3 := memRegion_split (D + 12#64) 4 48 (by decide)
  have s4 := memRegion_split (D + 16#64) 8 40 (by decide)
  have s5 := memRegion_split (D + 24#64) 8 32 (by decide)
  have s6 := memRegion_split (D + 32#64) 8 24 (by decide)
  have s7 := memRegion_split (D + 40#64) 8 16 (by decide)
  have s8 := memRegion_split (D + 48#64) 8 8 (by decide)
  have e1 : D + BitVec.ofNat 64 8 = D + 8#64 := rfl
  have e2 : D + 8#64 + BitVec.ofNat 64 4 = D + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : D + 12#64 + BitVec.ofNat 64 4 = D + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : D + 16#64 + BitVec.ofNat 64 8 = D + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : D + 24#64 + BitVec.ofNat 64 8 = D + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : D + 32#64 + BitVec.ofNat 64 8 = D + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : D + 40#64 + BitVec.ofNat 64 8 = D + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : D + 48#64 + BitVec.ofNat 64 8 = D + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4; rw [e5] at s5; rw [e6] at s6; rw [e7] at s7
  rw [e8] at s8
  simp only [Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

variable (T : TierI)

/-! ## The model: the view, one constructor at a time -/

/-- The view's rest from member `i` on. -/
def restMV (p : BlockShape) (i : Nat) (fe : EnvV) : EnvV :=
  consBlockCtors p.nP (p.ctorGroups.drop i) fe

/-- The view's rest after member `i`'s constructor `j`. -/
def restV (p : BlockShape) (i j : Nat) (fe : EnvV) : EnvV :=
  consBlockCtors p.nP (p.ctorGroups.drop (i + 1))
    (consSumCtors p.nP (p.members.getD i default).cvT.name ((p.members.getD i default).ctors.drop j) fe)

/-- The CInfoH of member `i`'s constructor `j`. -/
def ctorCI (p : BlockShape) (i j : Nat) : CInfoH :=
  .ctorInfo ((p.members.getD i default).ctors.getD j default).1 p.nP
    ((p.members.getD i default).ctors.getD j default).2 (p.members.getD i default).cvT.name

omit [XHost] in
theorem restMV_succ (p : BlockShape) (i : Nat) (fe : EnvV) (hi : i < p.members.length) :
    restMV p i fe = restV p i 0 fe := by
  unfold restMV restV BlockShape.ctorGroups
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_map, getD_of_lt hi, List.drop_zero]
  rfl

omit [XHost] in
theorem restV_step (p : BlockShape) (i j : Nat) (fe : EnvV)
    (hj : j < (p.members.getD i default).ctors.length) :
    restV p i j fe = restV p i (j + 1) (fe.pushOvl (ctorCI p i j)) := by
  unfold restV ctorCI
  generalize p.members.getD i default = ms at hj ⊢
  rw [List.drop_eq_getElem_cons hj, getD_of_lt hj]
  rfl

omit [XHost] in
theorem restV_end (p : BlockShape) (i j : Nat) (fe : EnvV)
    (hj : (p.members.getD i default).ctors.length ≤ j) : restV p i j fe = restMV p (i + 1) fe := by
  unfold restV restMV
  rw [List.drop_eq_nil_of_le hj]
  rfl

omit [XHost] in
theorem restMV_end (p : BlockShape) (i : Nat) (fe : EnvV) (hi : p.members.length ≤ i) :
    restMV p i fe = fe := by
  unfold restMV
  rw [List.drop_eq_nil_of_le (by simpa [BlockShape.ctorGroups] using hi)]
  rfl

/-! ## The model: the T15 bumps still to come -/

/-- The constructors from member `i` on: the pushes, and so the T15 bumps, still to come at the members' head. -/
def restMN (p : BlockShape) (i : Nat) : Nat :=
  ((p.ctorGroups.drop i).map (fun cg => cg.2.length)).sum

/-- The pushes still to come after member `i`'s constructor `j`. -/
def restCN (p : BlockShape) (i j : Nat) : Nat :=
  restMN p (i + 1) + ((p.members.getD i default).ctors.length - j)

omit [XHost] in
theorem foldl_len_eq (cs : List (Handle × List (CValH × Nat))) (k : Nat) :
    cs.foldl (fun n cg => n + cg.2.length) k = k + (cs.map (fun cg => cg.2.length)).sum := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; lia

omit [XHost] in
theorem restMN_zero (p : BlockShape) :
    restMN p 0 = p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0 := by
  rw [foldl_len_eq, Nat.zero_add] <;> rfl

omit [XHost] in
theorem restMN_succ (p : BlockShape) (i : Nat) (hi : i < p.members.length) :
    restMN p i = restCN p i 0 := by
  unfold restCN restMN BlockShape.ctorGroups
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.map_cons, List.sum_cons, List.getElem_map,
    getD_of_lt hi, Nat.sub_zero]
  exact Nat.add_comm _ _

omit [XHost] in
theorem restCN_step (p : BlockShape) (i j : Nat) (hj : j < (p.members.getD i default).ctors.length) :
    restCN p i j = restCN p i (j + 1) + 1 := by
  unfold restCN; lia

omit [XHost] in
theorem restCN_end (p : BlockShape) (i j : Nat) (hj : (p.members.getD i default).ctors.length ≤ j) :
    restCN p i j = restMN p (i + 1) := by
  unfold restCN; lia

omit [XHost] in
theorem restMN_end (p : BlockShape) (i : Nat) (hi : p.members.length ≤ i) : restMN p i = 0 := by
  unfold restMN
  rw [List.drop_eq_nil_of_le (by simpa [BlockShape.ctorGroups] using hi)]
  rfl

omit [XHost] in
theorem repeat_succ_in {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x)); rw [ih]

/-! ## The cuts -/

/-- The stores of the descriptor (b2's instructions after `callq ib_alloc`, up to `xorl %edi, %edi`). -/
def bst : Program := ⸨prog|
ib_cons_ctors__st:
  movq $5, 0(%rax)
  movl 0(%r12), %ecx
  movl %ecx, 8(%rax)
  movl 4(%r12), %ecx
  movl %ecx, 12(%rax)
  movq 16(%r12), %rcx
  movq %rcx, 16(%rax)
  movl 8(%r12), %ecx
  shlq $32, %rcx
  movl 12(%rbx), %edx
  orq %rdx, %rcx
  movq %rcx, 24(%rax)
  movl 0(%rbp), %ecx
  movq %rcx, 32(%rax)
  movq $0, 40(%rax)
  movq $0, 48(%rax)
  movq $0, 56(%rax)⸩

/-- The 64 bytes at `D` as the stores need them. -/
def descRegions (D : BitVec 64) : SepProp :=
  memRegion D 8 ∗ (memRegion (D + 8#64) 4 ∗ (memRegion (D + 12#64) 4 ∗
      (memRegion (D + 16#64) 8 ∗ (memRegion (D + 24#64) 8 ∗ (memRegion (D + 32#64) 8 ∗
        (memRegion (D + 40#64) 8 ∗ (memRegion (D + 48#64) 8 ∗ memRegion (D + 56#64) 8)))))))

/-- The descriptor's eight words as the stores leave them: kind 5, the CS entry's word 0 (name | type << 32), its
word 2 (the lps list), nF << 32 | nP, the member's name, three zero words. -/
def descW (cw hdr e : List (BitVec 64)) : List (BitVec 64) :=
  [5#64, cw.getD 0 0#64, cw.getD 2 0#64,
    BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 1 0#64 >>> 0)) <<< 32 |||
      BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)),
    BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0)), 0#64, 0#64, 0#64]

omit [XHost] in
/-- The cells the stores leave, as the descriptor's words. -/
theorem desc_cells (D w0 w2 w3 w4 : BitVec 64) (F : SepProp) :
    ((D + 56#64) ↦₆₄ 0#64) ∗ ((D + 48#64) ↦₆₄ 0#64) ∗ ((D + 40#64) ↦₆₄ 0#64) ∗ ((D + 32#64) ↦₆₄ w4) ∗
      ((D + 24#64) ↦₆₄ w3) ∗ ((D + 16#64) ↦₆₄ w2) ∗ ((D + 12#64) ↦₃₂ BitVec.setWidth 32 (w0 >>> 32)) ∗
      ((D + 8#64) ↦₃₂ BitVec.setWidth 32 (w0 >>> 0)) ∗ (D ↦₆₄ 5#64) ∗ F ⊢
    (D ↦₆₄* [5#64, w0, w2, w3, w4, 0#64, 0#64, 0#64]) ∗ F := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, pointsTo64_halves (D + 8#64), BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.setWidth_ushiftRight_eq_extractLsb, sepConj_emp]
  xent

set_option maxHeartbeats 1000000 in
/-- **The descriptor stores** (the 17 instructions after `callq ib_alloc`), in a context of their own: from the
64 bytes at `D` and the three read-only records (the CS entry at r12, the MS entry at rbp, SHAPE at rbx) to the
descriptor `D ↦ descW cw hdr e`, the registers but rcx, rdx and the flags as they were. -/
theorem desc_stores {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (rest : Program)
    (s2 : MachineData) (D A12 Abp Abx : BitVec 64) (cw hdr e : List (BitVec 64)) (F : SepProp)
    (hD : s2.regs.rax.toBitVec = D) (h12 : s2.regs.r12.toBitVec = A12) (hbp : s2.regs.rbp.toBitVec = Abp)
    (hbx : s2.regs.rbx.toBitVec = Abx)
    (hcw : 2 < cw.length) (hhdr : 8 < hdr.length) (he : 4 < e.length)
    (hwr : WrOK D 64) (hrc : RdOK A12 (8 * cw.length)) (hrb : RdOK Abx (8 * hdr.length))
    (hre : RdOK Abp (8 * e.length))
    (hk : ∀ s3 : MachineData, s3.regs.rax = s2.regs.rax → s3.regs.rbx = s2.regs.rbx →
      s3.regs.rsp = s2.regs.rsp → s3.regs.rbp = s2.regs.rbp → s3.regs.r12 = s2.regs.r12 →
      s3.regs.r13 = s2.regs.r13 → s3.regs.r14 = s2.regs.r14 → s3.regs.r15 = s2.regs.r15 →
      s3.df = s2.df → Kept s2 s3 →
      wpS rest Q E s3 (SepProp.Satisfies ((D ↦₆₄* descW cw hdr e) ∗
        ((A12 ↦₆₄ᵣ* cw) ∗ ((Abp ↦₆₄ᵣ* e) ∗ ((Abx ↦₆₄ᵣ* hdr) ∗ F)))))) :
    wpS (bst.drop 1 ++ rest) Q E s2 (SepProp.Satisfies (descRegions D ∗
      ((A12 ↦₆₄ᵣ* cw) ∗ ((Abp ↦₆₄ᵣ* e) ∗ ((Abx ↦₆₄ᵣ* hdr) ∗ F))))) := by
  subst hD h12 hbp hbx
  simp only [bst, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  delta descRegions
  xstep
  exact wpS_conseq (fun m hm => Satisfies.mono (desc_cells _ _ _ _ _ _) hm)
    (hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩)

omit [XHost] in
theorem or_shl32 (u v : BitVec 32) :
    (BitVec.setWidth 64 u <<< 32 ||| BitVec.setWidth 64 v).toNat = v.toNat + 2 ^ 32 * u.toNat := by
  have hu := u.isLt
  have hv := v.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := u.toNat) (by lia), Nat.mod_eq_of_lt (a := v.toNat) (by lia),
    Nat.mod_eq_of_lt (a := u.toNat <<< 32) (by rw [Nat.shiftLeft_eq]; lia),
    ← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq]
  lia

omit [XHost] in
/-- Its handles are live. -/
theorem desc_live {st : Store} {p : BlockShape} {i j : Nat} (hlive : ShapeLive st p) (hi : i < p.members.length)
    (hj : j < (p.members.getD i default).ctors.length) : CInfoLive st (ctorCI p i j) := by
  unfold ctorCI
  have hms : p.members.getD i default ∈ p.members := by rw [getD_of_lt hi]; exact List.getElem_mem hi
  obtain ⟨hT, -, hcs⟩ := hlive.1 _ hms
  refine ⟨hcs _ ?_, hT.2.1⟩
  rw [getD_of_lt hj]
  exact List.getElem_mem hj

/-- The calls after the descriptor (b2's last 8 instructions). -/
def b2tail : Program := ⸨prog|
ib_cons_ctors__tl:
  xorl %edi, %edi
  movq %rax, %rsi
  callq ib_crec_make
  movq %rax, %rdi
  callq ovl_push
  addq $24, %r12
  decq 0(%rsp)
  jmp ib_cons_ctors__ctor⸩

end ConLecheX86.Prove.F11.G2.ConsCtors
