import ConLecheX86.F2.Prove.F11.G2.Forms
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IsRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.IsRec

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

def b0 : Program := ⸨prog|
ib_is_rec:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  movq %rsp, %rbp
  movl 0(%rdi), %edx
  movq %rdx, %rcx
  shlq $2, %rcx
  addq $15, %rcx
  shrq $4, %rcx
  shlq $4, %rcx
  addq $40, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rdx, 0(%rsp)
  movq %rdx, 8(%rsp)
  movq 56(%rdi), %rax
  movq %rax, 24(%rsp)
  movq 48(%rdi), %r12
  movq %r12, %rsi
  xorl %eax, %eax
  testq %rdx, %rdx
  je ib_is_rec__mem⸩

def b1 : Program := ⸨prog|
ib_is_rec__fill:
  movl 0(%rsi), %r8d
  movl %r8d, 32(%rsp,%rax,4)
  addq $40, %rsi
  incq %rax
  cmpq %rdx, %rax
  jne ib_is_rec__fill⸩

def b2 : Program := ⸨prog|
ib_is_rec__mem:
  cmpq $0, 8(%rsp)
  je ib_is_rec__no
  movl 16(%r12), %ebx
  imulq $24, %rbx, %rbx
  addq 24(%rsp), %rbx
  movl 20(%r12), %eax
  movq %rax, 16(%rsp)⸩

def b3 : Program := ⸨prog|
ib_is_rec__ctor:
  cmpq $0, 16(%rsp)
  je ib_is_rec__mnext
  movl 4(%rbx), %r13d⸩

def b4 : Program := ⸨prog|
ib_is_rec__pi:
  movl 0(%r15,%r13,4), %eax
  cmpb $7, %al
  jne ib_is_rec__cnext
  leaq 32(%rsp), %rdi
  movq 0(%rsp), %rsi
  movl 4(%r15,%r13,4), %edx
  movl 8(%r15,%r13,4), %r13d
  callq ib_mentions_any
  testl %eax, %eax
  jne ib_is_rec__yes
  jmp ib_is_rec__pi⸩

def b5 : Program := ⸨prog|
ib_is_rec__cnext:
  addq $24, %rbx
  movq 16(%rsp), %rax
  decq %rax
  movq %rax, 16(%rsp)
  jmp ib_is_rec__ctor⸩

def b6 : Program := ⸨prog|
ib_is_rec__mnext:
  addq $40, %r12
  movq 8(%rsp), %rax
  decq %rax
  movq %rax, 8(%rsp)
  jmp ib_is_rec__mem⸩

def b7 : Program := ⸨prog|
ib_is_rec__yes:
  movl $1, %eax
  jmp ib_is_rec__out
ib_is_rec__no:
  xorl %eax, %eax
ib_is_rec__out:
  movq %rbp, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-! ## The model, one member, constructor and binder at a time -/

section Model

variable (I : IndCtx RState)

/-- One constructor's test. -/
abbrev gC (names : List Handle) (c : CValH × Nat) : AM RState Bool :=
  @piDomsMentionAny RState I names coreWalkFuel c.1.type

/-- One member's test. -/
abbrev fM (names : List Handle) (ms : MemberShape) : AM RState Bool := ms.ctors.anyM (gC I names)

/-- The members from `i` on. -/
def restM (p : BlockShape) (i : Nat) : AM RState Bool := (p.members.drop i).anyM (fM I p.memberNames)

/-- Member `i`'s constructors from `j` on, then the members after `i`. -/
def restC (p : BlockShape) (i j : Nat) : AM RState Bool := do
  if ← ((p.members.getD i default).ctors.drop j).anyM (gC I p.memberNames) then pure true else restM I p (i + 1)

/-- The chain of member `i`'s constructor `j` at the node `e` with fuel `f`, then the rest. -/
def restP (p : BlockShape) (i j f : Nat) (e : Handle) : AM RState Bool := do
  if ← @piDomsMentionAny RState I p.memberNames f e then pure true else restC I p i (j + 1)

theorem anyM_cons {α : Type} (g : α → AM RState Bool) (a : α) (l : List α) :
    (a :: l).anyM g = (do if ← g a then pure true else l.anyM g) := by
  show (do match ← g a with | true => pure true | false => l.anyM g) = _
  congr 1; funext b; cases b <;> rfl

theorem restM_end (p : BlockShape) (i : Nat) (hi : p.members.length ≤ i) (σ : RState) :
    restM I p i σ = .ok (false, σ) := by
  unfold restM; rw [List.drop_eq_nil_of_le hi]; rfl

theorem restM_step (p : BlockShape) (i : Nat) (hi : i < p.members.length) : restM I p i = restC I p i 0 := by
  unfold restM restC
  rw [List.drop_eq_getElem_cons hi, anyM_cons, List.drop_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  rfl

theorem restC_end (p : BlockShape) (i j : Nat) (hj : (p.members.getD i default).ctors.length ≤ j) :
    restC I p i j = restM I p (i + 1) := by
  unfold restC; rw [List.drop_eq_nil_of_le hj]
  show (pure false >>= fun b => if b then pure true else restM I p (i + 1)) = _
  rw [pure_bind]; rfl

theorem restC_step (p : BlockShape) (i j : Nat) (hj : j < (p.members.getD i default).ctors.length) :
    restC I p i j = restP I p i j coreWalkFuel ((p.members.getD i default).ctors[j]).1.type := by
  unfold restC restP
  rw [List.drop_eq_getElem_cons hj, anyM_cons, bind_assoc]
  congr 1; funext b; cases b
  · rfl
  · show (pure true >>= fun b => if b then pure true else restM I p (i + 1)) = _
    rw [pure_bind]; rfl

end Model

section Tier

variable (T : TierI)

theorem st_bind_ok {α β : Type} (x : AM RState α) (k : α → AM RState β) (σ σ' : RState) (v : α)
    (h : x σ = .ok (v, σ')) : (x >>= k) σ = k v σ' := by
  show (x σ >>= fun p => k p.1 p.2) = _
  rw [h]; rfl

theorem getStore_ok (σ : RState) : @getStore RState T.I σ = .ok (σ.store, σ) := by
  show Except.ok (@IndCtx.store RState T.I σ, σ) = _
  rw [T.store_eq]

theorem tagOf_pi (e ty b : Handle) (σ : RState) (hv : σ.store.viewE? e = some (.forallE ty b)) :
    @Ind.tagOf RState T.I e σ = .ok (ETag.forallE, σ) := by
  unfold Ind.tagOf
  rw [st_bind_ok _ _ _ _ _ (getStore_ok T σ), hv]; rfl

theorem viewBind_pi (e ty b : Handle) (σ : RState) (hv : σ.store.viewE? e = some (.forallE ty b)) :
    @viewBind RState T.I e σ = .ok (some (ty, b), σ) := by
  unfold viewBind
  rw [st_bind_ok _ _ _ _ _ (getStore_ok T σ), hv]; rfl

theorem pdma_pi (names : List Handle) (f : Nat) (e ty b : Handle) (σ : RState)
    (hv : σ.store.viewE? e = some (.forallE ty b)) :
    @piDomsMentionAny RState T.I names (f + 1) e σ =
      (do if ← @mentionsAnyConst RState T.I names ty then pure true else @piDomsMentionAny RState T.I names f b) σ := by
  rw [@piDomsMentionAny.eq_def RState T.I]; dsimp only
  rw [st_bind_ok _ _ _ _ _ (tagOf_pi T e ty b σ hv)]
  show (do
      match ← @viewBind RState T.I e with
      | none => @failDanglingE RState Bool
      | some (ty, b) =>
        if ← @mentionsAnyConst RState T.I names ty then pure true else @piDomsMentionAny RState T.I names f b) σ = _
  rw [st_bind_ok _ _ _ _ _ (viewBind_pi T e ty b σ hv)]

theorem pdma_other (names : List Handle) (f : Nat) (e : Handle) (v : NodeE) (σ : RState)
    (hv : σ.store.viewE? e = some v) (hne : ∀ ty b, v ≠ .forallE ty b) :
    @piDomsMentionAny RState T.I names (f + 1) e σ = .ok (false, σ) := by
  rw [@piDomsMentionAny.eq_def RState T.I]; dsimp only
  have ht : ∃ g, @Ind.tagOf RState T.I e σ = .ok (g, σ) ∧ g ≠ ETag.forallE := by
    unfold Ind.tagOf
    rw [st_bind_ok _ _ _ _ _ (getStore_ok T σ), hv]
    cases v with
    | forallE ty b => exact absurd rfl (hne ty b)
    | natLit _ => exact ⟨_, rfl, by decide⟩
    | strLit _ => exact ⟨_, rfl, by decide⟩
    | _ => exact ⟨_, rfl, by decide⟩
  obtain ⟨g, hg, hne'⟩ := ht
  rw [st_bind_ok _ _ _ _ _ hg]
  have : (g == ETag.forallE) = false := by cases g <;> first | rfl | exact absurd rfl hne'
  rw [this]; rfl

end Tier

section Steps

variable (T : TierI)

theorem st_bind_congr {α β : Type} (x y : AM RState α) (k : α → AM RState β) (σ : RState)
    (h : x σ = y σ) : (x >>= k) σ = (y >>= k) σ := by
  show (x σ >>= fun p => k p.1 p.2) = (y σ >>= fun p => k p.1 p.2)
  rw [h]

/-- A node that is not a `forallE`: the chain ends, on to the next constructor. -/
theorem restP_other (p : BlockShape) (i j f : Nat) (e : Handle) (v : NodeE) (σ : RState)
    (hv : σ.store.viewE? e = some v) (hne : ∀ ty b, v ≠ .forallE ty b) :
    restP T.I p i j (f + 1) e σ = restC T.I p i (j + 1) σ := by
  unfold restP
  rw [st_bind_ok _ _ _ _ _ (pdma_other T _ f e v σ hv hne)]; rfl

/-- A `forallE` whose domain mentions a member: the answer `true`. -/
theorem restP_true (p : BlockShape) (i j f : Nat) (e ty b : Handle) (σ σ1 : RState)
    (hv : σ.store.viewE? e = some (.forallE ty b))
    (hm : @mentionsAnyConst RState T.I p.memberNames ty σ = .ok (true, σ1)) :
    restP T.I p i j (f + 1) e σ = .ok (true, σ1) := by
  unfold restP
  rw [st_bind_congr _ _ _ _ (pdma_pi T _ f e ty b σ hv), bind_assoc, st_bind_ok _ _ _ _ _ hm]
  rfl

/-- A `forallE` whose domain does not: on to its body. -/
theorem restP_false (p : BlockShape) (i j f : Nat) (e ty b : Handle) (σ σ1 : RState)
    (hv : σ.store.viewE? e = some (.forallE ty b))
    (hm : @mentionsAnyConst RState T.I p.memberNames ty σ = .ok (false, σ1)) :
    restP T.I p i j (f + 1) e σ = restP T.I p i j f b σ1 := by
  unfold restP
  rw [st_bind_congr _ _ _ _ (pdma_pi T _ f e ty b σ hv), bind_assoc, st_bind_ok _ _ _ _ _ hm]
  rfl

end Steps

/-! ## Small facts -/

/-- The frame below the four pushes: `40 + 16 ⌈4k/16⌉` bytes (`rcx` of the entry). -/
def frF (k : Nat) : Nat := 40 + 16 * ((4 * k + 15) / 16)

/-- The u32 slots of the names buffer `[rsp + 32, rsp + frF k)`. -/
def capN (k : Nat) : Nat := 2 + 4 * ((4 * k + 15) / 16)

theorem frF_eq (k : Nat) : frF k = 32 + 4 * capN k := by unfold frF capN; lia

theorem k_le_cap (k : Nat) : k + 2 ≤ capN k := by unfold capN; lia

theorem frF_mod (k : Nat) : frF k % 16 = 8 := by unfold frF; lia

theorem getD_of_lt {α : Type} [Inhabited α] {l : List α} {i : Nat} (hi : i < l.length) :
    l.getD i default = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

theorem pointsTo32_memRegion' (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

/-- u32 cells are an owned region. -/
theorem words32_memRegion (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil =>
    simp only [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact fun _ h => h
  | cons v vs ih =>
    simp only [X86WP.Heap.pointsToWords32_cons, List.length_cons] at h ⊢
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia, memRegion_split _ 4 _ (by lia)]
    exact sepConj_mono (pointsTo32_memRegion' _ _) (ih (L + 4#64) (by lia))

theorem take_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ ROCells R ∗ Q) : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hin)) ?_
  xent

theorem give_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) : m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hin))
  xent

theorem ro_acc [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (hin : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := hin
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hacc.1.sub _ _ (by lia)
    · exact ih hacc.2 hc

theorem u32_toNat (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

/-- **The stack area at the four pushed words** (`[r - 32, r)`). -/
theorem frame4 {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
      (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 32) h, show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + 8))) = r - 32#64 := rfl
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r.toNat - (8 + (8 + (8 + 8))) - lo.toNat = (r - 32#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5]
  simp only [sepConj_assoc]

/-! ## The cuts -/

section Cuts

variable [XHost] (T : TierI)

abbrev kk (a : IArgs T ShA) : Nat := a.a.p.members.length
abbrev nC (a : IArgs T ShA) (i : Nat) : Nat := (a.a.p.members.getD i default).ctors.length

/-- The ghost of a loop head: the SHAPE header, the model state, the image, the fuel word. -/
structure G where
  hdr : List (BitVec 64)
  σ : RState
  x : KImg T.V
  φ : Nat

inductive Cut (T : TierI)
  | entry
  /-- the fill loop before name `j` -/
  | fill (g : G T) (j : Nat)
  /-- the members' loop before member `i` -/
  | mem (g : G T) (i : Nat)
  /-- member `i`'s constructors' loop before constructor `j` (`e` the MS words) -/
  | ctor (g : G T) (i j : Nat) (e : List (BitVec 64))
  /-- constructor `j`'s Π chain at the node `nd` with the model's fuel `f` -/
  | pi (g : G T) (i j f nd : Nat) (e : List (BitVec 64))

/-- The four pushed words and the return cell, above the base pointer `b` (`rbp`). -/
def Top (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 32#64) ↦₆₄ ra.toBitVec) ∗ ((b + 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (b ↦₆₄ t.regs.r13.toBitVec)

/-- A loop head's memory: the pushed words, the frame's words `[rsp]` (k), `c8` `[rsp + 8]`, `c16` `[rsp + 16]`,
`[rsp + 24]` (the CS array), the buffer `buf` at `rsp + 32`, the contract's cells. -/
def Fr (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (c8 c16 buf : SepProp) :
    SepProp :=
  Top ra t s.regs.rbp.toBitVec ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (kk T a)) ∗ c8 ∗ c16 ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ConLecheX86.Prove.F11.G2.shCtors g.hdr) ∗ buf ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The names buffer after the fill: the `k` names, then the rest of the frame. -/
def Buf (a : IArgs T ShA) (b : BitVec 64) : SepProp :=
  IbList (b + 32#64) (u32s a.a.p.memberNames) ∗
    memRegion (b + BitVec.ofNat 64 (32 + 4 * kk T a)) (4 * (capN (kk T a) - kk T a))

/-- The facts of every loop head. -/
def Com (a : IArgs T ShA) (t s : MachineData) (g : G T) : Prop :=
  s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 32#64 ∧
    s.regs.rbp.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 (frF (kk T a)) ∧
    s.regs.rsp.toBitVec.toNat + 32 + frF (kk T a) = t.regs.rsp.toBitVec.toNat ∧
    a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (isRecC T).args a s0 ∧ (isRecC T).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    KRep T.V a.fe g.x g.σ ∧ KGeom T.V a.x g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

/-- Member `i`'s MS words `e` and its constructors' CS entries. -/
def MsE (a : IArgs T ShA) (g : G T) (i : Nat) (e : List (BitVec 64)) : Prop :=
  InRO a.a.R (MsAddr g.hdr i) e ∧ e.length = 5 ∧ (hi32 e 2).toNat = nC T a i ∧
    ∀ j (hj : j < nC T a i), CsIn a.a.R a.a.b (CsAddr g.hdr e j) ((a.a.p.members.getD i default).ctors[j])

def FillR (a : IArgs T ShA) (t s : MachineData) (g : G T) (j : Nat) : Prop :=
  Com T a t s g ∧ g.σ = a.σ ∧ g.x = a.x ∧ g.φ = a.φ ∧ j < kk T a ∧
    s.regs.rax.toBitVec.toNat = j ∧ s.regs.rdx.toBitVec.toNat = kk T a ∧ s.regs.rsi.toBitVec = MsAddr g.hdr j ∧
    s.regs.r12.toBitVec = MsAddr g.hdr 0

/-- The names buffer during the fill: `capN k` u32 slots at `b + 32`, the first `j` the names. -/
def FillBuf (a : IArgs T ShA) (b : BitVec 64) (j : Nat) : SepProp :=
  ∃∗ vs : List (BitVec 32), ⌜vs.length = capN (kk T a) ∧ vs.take j = u32s (a.a.p.memberNames.take j)⌝ ∗
    X86WP.Heap.pointsToWords32 (b + 32#64) vs

def MemR (a : IArgs T ShA) (t s : MachineData) (g : G T) (i : Nat) : Prop :=
  Com T a t s g ∧ i ≤ kk T a ∧ s.regs.r12.toBitVec = MsAddr g.hdr i ∧
    @blockIsRec RState T.I a.a.p a.σ = restM T.I a.a.p i g.σ

def CtorR (a : IArgs T ShA) (t s : MachineData) (g : G T) (i j : Nat) (e : List (BitVec 64)) : Prop :=
  Com T a t s g ∧ i < kk T a ∧ s.regs.r12.toBitVec = MsAddr g.hdr i ∧ MsE T a g i e ∧ j ≤ nC T a i ∧
    s.regs.rbx.toBitVec = CsAddr g.hdr e j ∧
    @blockIsRec RState T.I a.a.p a.σ = restC T.I a.a.p i j g.σ

def PiR (a : IArgs T ShA) (t s : MachineData) (g : G T) (i j f nd : Nat) (e : List (BitVec 64)) : Prop :=
  Com T a t s g ∧ i < kk T a ∧ s.regs.r12.toBitVec = MsAddr g.hdr i ∧ MsE T a g i e ∧ j < nC T a i ∧
    s.regs.rbx.toBitVec = CsAddr g.hdr e j ∧ s.regs.r13.toBitVec.toNat = nd ∧ LiveE g.σ.store nd ∧
    nd < 3 * f ∧ @blockIsRec RState T.I a.a.p a.σ = restP T.I a.a.p i j f nd g.σ

def cuts (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_is_rec" | .fill .. => "ib_is_rec__fill" | .mem .. => "ib_is_rec__mem"
    | .ctor .. => "ib_is_rec__ctor" | .pi .. => "ib_is_rec__pi"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (isRecC T).args a s ∧ (isRecC T).acc a s
    | .fill g j => fun s => FillR T a t s g j
    | .mem g i => fun s => MemR T a t s g i
    | .ctor g i j e => fun s => CtorR T a t s g i j e
    | .pi g i j f nd e => fun s => PiR T a t s g i j f nd e
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((isRecC T).pre a t.noMem ∗ R))
    | .fill g j => fun s => SepProp.Satisfies (Fr T a R ra t s g
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (kk T a)) (memRegion (s.regs.rsp.toBitVec + 16#64) 8)
        (FillBuf T a s.regs.rsp.toBitVec j))
    | .mem g i => fun s => SepProp.Satisfies (Fr T a R ra t s g
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (kk T a - i)) (memRegion (s.regs.rsp.toBitVec + 16#64) 8)
        (Buf T a s.regs.rsp.toBitVec))
    | .ctor g i j _ => fun s => SepProp.Satisfies (Fr T a R ra t s g
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (kk T a - i))
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (nC T a i - j)) (Buf T a s.regs.rsp.toBitVec))
    | .pi g i j _ _ _ => fun s => SepProp.Satisfies (Fr T a R ra t s g
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (kk T a - i))
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (nC T a i - j)) (Buf T a s.regs.rsp.toBitVec))
  meas
    | .entry => fun _ => 2 ^ 200
    | .fill _ j => fun _ => (kk T a + 1) * 2 ^ 70 + (kk T a - j)
    | .mem _ i => fun _ => (kk T a - i) * 2 ^ 70
    | .ctor _ i j _ => fun _ => (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + (2 ^ 34 - 1)
    | .pi _ i j _ nd _ => fun _ => (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + nd

end Cuts

end ConLecheX86.F2.Prove.F11.G2.IsRec
