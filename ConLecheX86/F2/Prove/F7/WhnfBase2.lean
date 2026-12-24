import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The code (the version's pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
whnf:
  subq $1, 64(%r14)
  jb cl_exhausted
  movzbl (%r15,%rdi,4), %eax
  cmpl $3, %eax
  je whnf__easy
  cmpl $4, %eax
  jb whnf__tests
  cmpl $6, %eax
  jbe whnf__full⸩

def b0t : Program := ⸨prog|
whnf__tests:
  cmpl $7, %eax
  je whnf__easy
  cmpl $3, %eax
  je whnf__easy
  cmpl $2, %eax
  je whnf__easy
  cmpl $9, %eax
  je whnf__easy
  cmpl $10, %eax
  je whnf__easy⸩

def b0f : Program := ⸨prog|
whnf__full:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movq %rsi, %r12
  movl $0, %esi
  callq kr_x_get
  testl %eax, %eax
  jne whnf__ret
  cmpw $0, 2(%r15,%rbx,4)
  jne whnf__open
  movl %ebx, %edi
  movq %r12, %rsi
  xorl %edx, %edx
  callq wm_run
  testl %eax, %eax
  jne whnf__put⸩

/-- `whnf__open:` (1 instruction). -/
def b0o : Program := ⸨prog|
whnf__open:
  movl %ebx, %ebp⸩

def b1 : Program := ⸨prog|
whnf__loop:
  subq $2, 64(%r14)
  jb cl_exhausted
  movl %ebp, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core⸩

def b1w : Program := ⸨prog|
whnf__wc:
  movl %eax, %r13d
  cmpb $5, (%r15,%r13,4)
  jne whnf__unfold
  movl 4(%r15,%r13,4), %ecx
  cmpb $5, (%r15,%rcx,4)
  jne whnf__r1
  movl 4(%r15,%rcx,4), %ecx
  cmpb $4, (%r15,%rcx,4)
  jne whnf__unfold
  movl 12(%r15,%rcx,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne whnf__unfold
  movl 8(%r15,%rcx,4), %edx
  movzbl 20(%r15,%rdx,4), %edx
  andl $31, %edx
  subl $8, %edx
  jbe whnf__unfold⸩

def b1r : Program := ⸨prog|
whnf__rn:
  movl %r13d, %edi
  movq %r12, %rsi
  callq reduce_nat
  testq %rax, %rax
  je whnf__unfold
  movzbl (%r15,%rax,4), %ecx
  cmpl $9, %ecx
  je whnf__put
  cmpl $10, %ecx
  je whnf__put
  movl %eax, %ebp
  jmp whnf__loop⸩

def b2 : Program := ⸨prog|
whnf__unfold:
  movl %r13d, %edi
  movq %r12, %rdx
  callq whnf_core_ua
  testq %rax, %rax
  jne whnf__wc⸩

def b3 : Program := ⸨prog|
whnf__e1:
  movl %r13d, %eax⸩

def b4 : Program := ⸨prog|
whnf__put:
  movl %eax, %r13d
  movl %ebx, %edi
  movl $0, %esi
  movl %eax, %edx
  callq kr_x_put
  movl %r13d, %eax⸩

def b5 : Program := ⸨prog|
whnf__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b6 : Program := ⸨prog|
whnf__easy:
  movl %edi, %eax
  retq⸩

def b7 : Program := ⸨prog|
whnf__r1:
  cmpb $4, (%r15,%rcx,4)
  jne whnf__unfold
  movl 12(%r15,%rcx,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne whnf__unfold
  movl 8(%r15,%rcx,4), %edx
  cmpl 8212(%r14), %edx
  je whnf__rn
  cmpl 8596(%r14), %edx
  jne whnf__unfold
  jmp whnf__rn⸩

def code : Program := b0 ++ b0t ++ b0f ++ b0o ++ b1 ++ b1w ++ b1r ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-- A live expression node is not handle 0 and lies below `2^32`; its first three units lie inside the arena. -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, hend, h32⟩ := live_facts2 hok hv
  have hu : 3 ≤ (Node.e e).units := by
    unfold Node.units
    split
    · omega
    · have := two_le_words (Node.e e); omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, h32⟩

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  exact tagXu ht hlt

/-- The store's and the view's cells besides the arena. -/
def KRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem KCells_eq (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

/-- The same, with the arena's base named by the register that holds it (`b = B`). -/
theorem KCells_eq_at (V : KView) {S B b : BitVec 64} (x : KImg V) (hb : b = B) :
    KCells V S B x = X86WP.Heap.pointsToWords32 b x.img.us ∗ KRest V S B x := by
  subst hb
  exact KCells_eq V S b x

/-- The machine's easy test (the tag byte is one of 7 3 2 9 10) is the model's `isWhnfEasy`. -/
theorem easy_of_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : BitVec 32}
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = c)
    (hc : c = 7#32 ∨ c = 3#32 ∨ c = 2#32 ∨ c = 9#32 ∨ c = 10#32) : st.isWhnfEasy h = true := by
  rw [tag_val har hv] at ht
  subst ht
  unfold Store.isWhnfEasy
  rw [hv]
  cases e <;> simp [tagOf] at hc ⊢

theorem noteasy_of_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e)
    (h7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 7#32) = false)
    (h3 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 3#32) = false)
    (h2 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 2#32) = false)
    (h9 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 9#32) = false)
    (h10 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 10#32) = false) :
    st.isWhnfEasy h = false := by
  rw [tag_val har hv] at h7 h3 h2 h9 h10
  unfold Store.isWhnfEasy
  rw [hv]
  cases e <;> simp [tagOf] at h7 h3 h2 h9 h10 ⊢

/-- A tag between `E_CONST` (4) and `E_LAM` (6) is not one of `isWhnfEasy`'s. -/
theorem noteasy_of_range {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e)
    (h4 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32))).ult 4#32 = false)
    (h6 : (6#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32))) = false) :
    st.isWhnfEasy h = false := by
  rw [tag_val har hv] at h4 h6
  unfold Store.isWhnfEasy
  rw [hv]
  cases e <;> simp [tagOf, BitVec.ult] at h4 h6 ⊢

/-- A literal tag (9 natLit, 10 strLit) is `isLitH`'s `true`. -/
theorem lit_of_tag {σ : RState} {us : List (BitVec 32)} (har : ArenaOK2 σ.store us) {h : Nat} {e : NodeE}
    (hv : σ.store.viewE? h = some e) {c : BitVec 32}
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = c) (hc : c = 9#32 ∨ c = 10#32) :
    M3c.isLitH h σ = .ok (true, σ) := by
  rw [isLitH_run hv]
  rw [tag_val har hv] at ht
  subst ht
  cases e <;> simp [tagOf] at hc ⊢

theorem notlit_of_tag {σ : RState} {us : List (BitVec 32)} (har : ArenaOK2 σ.store us) {h : Nat} {e : NodeE}
    (hv : σ.store.viewE? h = some e)
    (h9 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 9#32) = false)
    (h10 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 10#32) = false) :
    M3c.isLitH h σ = .ok (false, σ) := by
  rw [isLitH_run hv]
  rw [tag_val har hv] at h9 h10
  cases e <;> simp [tagOf] at h9 h10 ⊢

end ConLecheX86.F2.Prove.F7.Whnf
