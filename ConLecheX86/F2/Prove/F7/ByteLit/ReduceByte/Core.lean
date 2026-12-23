import ConLecheX86.F2.Prove.F7.ByteLit.Callees
import ConLecheX86.F2.Prove.F7.ByteLit.Facts
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.M3b.Runs
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceByte
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The code -/

/-- `reduce_byte:` (30 instructions). -/
def b0 : Program := ⸨prog|
reduce_byte:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rsi, %r12
  movl 4(%r15,%rdi,4), %eax
  movl 8(%r15,%rdi,4), %ebp
  cmpb $4, 0(%r15,%rax,4)
  je reduce_byte__one
  movl 4(%r15,%rax,4), %ecx
  movl 8(%r15,%rax,4), %edi
  movl 8(%r15,%rcx,4), %edx
  cmpl 8600(%r14), %edx
  jne reduce_byte__none
  movq %r12, %rsi
  callq whnf
  cmpb $10, 0(%r15,%rax,4)
  jne reduce_byte__none
  cmpl $0, 12(%r15,%rax,4)
  je reduce_byte__none
  movl 8(%r15,%rax,4), %ebx
  movl %ebp, %edi
  movq %r12, %rsi
  callq whnf
  xorl %ebp, %ebp
  cmpb $9, 0(%r15,%rax,4)
  je reduce_byte__lit
  cmpl 8472(%r14), %eax
  jne reduce_byte__none
  jmp reduce_byte__get⸩

/-- `reduce_byte__lit:` (4 instructions). -/
def b1 : Program := ⸨prog|
reduce_byte__lit:
  movq $-1, %rbp
  testl $2048, 0(%r15,%rax,4)
  jne reduce_byte__get
  movq 8(%r15,%rax,4), %rbp⸩

/-- `reduce_byte__get:` (9 instructions). -/
def b2 : Program := ⸨prog|
reduce_byte__get:
  movl $4, %edi
  callq lit_ok
  testl %eax, %eax
  je reduce_byte__none
  xorl %edi, %edi
  cmpq 8(%r15,%rbx,4), %rbp
  jae reduce_byte__mk
  leaq 16(%r15,%rbx,4), %rcx
  movzbl (%rcx,%rbp), %edi⸩

/-- `reduce_byte__mk:` (2 instructions). -/
def b3 : Program := ⸨prog|
reduce_byte__mk:
  callq st_mk_natlit
  jmp reduce_byte__ret⸩

/-- `reduce_byte__one:` (18 instructions). -/
def b4 : Program := ⸨prog|
reduce_byte__one:
  movl 8(%r15,%rax,4), %edx
  cmpl 8596(%r14), %edx
  jne reduce_byte__none
  movl %ebp, %edi
  movq %r12, %rsi
  callq whnf
  cmpb $10, 0(%r15,%rax,4)
  jne reduce_byte__none
  cmpl $0, 12(%r15,%rax,4)
  je reduce_byte__none
  movl 8(%r15,%rax,4), %ebx
  movl $4, %edi
  callq lit_ok
  testl %eax, %eax
  je reduce_byte__none
  movq 8(%r15,%rbx,4), %rdi
  callq st_mk_natlit
  jmp reduce_byte__ret⸩

/-- `reduce_byte__none:` (1 instruction). -/
def b5 : Program := ⸨prog|
reduce_byte__none:
  xorl %eax, %eax⸩

/-- `reduce_byte__ret:` (4 instructions). -/
def b6 : Program := ⸨prog|
reduce_byte__ret:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-! ## The model's runs -/

section Runs

variable {k : KnotH} {fe : EnvV}

theorem view_run {α : Type} {h : H} {v : NodeE} {σ : RState} {f : NodeE → RM α}
    (hv : σ.store.viewE? h = some v) : (viewE h >>= f) σ = f v σ := by
  unfold viewE
  rm_simp [hv]

/-- The word 1 of a node, where it is a byte array literal. -/
theorem raw_byte {w s : Nat} {σ : RState} (hv : σ.store.viewE? w = some (.strLit s)) (hs : ¬ s < byteMark) :
    rawByteLitH? w σ = .ok (some (litKid s), σ) := by
  unfold rawByteLitH?
  rw [view_run hv]
  show (if s < byteMark then _ else _ : RM (Option H)) σ = _
  rw [ite_eq_right hs, litKid, ite_eq_right hs]; rfl

theorem raw_string {w s : Nat} {σ : RState} (hv : σ.store.viewE? w = some (.strLit s)) (hs : s < byteMark) :
    rawByteLitH? w σ = .ok (none, σ) := by
  unfold rawByteLitH?
  rw [view_run hv]
  show (if s < byteMark then _ else _ : RM (Option H)) σ = _
  rw [ite_eq_left hs]; rfl

theorem raw_none {w : Nat} {v : NodeE} {σ : RState} (hv : σ.store.viewE? w = some v) (hn : ∀ s, v ≠ .strLit s) :
    rawByteLitH? w σ = .ok (none, σ) := by
  unfold rawByteLitH?
  rw [view_run hv]
  cases v with
  | strLit s => exact absurd rfl (hn s)
  | _ => rfl

theorem idx_lit {w n : Nat} {σ : RState} (hv : σ.store.viewE? w = some (.natLit n)) :
    rawNatIdxH? fe w σ = .ok (some n, σ) := by
  unfold rawNatIdxH?
  rw [view_run hv]; rfl

theorem idx_const {w c us : Nat} {σ : RState} (hv : σ.store.viewE? w = some (.const c us)) :
    rawNatIdxH? fe w σ =
      .ok (if σ.store.viewLs? us = some [] ∧ wkIs fe c .natZeroName = true then some 0 else none, σ) := by
  unfold rawNatIdxH?
  rw [view_run hv]
  by_cases hl : σ.store.viewLs? us = some []
  · by_cases hc : wkIs fe c .natZeroName = true
    · rw [ite_eq_left ⟨hl, hc⟩]
      rm_simp [levelsNilQH, hl, hc]
    · rw [ite_eq_right (fun h => hc h.2)]
      rm_simp [levelsNilQH, hl, hc]
  · rw [ite_eq_right (fun h => hl h.1)]
    rm_simp [levelsNilQH, hl]

theorem idx_other {w : Nat} {v : NodeE} {σ : RState} (hv : σ.store.viewE? w = some v)
    (hnl : ∀ n, v ≠ .natLit n) (hnc : ∀ c us, v ≠ .const c us) : rawNatIdxH? fe w σ = .ok (none, σ) := by
  unfold rawNatIdxH?
  rw [view_run hv]
  cases v with
  | natLit n => exact absurd rfl (hnl n)
  | const c us => exact absurd rfl (hnc c us)
  | _ => rfl

/-- `ByteArray.size` of the bytes `t`. -/
def sizeRest (fe : EnvV) (t : Handle) : RM (Option H) := do
  if ← Red.byteLitH fe then do
    let x ← Red.bytesOf t
    let r ← mkNatLitHF2 x.size
    pure (some r)
  else pure none

def getRest (fe : EnvV) (t : Handle) (n : Nat) : RM (Option H) := do
  if ← Red.byteLitH fe then do
    let x ← Red.bytesOf t
    let r ← mkNatLitHF2 (ConLeche.byteGetAsNat x n)
    pure (some r)
  else pure none

/-- The arm of one argument. -/
def oneRest (k : KnotH) (fe : EnvV) (d b : Nat) : RM (Option H) := do
  let w ← k.whnf d b
  match ← rawByteLitH? w with
  | some t => sizeRest fe t
  | none => pure none

/-- The arm of two arguments. -/
def twoRest (k : KnotH) (fe : EnvV) (d a b : Nat) : RM (Option H) := do
  let w₁ ← k.whnf d a
  match ← rawByteLitH? w₁ with
  | some t => do
    let w₂ ← k.whnf d b
    match ← rawNatIdxH? fe w₂ with
    | some i => getRest fe t i
    | none => pure none
  | none => pure none

theorem one_eq {d e f b c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f b))
    (h1 : σ.store.viewE? f = some (.const c us)) (hl : σ.store.viewLs? us = some []) :
    reduceByteHF2 k fe d e σ =
      (if wkIs fe c .byteArraySizeName = true then oneRest k fe d b else pure none : RM (Option H)) σ := by
  unfold reduceByteHF2
  rw [view_run hv]; dsimp only; rw [view_run h1]; dsimp only
  have h2 : levelsNilQH us σ = .ok (true, σ) := by
    unfold levelsNilQH; rm_simp [hl]
  rw [ConLecheX86.Prove.F7.RM.bind_ok h2]
  rfl

theorem two_eq {d e f b g a c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f b))
    (h1 : σ.store.viewE? f = some (.app g a)) (h2 : σ.store.viewE? g = some (.const c us))
    (hl : σ.store.viewLs? us = some []) :
    reduceByteHF2 k fe d e σ =
      (if wkIs fe c .byteArrayGetAsNatName = true then twoRest k fe d a b else pure none : RM (Option H)) σ := by
  unfold reduceByteHF2
  rw [view_run hv]; dsimp only; rw [view_run h1]; dsimp only; rw [view_run h2]; dsimp only
  have h3 : levelsNilQH us σ = .ok (true, σ) := by
    unfold levelsNilQH; rm_simp [hl]
  rw [ConLecheX86.Prove.F7.RM.bind_ok h3]
  rfl

theorem one_none {d b w : Nat} {σ σ1 : RState} (hw : k.whnf d b σ = .ok (w, σ1))
    (hr : rawByteLitH? w σ1 = .ok (none, σ1)) : oneRest k fe d b σ = .ok (none, σ1) := by
  unfold oneRest
  rw [ConLecheX86.Prove.F7.RM.bind_ok hw, ConLecheX86.Prove.F7.RM.bind_ok hr]; rfl

theorem one_some {d b w t : Nat} {σ σ1 : RState} (hw : k.whnf d b σ = .ok (w, σ1))
    (hr : rawByteLitH? w σ1 = .ok (some t, σ1)) : oneRest k fe d b σ = sizeRest fe t σ1 := by
  unfold oneRest
  rw [ConLecheX86.Prove.F7.RM.bind_ok hw, ConLecheX86.Prove.F7.RM.bind_ok hr]

theorem two_none {d a b w : Nat} {σ σ1 : RState} (hw : k.whnf d a σ = .ok (w, σ1))
    (hr : rawByteLitH? w σ1 = .ok (none, σ1)) : twoRest k fe d a b σ = .ok (none, σ1) := by
  unfold twoRest
  rw [ConLecheX86.Prove.F7.RM.bind_ok hw, ConLecheX86.Prove.F7.RM.bind_ok hr]; rfl

theorem two_idx {d a b w t w2 : Nat} {i : Option Nat} {σ σ1 σ2 : RState} (hw : k.whnf d a σ = .ok (w, σ1))
    (hr : rawByteLitH? w σ1 = .ok (some t, σ1)) (hw2 : k.whnf d b σ1 = .ok (w2, σ2))
    (hi : rawNatIdxH? fe w2 σ2 = .ok (i, σ2)) :
    twoRest k fe d a b σ = (match i with | some n => getRest fe t n | none => pure none : RM (Option H)) σ2 := by
  unfold twoRest
  rw [ConLecheX86.Prove.F7.RM.bind_ok hw, ConLecheX86.Prove.F7.RM.bind_ok hr]
  show (k.whnf d b >>= _) σ1 = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok hw2, ConLecheX86.Prove.F7.RM.bind_ok hi]
  cases i <;> rfl

theorem bytes_run {t : Nat} {x : ByteArray} {σ : RState} (hb : σ.store.viewB? t = some x) :
    Red.bytesOf t σ = .ok (x, σ) := by
  simp [Red.bytesOf, Red.readS, hb, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem size_no {t : Nat} {σ σ1 : RState} (h : Red.byteLitH fe σ = .ok (false, σ1)) :
    sizeRest fe t σ = .ok (none, σ1) := by
  unfold sizeRest; rw [ConLecheX86.Prove.F7.RM.bind_ok h]; rfl

theorem get_no {t n : Nat} {σ σ1 : RState} (h : Red.byteLitH fe σ = .ok (false, σ1)) :
    getRest fe t n σ = .ok (none, σ1) := by
  unfold getRest; rw [ConLecheX86.Prove.F7.RM.bind_ok h]; rfl

theorem size_ok {t r : Nat} {x : ByteArray} {σ σ1 σ2 : RState} (h : Red.byteLitH fe σ = .ok (true, σ1))
    (hb : σ1.store.viewB? t = some x) (hm : mkNatLitHF2 x.size σ1 = .ok (r, σ2)) :
    sizeRest fe t σ = .ok (some r, σ2) := by
  unfold sizeRest
  rw [ConLecheX86.Prove.F7.RM.bind_ok h]
  show (Red.bytesOf t >>= _) σ1 = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok (bytes_run hb), ConLecheX86.Prove.F7.RM.bind_ok hm]; rfl

theorem get_ok {t n r : Nat} {x : ByteArray} {σ σ1 σ2 : RState} (h : Red.byteLitH fe σ = .ok (true, σ1))
    (hb : σ1.store.viewB? t = some x) (hm : mkNatLitHF2 (ConLeche.byteGetAsNat x n) σ1 = .ok (r, σ2)) :
    getRest fe t n σ = .ok (some r, σ2) := by
  unfold getRest
  rw [ConLecheX86.Prove.F7.RM.bind_ok h]
  show (Red.bytesOf t >>= _) σ1 = _
  rw [ConLecheX86.Prove.F7.RM.bind_ok (bytes_run hb), ConLecheX86.Prove.F7.RM.bind_ok hm]; rfl

/-- The byte at an index, on the list of the bytes. -/
theorem get_lt {x : ByteArray} {n : Nat} (h : n < x.data.toList.length) :
    ConLeche.byteGetAsNat x n = (x.data.toList[n]'h).toNat := by
  have h' : n < x.size := h
  unfold ConLeche.byteGetAsNat
  rw [dite_eq_left h']; rfl

theorem get_ge {x : ByteArray} {n : Nat} (h : x.data.toList.length ≤ n) : ConLeche.byteGetAsNat x n = 0 := by
  have h' : ¬ n < x.size := Nat.not_lt.mpr h
  unfold ConLeche.byteGetAsNat
  rw [dite_eq_right h']

end Runs

/-! ## What the code reads -/

theorem zext32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))

theorem tag_eq {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) {c : BitVec 8} (hh : BitVec.setWidth 8 (img.us.getD h 0#32) = c) :
    tagOf (.e v) = c.toNat := by rw [← viewE_tag8 hok hv]; exact congrArg _ hh

theorem tag_ne {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) {c : BitVec 8} (hh : (BitVec.setWidth 8 (img.us.getD h 0#32) == c) = false) :
    tagOf (.e v) ≠ c.toNat := by
  intro he
  have h2 : BitVec.setWidth 8 (img.us.getD h 0#32) = c := BitVec.eq_of_toNat_eq ((viewE_tag8 hok hv).trans he)
  rw [h2] at hh
  exact absurd hh (by simp)

theorem strLit_of_tag {v : NodeE} (h : tagOf (.e v) = 10) : ∃ s, v = .strLit s := by
  cases v <;> simp [tagOf] at h; exact ⟨_, rfl⟩

theorem natLit_of_tag {v : NodeE} (h : tagOf (.e v) = 9) : ∃ s, v = .natLit s := by
  cases v <;> simp [tagOf] at h; exact ⟨_, rfl⟩

/-- The fields of an application node and of a constant node, each half a handle below `2^32`. -/
theorem app_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f b : Handle}
    (hv : st.viewE? h = some (.app f b)) :
    img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 b ∧
      LiveE st f ∧ LiveE st b ∧ f < 2 ^ 32 ∧ b < 2 ^ 32 := by
  obtain ⟨-, -, hf, hb⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨-, hF, -⟩ := live_facts2 hok hv
  exact ⟨hF.1, hF.2, hf, hb, LiveE.lt32 hok.wf2 hf, LiveE.lt32 hok.wf2 hb⟩

/-- A compare of a name read from a constant node with a slot. -/
theorem wk_t {fe : EnvV} {c : Handle} {n : WkN} {v u : BitVec 32} (hu : u = BitVec.ofNat 32 c) (hc : c < 2 ^ 32)
    (hv : v.toNat = fe.wk.get n) (h : u = v) : wkIs fe c n = true := by
  show (c == fe.wk.get n) = true
  rw [beq_iff_eq, ← hv, ← h, hu, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt hc).symm

theorem wk_f {fe : EnvV} {c : Handle} {n : WkN} {v u : BitVec 32} (hu : u = BitVec.ofNat 32 c)
    (hv : v.toNat = fe.wk.get n) (h : (u == v) = false) : wkIs fe c n = false := by
  show (c == fe.wk.get n) = false
  rw [beq_eq_false_iff_ne] at h ⊢
  intro e
  apply h
  rw [hu, e, ← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end
end ConLecheX86.F2.Prove.F7.ReduceByte
