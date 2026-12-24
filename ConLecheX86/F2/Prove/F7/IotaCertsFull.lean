import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.Certs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
iota_certs_full:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rcx, 0(%rsp)
    movl %edi, %edi
    movq %rdi, 8(%rsp)
    movq %rsi, %rbx
    movq %rdx, %rbp
    xorl %r12d, %r12d
    xorl %r13d, %r13d⸩

def b1 : Program := ⸨prog|
iota_certs_full__loop:
    cmpq %rbp, %r12
    je iota_certs_full__true
    movq 8(%rsp), %rax
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne iota_certs_full__notpi
    movl 8(%r15,%rax,4), %edx
    movq %rdx, 8(%rsp)
    movl 4(%r15,%rax,4), %edi
    leaq (%rbx,%r12,4), %rsi
    movq %r12, %rdx
    subq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_list
    movl %eax, %eax
    movq %rax, 16(%rsp)
    movl (%rbx,%r12,4), %edi
    xorl %esi, %esi
    movq 0(%rsp), %rdx
    callq infer
    movl %eax, %edi
    movq 16(%rsp), %rsi
    movq 0(%rsp), %rdx
    callq defeq
    testl %eax, %eax
    je iota_certs_full__false
    addq $1, %r12
    jmp iota_certs_full__loop⸩

def b2 : Program := ⸨prog|
iota_certs_full__notpi:
    cmpl $1, %ecx
    jne iota_certs_full__false
    cmpq %r13, %r12
    je iota_certs_full__false
    movl %eax, %edi
    leaq (%rbx,%r12,4), %rsi
    movq %r12, %rdx
    subq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_list
    movl %eax, %eax
    movq %rax, 8(%rsp)
    movq %r12, %r13
    jmp iota_certs_full__loop⸩

def b3 : Program := ⸨prog|
iota_certs_full__true:
    movl $1, %eax
    jmp iota_certs_full__out⸩

def b4 : Program := ⸨prog|
iota_certs_full__false:
    xorl %eax, %eax⸩

def b5 : Program := ⸨prog|
iota_certs_full__out:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-! ## The model's steps (`iotaCertsFullHAux`, one equation per loop step) -/

section Model

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat}

theorem aux_nil (ty : Handle) (acc : List Handle) (σ : RState) :
    iotaCertsFullHAuxF2 fe e k d ty acc [] σ = .ok (true, σ) := by
  rw [iotaCertsFullHAuxF2.eq_1]; rfl

theorem aux_pi {ty dom body dom' ta arg : Handle} {acc rest : List Handle} {b : Bool} {σ σ₁ σ₂ σ₃ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) (h1 : instListHF2 dom acc 0 σ = .ok (dom', σ₁))
    (h2 : k.infer d arg σ₁ = .ok (ta, σ₂)) (h3 : k.defeq d ta dom' σ₂ = .ok (b, σ₃)) :
    iotaCertsFullHAuxF2 fe e k d ty acc (arg :: rest) σ =
      if b then iotaCertsFullHAuxF2 fe e k d body (arg :: acc) rest σ₃ else .ok (false, σ₃) := by
  cases acc with
  | nil =>
    rw [iotaCertsFullHAuxF2.eq_2]
    simp only [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      StateT.pure, Except.pure, Except.bind, h1, h2, h3]
    cases b <;> rfl
  | cons p ps =>
    rw [iotaCertsFullHAuxF2.eq_3]
    simp only [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      StateT.pure, Except.pure, Except.bind, h1, h2, h3]
    cases b <;> rfl

theorem aux_bvar_nil {ty arg : Handle} {j : Nat} {rest : List Handle} {σ : RState}
    (hv : σ.store.viewE? ty = some (.bvar j)) :
    iotaCertsFullHAuxF2 fe e k d ty [] (arg :: rest) σ = .ok (false, σ) := by
  rw [iotaCertsFullHAuxF2.eq_2]
  simp only [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem aux_bvar_cons {ty ty' arg a : Handle} {j : Nat} {acc rest : List Handle} {σ σ₁ : RState}
    (hv : σ.store.viewE? ty = some (.bvar j)) (h1 : instListHF2 ty (a :: acc) 0 σ = .ok (ty', σ₁)) :
    iotaCertsFullHAuxF2 fe e k d ty (a :: acc) (arg :: rest) σ =
      iotaCertsFullHAuxF2 fe e k d ty' [] (arg :: rest) σ₁ := by
  rw [iotaCertsFullHAuxF2.eq_3]
  simp only [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind, h1]

theorem aux_other {ty arg : Handle} {v : NodeE} {acc rest : List Handle} {σ : RState}
    (hv : σ.store.viewE? ty = some v) (hpi : ∀ a b, v ≠ .forallE a b) (hbv : ∀ j, v ≠ .bvar j) :
    iotaCertsFullHAuxF2 fe e k d ty acc (arg :: rest) σ = .ok (false, σ) := by
  cases acc with
  | nil =>
    rw [iotaCertsFullHAuxF2.eq_2]
    simp only [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      StateT.pure, Except.pure, Except.bind]
    all_goals (cases v <;> first | rfl | exact absurd rfl (hpi _ _) | exact absurd rfl (hbv _))
  | cons p ps =>
    rw [iotaCertsFullHAuxF2.eq_3]
    simp only [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      StateT.pure, Except.pure, Except.bind]
    all_goals (cases v <;> first | rfl | exact absurd rfl (hpi _ _) | exact absurd rfl (hbv _))

end Model

/-! ## The accumulator as a range of the buffer -/

/-- `acc(s, i) = [l[i-1], …, l[s]]`: the arguments `s .. i` taken, reversed. -/
def accL (l : List Handle) (s i : Nat) : List Handle := ((l.drop s).take (i - s)).reverse

theorem accL_self (l : List Handle) (i : Nat) : accL l i i = [] := by
  simp [accL]

theorem accL_succ {l : List Handle} {s i : Nat} (hs : s ≤ i) (hi : i < l.length) :
    accL l s (i + 1) = l[i] :: accL l s i := by
  unfold accL
  rw [show i + 1 - s = (i - s) + 1 by lia, List.take_add_one, List.reverse_append]
  have : (l.drop s)[i - s]? = some l[i] := by
    rw [List.getElem?_drop, show s + (i - s) = i by lia, List.getElem?_eq_getElem hi]
  rw [this]; rfl

theorem accL_cons {l : List Handle} {s i : Nat} (hs : s < i) (hi : i ≤ l.length) :
    ∃ a t, accL l s i = a :: t := by
  have hl : (accL l s i).length = i - s := by
    simp only [accL, List.length_reverse, List.length_take, List.length_drop]; lia
  match h : accL l s i with
  | [] => rw [h] at hl; simp at hl; lia
  | a :: t => exact ⟨a, t, rfl⟩

/-- The callee's view of the range: `inst_list`'s cells `s .. i` reversed are the accumulator. -/
theorem hs_range (vs : List (BitVec 32)) (s i : Nat) :
    (hs ((vs.drop s).take (i - s))).reverse = accL (hs vs) s i := by
  simp only [hs, accL, List.map_take, List.map_drop]

theorem hs_drop (vs : List (BitVec 32)) {i : Nat} (hi : i < vs.length) :
    (hs vs).drop i = (vs.getD i 0#32).toNat :: (hs vs).drop (i + 1) := by
  have hi' : i < (hs vs).length := by simp [hs, hi]
  rw [List.drop_eq_getElem_cons hi']
  simp [hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem hs_getElem (vs : List (BitVec 32)) {i : Nat} (hi : i < (hs vs).length) :
    (hs vs)[i] = (vs.getD i 0#32).toNat := by
  have hi' : i < vs.length := by simpa [hs] using hi
  simp [hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

theorem hs_length (vs : List (BitVec 32)) : (hs vs).length = vs.length := by simp [hs]

theorem buf_split3 (buf : BitVec 64) (vs : List (BitVec 32)) {s i : Nat} (hs : s ≤ i) (hi : i ≤ vs.length) :
    BufCells buf vs = BufCells buf (vs.take s) ∗ (BufCells (buf + BitVec.ofNat 64 (4 * s))
      ((vs.drop s).take (i - s)) ∗ BufCells (buf + BitVec.ofNat 64 (4 * i)) (vs.drop i)) := by
  unfold BufCells
  conv => lhs; rw [← List.take_append_drop s vs, ← List.take_append_drop (i - s) (vs.drop s)]
  rw [pointsToWords32_append, pointsToWords32_append, List.drop_drop, List.length_take, List.length_take,
    List.length_drop, Nat.min_eq_left (by lia), Nat.min_eq_left (by lia), BitVec.add_assoc,
    BitVec.ofNat_add_ofNat, show s + (i - s) = i by lia, show 4 * s + 4 * (i - s) = 4 * i by lia]

/-- The first cell of the rest of the buffer, at the address the load names. -/
theorem buf_head (a addr : BitVec 64) (vs : List (BitVec 32)) {i : Nat} (hi : i < vs.length) (ha : addr = a) :
    BufCells a (vs.drop i) = (addr ↦₃₂ vs.getD i 0#32) ∗ BufCells (a + 4#64) (vs.drop (i + 1)) := by
  unfold BufCells
  rw [List.drop_eq_getElem_cons hi, ConLecheX86.Prove.Store.pointsToWords32_cons, ha, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

/-- The callee's first cell. -/
theorem range_buf (buf : BitVec 64) {s i : Nat} (hs : s ≤ i) (e : Handle) (vs : List (BitVec 32)) (d : Nat)
    (hl : vs.length = i - s) :
    RangeA.buf ⟨e, buf + BitVec.ofNat 64 (4 * i), vs, d⟩ = buf + BitVec.ofNat 64 (4 * s) := by
  simp only [RangeA.buf, hl]
  rw [show 4 * i = 4 * s + 4 * (i - s) by lia, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

/-! ## A load of the high half of a word of a word list (the `forallE` body, `12(%r15,%rax,8)`) -/

/-- A 32-bit load at byte 4 of a word of a word list: the word's high half. -/
@[xside] theorem MemRd.of_words64_in_hi32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 4) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 ((ws.getD (off / 8) 0#64 >>> 32).setWidth 32) := by
  have e : ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 4 := by
    rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; lia
  rw [e]
  rw [words_cell a ws _ hoff, sepConj_assoc] at h
  have := MemRd.of_pts64_at (off := 4) (w := .W32) h (by decide)
  rw [wordOfBytes_bytesW64 _ _ _ (by decide)] at this
  exact this

theorem tag_eq7 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 7#32) : ∃ ty b, e = .forallE ty b := by
  cases e <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem tag_ne7 {e : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e e)) == 7#32) = false) :
    ∀ ty b, e ≠ .forallE ty b := by
  intro ty b he; subst he; simp only [tagOf] at h; exact absurd h (by decide)

theorem tag_eq1 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 1#32) : ∃ j, e = .bvar j := by
  cases e <;> simp only [tagOf] at h <;> first | exact ⟨_, rfl⟩ | exact absurd h (by decide)

theorem tag_ne1 {e : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e e)) == 1#32) = false) :
    ∀ j, e ≠ .bvar j := by
  intro j he; subst he; simp only [tagOf] at h; exact absurd h (by decide)

theorem live_of_decode {st : Store} {h : Handle} {E : ConLeche.Expr} (hd : st.decodeE h = some E) :
    LiveE st h := by
  have hd' : (st.decodeE h).isSome := by rw [hd]; rfl
  rw [Store.decodeE.eq_def] at hd'
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd'; simp at hd'
  | some _ => rfl

/-- The children of a live `forallE` node are live expression nodes (`WF.decodes`). -/
theorem forall_kids {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  exact ⟨live_of_decode ht, live_of_decode hb⟩

theorem fields_forall {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h ty b : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) :
    us.getD (h + 1) 0#32 = BitVec.ofNat 32 ty ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have := (har.node h ent he).2
  rw [hnode] at this
  exact this

/-- A number below `2^32` zero-extended from the low half. -/
theorem zx_ofNat {v : BitVec 64} {a : Nat} (h : v.toNat = a) (ha : a < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [Whnf.zext32 h ha, BitVec.toNat_ofNat]; lia

theorem ne_of_beq_false {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y)
    (h : (a == b) = false) : x ≠ y := by
  intro he
  have : a = b := BitVec.eq_of_toNat_eq (by lia)
  simp [this] at h

theorem ofNat_toNat_lt {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; lia

/-- A unit holding a handle below `2^32`, zero-extended by `movl c(%r15,%rax,4), %e..`. -/
theorem lo32u {f : Nat} (hf : f < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 f) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  lia

/-! ## The return memory -/

theorem msplit (a : BitVec 64) (i j k : Nat) (h : i + j = k) (hk : k ≤ 2 ^ 64 := by decide) :
    memRegion a k = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
  subst h; exact memRegion_split a i j hk

/-- The stack area above `lo` up to the return cell at `b + 72`, as the frame's eight pieces and the rest. -/
theorem area_b72 {lo b : BitVec 64} (h : lo.toNat + 72 ≤ (b + 72#64).toNat) (hb : b.toNat + 72 < 2 ^ 64) :
    memRegion lo ((b + 72#64).toNat - lo.toNat) = memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗
      (memRegion (b + 16#64) 8 ∗ (memRegion (b + 24#64) 16 ∗ (memRegion (b + 40#64) 8 ∗
        (memRegion (b + 48#64) 8 ∗ (memRegion (b + 56#64) 8 ∗ (memRegion (b + 64#64) 8 ∗
          memRegion lo (b.toNat - lo.toNat)))))))) := by
  rw [memRegion_split_below (n := 72) h]
  have e0 : b + 72#64 - BitVec.ofNat 64 72 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : (b + 72#64).toNat - 72 - lo.toNat = b.toNat - lo.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e0, e1, msplit b 8 64 72 rfl, msplit (b + BitVec.ofNat 64 8) 8 56 64 rfl,
    msplit (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 48 56 rfl,
    msplit (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 16 32 48 rfl,
    msplit (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) 8 24 32 rfl,
    msplit (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 8) 8 16 24 rfl,
    msplit (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8 16 rfl]
  have a2 : b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 = b + 40#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 8 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a7 : b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a7, a6, a5, a4, a3, a2]
  simp only [sepConj_assoc]

/-- The 24 bytes of the pad and the `dom'` slot as two pieces. -/
theorem pad_split (b : BitVec 64) : memRegion (b + 16#64) 24 = memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 16 := by
  rw [msplit _ 8 16 24 rfl]
  congr 2
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

namespace Whnf

/-- A live expression node is not handle 0 and lies below `2^32` (its three first units inside the arena). -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> lia
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by lia, by lia, by lia, by lia⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht : (us.getD h 0#32).toNat % 256 = tagOf ent.node := har.tag_byte hn
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- The store's and the view's cells besides the arena. -/
def KRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem KCells_eq (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

end Whnf

/-! ## Frame lemmas -/

/-- The stack area split below the frame of 72 bytes, top-relative. -/
theorem area_split72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 72) 72 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 72) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem sub72_toNat {r : BitVec 64} (h : 72 ≤ r.toNat) : (r - 72#64).toNat = r.toNat - 72 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-! ## The cut table -/

section Cuts

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

inductive Cut (V : KView) where
  | entry
  /-- the loop head: the model state, the image, `S_FUEL`, `i` (arguments taken), `j`, the current type `cur` -/
  | loop (σc : RState) (xc : KImg V) (φc i j cur : Nat)

/-- The frame below the return cell at the loop head (`t` the entry): the four saved words, the pad, the slot of
`dom'`, `cur` at `[rsp + 8]`, `d` at `[rsp]`. -/
def FrameCells (ra : Int64) (t : MachineData) (d cur : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 56#64) 24 ∗
    ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ BitVec.ofNat 64 cur) ∗ ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ BitVec.ofNat 64 d)

/-- The same frame relative to the stack pointer `b` of the loop (`b = t.rsp - 72`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) (d cur : Nat) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 16#64) 24 ∗
    ((b + 8#64) ↦₆₄ BitVec.ofNat 64 cur) ∗ (b ↦₆₄ BitVec.ofNat 64 d)

theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} {d cur : Nat}
    (hb : t.regs.rsp.toBitVec = b + 72#64) : FrameCells ra t d cur = FrameS ra t b d cur := by
  have e1 : b + 72#64 - 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 72#64 - 16#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 72#64 - 24#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 72#64 - 32#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 72#64 - 56#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 72#64 - 64#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 72#64 - 72#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5, e6, e7]

theorem KCells_eq_r15 {V : KView} {S B r : BitVec 64} {x : KImg V} (h : B = r) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 r x.img.us) ∗ Whnf.KRest V S B x := by
  rw [Whnf.KCells_eq, h]

theorem t_of_s {s t : BitVec 64} (h : s = t - 72#64) : t = s + 72#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- What holds at the loop head besides the memory. -/
def LoopPre (n : Nat) (y : KArgs V TBD) (t : MachineData) (σc : RState) (xc : KImg V) (φc i j cur : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = y.a.buf ∧ s.regs.rbp.toBitVec.toNat = y.a.vs.length ∧
  s.regs.r12.toBitVec.toNat = i ∧ s.regs.r13.toBitVec.toNat = j ∧ j ≤ i ∧ i ≤ y.a.vs.length ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧ y.φ ≤ n ∧
  certsM K n y.a y.fe y.e y.σ =
    iotaCertsFullHAuxF2 y.fe y.e (K y.fe n y.e) y.a.d cur (accL (hs y.a.vs) j i) ((hs y.a.vs).drop i) σc ∧
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧
  LiveE σc.store cur ∧ KAcc V y.S y.B xc ∧ BufOK LiveE y.σ.store y.a.buf y.a.vs ∧ BufAcc y.a.buf y.a.vs ∧
  y.a.d < 2 ^ 64

def cuts (n : Nat) (y : KArgs V TBD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "iota_certs_full" | .loop .. => "iota_certs_full__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaCertsFullK V K n).args y s ∧ (iotaCertsFullK V K n).acc y s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .loop σc xc φc i j cur => LoopPre V K n y t σc xc φc i j cur
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((iotaCertsFullK V K n).pre y t.noMem ∗ R))
    | .loop _ xc φc _ _ cur => fun _ => SepProp.Satisfies (FrameCells ra t y.a.d cur ∗
        ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗ BufCells y.a.buf y.a.vs ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 72#64).toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ i j _ => fun _ => 2 * (y.a.vs.length - i) + (i - j)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (y : KArgs V TBD) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V K n y R ra t).Region ((iotaCertsFullK V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hlive, hbuf⟩, hrep, hn, htop, hlo, -⟩,
    ⟨hacc, hxacc, harea⟩, hrs⟩ := hpre
  have hok := hrep.1
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    (KCells V y.S y.B y.x ∗ FuelCell y.S y.φ ∗ TowerCell y.S y.e ∗ BufCells y.a.buf y.a.vs ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · simp only [iotaCertsFullK, rmC, certsSig, KnotWords, LimitCell, h14]
    xent
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  xstep 3
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (Whnf.end_any hm (by xent))
  rename_i hg
  have hg' : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
  have hlo' : y.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗
    (KCells V y.S y.B y.x ∗ FuelCell y.S y.φ ∗ TowerCell y.S y.e ∗ BufCells y.a.buf y.a.vs ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 72#64).toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · rw [hrt, area_split72 (r := s.regs.rsp.toBitVec) hlo']
    xent
  xrun hk
  obtain ⟨-, -, -, -, hty32⟩ := Whnf.live_facts hok hlive
  have hbl : y.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  xcut (.loop y.σ y.x y.φ 0 0 y.a.ty)
  · refine ⟨by rw [hrt], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsi, hdx, rfl, rfl, Nat.le_refl _,
      Nat.zero_le _, ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; lia, by rw [hrt]; exact harea, hlo, htop, hn,
      rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hlive, hacc, hbuf, hxacc, by rw [← hcx]; exact BitVec.isLt _⟩
    · rw [← hsaved.2.2.2.2.1]; exact h14
    · rw [← hsaved.2.2.2.2.2]; exact h15
  · have e1 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 y.a.ty := by
      apply BitVec.eq_of_toNat_eq; rw [Whnf.zext32 hdi hty32, BitVec.toNat_ofNat]; lia
    have e2 : s.regs.rcx.toBitVec = BitVec.ofNat 64 y.a.d := by
      apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat]; have := hcx ▸ s.regs.rcx.toBitVec.isLt; lia
    rw [e1, e2, h14] at hm
    simp only [FrameCells, KnotWords, LimitCell]
    rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
    xsep hm
  · show 2 * (y.a.vs.length - 0) + (0 - 0) < 2 ^ 64
    lia

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat) (hkm : KnotMeets V K n) {ndl : Nat}
    (hndl : ndl + 80 ≤ cStackSlack)
    (hil : (instListK V ndl).Meets 0 (Kraken.Labels.label! "inst_list"))
    (y : KArgs V TBD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc i j cur : Nat) :
    (cuts V K n y R ra t).Region ((iotaCertsFullK V K n).Outcome 0 y R ra t) (.loop σc xc φc i j cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hji, hin, hS14, hB15, hal, hlo1, harea, hlo, htop, hn,
    hmod, hrep, hgeo, hext, hφ, hext_pk, hcur, hacc, hbuf, hbacc, hd64⟩ := hpre
  have hb := t_of_s hsp
  have ht72 : 72 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by rw [hsp]; exact sub72_toNat ht72
  obtain ⟨hc0, hc3, -, -, hc32⟩ := Whnf.live_facts hrep.1 hcur
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine Whnf.wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec y.a.d cur ∗ ((KCells V y.S y.B xc ∗
      KnotWords y.S y.lim φc y.e ∗ BufCells y.a.buf y.a.vs ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hB ▸ hacc.1.2.1
  have hbr : RdOK s.regs.rbx.toBitVec (4 * y.a.vs.length) := hbx ▸ hbacc
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hcur
  have htag := Whnf.tag_val hrep.1.arena hv
  have hidx0 : (BitVec.ofNat 64 cur).toNat = cur := by
    simp only [BitVec.toNat_ofNat]; lia
  have hb72 : s.regs.rsp.toBitVec.toNat + 72 < 2 ^ 64 := by
    have := harea.2.1; rw [hb] at this; have e := sub72_toNat ht72; rw [← hsp] at e; lia
  have h72 : y.lo.toNat + 72 ≤ (s.regs.rsp.toBitVec + 72#64).toNat := by
    rw [← hb]; unfold cStackSlack at hlo1; lia
  rw [KCells_eq_r15 hB]
  xrun hk
  ·
    have hi' : i < y.a.vs.length := by
      have h : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
      have := ne_of_beq_false h12 hbp h
      lia
    have h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD (BitVec.ofNat 64 cur).toNat
      0#32)) = 7#32 := by assumption
    rw [hidx0, htag] at h7
    obtain ⟨dom, body, rfl⟩ := tag_eq7 h7
    obtain ⟨hld, hlb⟩ := forall_kids hrep.1.wf hv
    obtain ⟨-, -, -, -, hd32⟩ := Whnf.live_facts hrep.1 hld
    obtain ⟨-, -, -, -, hb32⟩ := Whnf.live_facts hrep.1 hlb
    have hf := fields_forall hrep.1.arena hv
    have hidx1 : (BitVec.ofNat 64 cur).toNat + 4 / 4 = cur + 1 := by
      simp only [BitVec.toNat_ofNat]; lia
    have hidx2 : (BitVec.ofNat 64 cur).toNat + 8 / 4 = cur + 2 := by
      simp only [BitVec.toNat_ofNat]; lia
    rw [hidx1, hidx2, hf.1, hf.2, lo32u hd32, lo32u hb32]
    have hlen : ((y.a.vs.drop j).take (i - j)).length = i - j := by
      simp only [List.length_take, List.length_drop]; lia
    have hrb := range_buf y.a.buf hji dom ((y.a.vs.drop j).take (i - j)) 0 hlen
    have hnw := hbuf.2.1
    have hn32 := hbuf.2.2.1
    have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by unfold cStackSlack at hlo1; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hra : s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 = y.a.buf + BitVec.ofNat 64 (4 * i) := by
      rw [hbx]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h12]; lia
    have harg : LiveE y.σ.store (y.a.vs.getD i 0#32).toNat := by
      apply hbuf.2.2.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem hi'
    have hrd : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := by
      rw [hra, hbx] at *
      exact hbacc.sub (4 * i) 4 (by lia)
    wcallK2 hil with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim,
      ⟨dom, y.a.buf + BitVec.ofNat 64 (4 * i), (y.a.vs.drop j).take (i - j), 0⟩⟩ : KArgs V RangeA) (frame := FP1)
    case hmem =>
      simp only [KAt, rangeSig]
      rw [hrb, buf_split3 y.a.buf y.a.vs hji hin, KCells_eq_r15 hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨ofNat_toNat_lt (by lia), hra, ?_, rfl, ?_, hld, ?_⟩
      · show (s.regs.r12.toBitVec - s.regs.r13.toBitVec).toNat = _
        rw [hlen, BitVec.toNat_sub, h12, h13]; lia
      · show 4 * ((y.a.vs.drop j).take (i - j)).length ≤ (y.a.buf + BitVec.ofNat 64 (4 * i)).toNat
        rw [hlen, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show BufOK LiveE σc.store (RangeA.buf _) _
        rw [hrb]
        refine ⟨?_, ?_, by rw [hlen]; lia, ?_⟩
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hbuf.1; lia
        · rw [hlen, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · intro v hv'
          exact (hbuf.2.2.2 v (List.mem_of_mem_drop (List.mem_of_mem_take hv'))).ext hext
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; lia
    case htop => show φc ≤ fuelTop; lia
    case hlo => exact hlo
    case hneed => show y.lo.toNat + ndl + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hndl; lia
    case hacc => exact hacc
    case hxacc =>
      show RdOK (RangeA.buf _) (4 * _)
      rw [hrb, hlen]
      exact hbacc.sub (4 * j) (4 * (i - j)) (by lia)
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt]
      have hφ1' : φ1 ≤ φc := hφ1
      obtain ⟨hr1, hl1⟩ := hres1
      have hr1' : s1.regs.rax.toBitVec.toNat = v1 := hr1
      obtain ⟨-, -, -, -, hv32⟩ := Whnf.live_facts hrep1.1 hl1
      have hm1' : instListHF2 dom (accL (hs y.a.vs) j i) 0 σc = .ok (v1, σ1) := by
        rw [← hs_range]; exact hm1
      rw [buf_head (y.a.buf + BitVec.ofNat 64 (4 * i)) (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64)
        y.a.vs hi' hra]
      xrun hk
      wcallK2 hkm.infer with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim,
        (⟨(y.a.vs.getD i 0#32).toNat, false, y.a.d⟩ : HFD)⟩ : KArgs V HFD) (frame := FP2)
      case hmem =>
        simp only [KAt]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs =>
        refine ⟨?_, rfl, ofNat_toNat_lt hd64, harg.ext (hext.trans hext1)⟩
        show (BitVec.setWidth 64 (y.a.vs.getD i 0#32)).toNat = (y.a.vs.getD i 0#32).toNat
        rw [BitVec.toNat_setWidth]; have := (y.a.vs.getD i 0#32).isLt; lia
      case hrep => exact hrep1
      case hn => show φ1 ≤ n; lia
      case htop => show φ1 ≤ fuelTop; lia
      case hlo => exact hlo
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1; lia
      case hacc => exact hacc.of_geom hgeo1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have hφ2' : φ2 ≤ φ1 := hφ2
        obtain ⟨hr2, hl2⟩ := hres2
        have hr2' : s2.regs.rax.toBitVec.toNat = v2 := hr2
        obtain ⟨-, -, -, -, hv232⟩ := Whnf.live_facts hrep2.1 hl2
        have hm2' : (K y.fe n y.e).infer y.a.d (y.a.vs.getD i 0#32).toNat σ1 = .ok (v2, σ2) := hm2
        xrun hk
        wcallK2 hkm.defeq with (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim,
          (⟨v2, v1, y.a.d⟩ : HHD)⟩ : KArgs V HHD) (frame := FP3)
        case hmem =>
          simp only [KAt]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs => exact ⟨Whnf.zext32 hr2' hv232, Whnf.zext32 hr1' hv32, ofNat_toNat_lt hd64, hl2, hl1.ext hext2⟩
        case hrep => exact hrep2
        case hn => show φ2 ≤ n; lia
        case htop => show φ2 ≤ fuelTop; lia
        case hlo => exact hlo
        case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1; lia
        case hacc => exact hacc.of_geom (hgeo1.trans hgeo2)
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt]
          have hφ3' : φ3 ≤ φ2 := hφ3
          have hres3' : s3.regs.rax.toBitVec.toNat = v3.toNat := hres3
          have hm3' : (K y.fe n y.e).defeq y.a.d v2 v1 σ2 = .ok (v3, σ3) := hm3
          have hpi := aux_pi (fe := y.fe) (e := y.e) (k := K y.fe n y.e) (d := y.a.d)
            (rest := (hs y.a.vs).drop (i + 1)) hv hm1' hm2' hm3'
          have hG : KGeom V y.x x3 := hgeo.trans (hgeo1.trans (hgeo2.trans hgeo3))
          have hX : y.σ.store.Ext σ3.store := hext.trans (hext1.trans (hext2.trans hext3))
          have hX_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans (hext2.trans hext3)) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)))
          xrun hk
          ·
            have hz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
            have hv3 := resB_true hres3' hz
            subst hv3
            xcut (.loop σ3 x3 φ3 (i + 1) j body)
            · refine ⟨hsp, rfl, hkept, h14, h15, hbx, hbp, ?_, h13, by lia, by lia, hS14, hB15, hal, hlo1,
                harea, hlo, htop, hn, ?_, hrep3, hG, hX, by lia, hX_pk, hlb.ext (hext1.trans (hext2.trans hext3)),
                hacc.of_geom (hgeo1.trans (hgeo2.trans hgeo3)), hbuf, hbacc, hd64⟩
              · show (s.regs.r12.toBitVec + 1#64).toNat = i + 1
                rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; lia
              · rw [hmod, hs_drop _ hi', hpi, if_pos rfl, accL_succ hji (by rw [hs_length]; exact hi'),
                  hs_getElem]
            · rw [frame_rel hb, ← hsp]
              simp only [FrameS]
              rw [pad_split, buf_split3 y.a.buf y.a.vs hji hin,
                buf_head (y.a.buf + BitVec.ofNat 64 (4 * i)) (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64)
                  y.a.vs hi' hra]
              simp only [rangeSig] at hm
              rw [hrb] at hm
              xsep hm
            · show 2 * (y.a.vs.length - (i + 1)) + (i + 1 - j) < 2 * (y.a.vs.length - i) + (i - j)
              lia
          ·
            have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
            have hv3 := resB_false hres3' hz
            subst hv3
            xend
            refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false σ3 x3 φ3 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
              ⟨?_, rfl, hrep3, hG, hX, by lia, hX_pk⟩ ?_
            · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
              rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · show certsM K n y.a y.fe y.e y.σ = _
              rw [hmod, hs_drop _ hi', hpi]
              rfl
            · rw [hb, area_b72 h72 hb72]
              simp only [certsSig]
              rw [buf_split3 y.a.buf y.a.vs hji hin,
                buf_head (y.a.buf + BitVec.ofNat 64 (4 * i)) (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64)
                  y.a.vs hi' hra]
              simp only [rangeSig] at hm
              rw [hrb] at hm
              refine SepProp.Satisfies.mono ?_ hm
              xent
  ·
    have hin' : i = y.a.vs.length := by
      have h : s.regs.r12.toBitVec = s.regs.rbp.toBitVec := by assumption
      have := congrArg BitVec.toNat h; lia
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, rfl, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show certsM K n y.a y.fe y.e y.σ = _
      rw [hmod, hin', List.drop_eq_nil_of_le (by rw [hs_length]; exact Nat.le_refl _)]
      exact aux_nil _ _ _
    · rw [hb, area_b72 h72 hb72, KCells_eq_r15 hB]
      simp only [certsSig]
      refine SepProp.Satisfies.mono ?_ hm
      rw [pad_split]
      xent
  ·
    have hi' : i < y.a.vs.length := by
      have h : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
      have := ne_of_beq_false h12 hbp h
      lia
    have hji' : j < i := by
      have h : (s.regs.r12.toBitVec == s.regs.r13.toBitVec) = false := by assumption
      have := ne_of_beq_false h12 h13 h
      lia
    have h1 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD (BitVec.ofNat 64 cur).toNat
      0#32)) = 1#32 := by assumption
    rw [hidx0, htag] at h1
    obtain ⟨jj, rfl⟩ := tag_eq1 h1
    have hlen : ((y.a.vs.drop j).take (i - j)).length = i - j := by
      simp only [List.length_take, List.length_drop]; lia
    have hrb := range_buf y.a.buf hji cur ((y.a.vs.drop j).take (i - j)) 0 hlen
    have hnw := hbuf.2.1
    have hn32 := hbuf.2.2.1
    have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by unfold cStackSlack at hlo1; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    wcallK2 hil with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim,
      ⟨cur, y.a.buf + BitVec.ofNat 64 (4 * i), (y.a.vs.drop j).take (i - j), 0⟩⟩ : KArgs V RangeA) (frame := FB1)
    case hmem =>
      simp only [KAt, rangeSig]
      rw [hrb, buf_split3 y.a.buf y.a.vs hji hin, KCells_eq_r15 hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨Whnf.zext32 (ofNat_toNat_lt (by lia)) hc32, ?_, ?_, rfl, ?_, hcur, ?_⟩
      · show s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 = y.a.buf + BitVec.ofNat 64 (4 * i)
        rw [hbx]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h12]; lia
      · show (s.regs.r12.toBitVec - s.regs.r13.toBitVec).toNat = _
        rw [hlen, BitVec.toNat_sub, h12, h13]; lia
      · show 4 * ((y.a.vs.drop j).take (i - j)).length ≤ (y.a.buf + BitVec.ofNat 64 (4 * i)).toNat
        rw [hlen, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show BufOK LiveE σc.store (RangeA.buf _) _
        rw [hrb]
        refine ⟨?_, ?_, by rw [hlen]; lia, ?_⟩
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hbuf.1; lia
        · rw [hlen, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · intro v hv'
          exact (hbuf.2.2.2 v (List.mem_of_mem_drop (List.mem_of_mem_take hv'))).ext hext
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; lia
    case htop => show φc ≤ fuelTop; lia
    case hlo => exact hlo
    case hneed => show y.lo.toNat + ndl + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hndl; lia
    case hacc => exact hacc
    case hxacc =>
      show RdOK (RangeA.buf _) (4 * _)
      rw [hrb, hlen]
      exact hbacc.sub (4 * j) (4 * (i - j)) (by lia)
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt]
      have hφ1' : φ1 ≤ φc := hφ1
      obtain ⟨hr1, hl1⟩ := hres1
      obtain ⟨-, -, -, -, hv32⟩ := Whnf.live_facts hrep1.1 hl1
      have hm1' : instListHF2 cur (accL (hs y.a.vs) j i) 0 σc = .ok (v1, σ1) := by
        rw [← hs_range]; exact hm1
      obtain ⟨a0, tl, hat⟩ := accL_cons hji' (by rw [hs_length]; exact hin)
      rw [hat] at hm1'
      xrun hk
      xcut (.loop σ1 x1 φ1 i i v1)
      · refine ⟨hsp, rfl, hkept, h14, h15, hbx, hbp, h12, h12, Nat.le_refl _, hin, hS14, hB15, hal, hlo1, harea,
          hlo, htop, hn, ?_, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hl1,
          hacc.of_geom hgeo1, hbuf, hbacc, hd64⟩
        rw [hmod, hat, accL_self, hs_drop _ hi']
        exact aux_bvar_cons hv hm1'
      · rw [frame_rel hb, ← hsp]
        simp only [FrameS]
        rw [buf_split3 y.a.buf y.a.vs hji hin]
        have hr1' : s1.regs.rax.toBitVec.toNat = v1 := hr1
        simp only [rangeSig] at hm
        rw [zx_ofNat hr1' hv32, hrb] at hm
        xsep hm
      · show 2 * (y.a.vs.length - i) + (i - i) < 2 * (y.a.vs.length - i) + (i - j)
        lia
  ·
    have hi' : i < y.a.vs.length := by
      have h : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
      have := ne_of_beq_false h12 hbp h
      lia
    have h7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD (BitVec.ofNat 64 cur).toNat
      0#32)) == 7#32) = false := by assumption
    have h1 : (BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD (BitVec.ofNat 64 cur).toNat
      0#32)) == 1#32) = false := by assumption
    rw [hidx0, htag] at h7 h1
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, rfl, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show certsM K n y.a y.fe y.e y.σ = _
      rw [hmod, hs_drop _ hi']
      exact aux_other hv (tag_ne7 h7) (tag_ne1 h1)
    · rw [hb, area_b72 h72 hb72, KCells_eq_r15 hB]
      simp only [certsSig]
      refine SepProp.Satisfies.mono ?_ hm
      rw [pad_split]
      xent
  ·
    have hi' : i < y.a.vs.length := by
      have h : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
      have := ne_of_beq_false h12 hbp h
      lia
    have hij : i = j := by
      have h : s.regs.r12.toBitVec = s.regs.r13.toBitVec := by assumption
      have := congrArg BitVec.toNat h; lia
    have h1 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD (BitVec.ofNat 64 cur).toNat
      0#32)) = 1#32 := by assumption
    rw [hidx0, htag] at h1
    obtain ⟨jj, rfl⟩ := tag_eq1 h1
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, rfl, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show certsM K n y.a y.fe y.e y.σ = _
      rw [hmod, hs_drop _ hi', ← hij, accL_self]
      exact aux_bvar_nil hv
    · rw [hb, area_b72 h72 hb72, KCells_eq_r15 hB]
      simp only [certsSig]
      refine SepProp.Satisfies.mono ?_ hm
      rw [pad_split]
      xent

/-- **`iota_certs_full` (the code blocks) meets `iotaCertsFullK V K n`**, given the knot at rank `n` (`infer`,
`defeq`) and `inst_list` at `instListK V ndl`, whose stack need `ndl` leaves room for this frame (72 bytes) and
the return cell. -/
theorem iotaCertsFull_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat) (hkm : KnotMeets V K n)
    {ndl : Nat} (hndl : ndl + 80 ≤ cStackSlack)
    (hil : (instListK V ndl).Meets 0 (Kraken.Labels.label! "inst_list")) :
    (iotaCertsFullK V K n).Meets 0 (Kraken.Labels.label! "iota_certs_full") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K n y R ra t).runs_label
    (fun
      | .entry => r_entry V K hk n y R ra t
      | .loop σc xc φc i j cur => r_loop V K hk n hkm hndl hil y R ra t σc xc φc i j cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by lia)⟩ hmem

end Cuts

end ConLecheX86.F2.Prove.F7.IotaB.Certs
