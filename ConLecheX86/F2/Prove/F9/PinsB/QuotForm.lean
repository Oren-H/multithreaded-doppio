import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.PinsB.QuotPin
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F9.PinCrecSpec
import ConLecheX86.F2.Prove.F9.PinEqCode2
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsB.QuotHit
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.LpsNodupRO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB.QuotPin (QK)
open ConLecheX86.F2.Prove.F9.PinsB.QuotPin (qkSig liftedC formC)
open ConLecheX86.Model.Builtin (recBase)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotForm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.QuotForm

/-! ## The code of `quot_form_ok.s` -/

def b0 : Program := ⸨prog|
quot_form_ok:
  cmpq $4, %rdi
  ja cl_exhausted
  je quot_form_ok__sound
  movl $1, %eax
  retq⸩

def b1 : Program := ⸨prog|
quot_form_ok__sound:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rsi, %rbx
  movq %rdx, %rbp
  movq %rcx, %r12
  xorl %r13d, %r13d
  movl 8236(%r14), %edi
  callq env_find
  testq %rax, %rax
  je quot_form_ok__b
  leaq 10752(%r14), %r8
  movl 8(%rax), %ecx
  cmpl 4(%r8), %ecx
  jne quot_form_ok__b
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %rcx
  movl (%rcx), %edx
  movl 12(%r8), %esi
  cmpq %rsi, %rdx
  cmovbq %rdx, %rsi
  movq %rsi, (%rsp)
  leaq 16(%r8), %rdx
  movq %rdx, 8(%rsp)
  leaq 4(%rcx), %rdx
  movq %rdx, 16(%rsp)
  movl 16(%rax), %edi
  movl 8(%r8), %esi
  movq %rsp, %rdx
  callq pin_eqe
  movl %eax, %r13d⸩

def b2 : Program := ⸨prog|
quot_form_ok__b:
  movl $4, %edi
  movq %rbx, %rsi
  movq %rbp, %rdx
  movq %r12, %rcx
  callq quot_lifted
  xorl %ecx, %ecx
  cmpl %r13d, %eax
  sete %cl
  movl %ecx, %eax
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The count: the pin's type at the first `min` names of each list (pure Lean) -/

theorem go_nil_l (vs : List Level) (n : Name) : Level.subst.go [] vs n = .param n := by
  cases vs <;> rfl

theorem go_nil_r (ks : List Name) (n : Name) : Level.subst.go ks [] n = .param n := by
  cases ks <;> rfl

/-- `Level.subst.go` zips the two lists: cutting both to any length at least the shorter one's changes nothing. -/
theorem go_take : ∀ (ks : List Name) (vs : List Level) (k : Nat), min ks.length vs.length ≤ k →
    ∀ n, Level.subst.go (ks.take k) (vs.take k) n = Level.subst.go ks vs n
  | [], vs, k, _, n => by rw [List.take_nil, go_nil_l, go_nil_l]
  | _ :: _, [], k, _, n => by rw [List.take_nil, go_nil_r, go_nil_r]
  | a :: ks, b :: vs, k, hk, n => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; lia⟩
    rw [List.take_succ_cons, List.take_succ_cons, ConLecheX86.F2.Prove.F9.PinEq.go_cons, ConLecheX86.F2.Prove.F9.PinEq.go_cons,
      go_take ks vs k (by simp only [List.length_cons] at hk; lia) n]

theorem subst_zero (ks : List Name) (vs : List Level) : Level.subst ks vs .zero = .zero := rfl

/-- `Level.subst` depends on the lists only through `go`. -/
theorem subst_congr {ks ks' : List Name} {vs vs' : List Level}
    (h : ∀ n, Level.subst.go ks vs n = Level.subst.go ks' vs' n) : ∀ l, Level.subst ks vs l = Level.subst ks' vs' l
  | .zero => by rw [subst_zero, subst_zero]
  | .succ l => by rw [ConLecheX86.F2.Prove.F9.PinEq.subst_succ, ConLecheX86.F2.Prove.F9.PinEq.subst_succ, subst_congr h l]
  | .max l r => by rw [ConLecheX86.F2.Prove.F9.PinEq.subst_max, ConLecheX86.F2.Prove.F9.PinEq.subst_max, subst_congr h l, subst_congr h r]
  | .imax l r => by rw [ConLecheX86.F2.Prove.F9.PinEq.subst_imax, ConLecheX86.F2.Prove.F9.PinEq.subst_imax, subst_congr h l, subst_congr h r]
  | .param n => by rw [ConLecheX86.F2.Prove.F9.PinEq.subst_param, ConLecheX86.F2.Prove.F9.PinEq.subst_param, h]

theorem inst_bvar (ks : List Name) (us : List Level) (i : Nat) :
    (Expr.bvar i).instantiateLevelParams ks us = .bvar i := rfl
theorem inst_letE (ks : List Name) (us : List Level) (ty v b : Expr) :
    (Expr.letE ty v b).instantiateLevelParams ks us =
      .letE (ty.instantiateLevelParams ks us) (v.instantiateLevelParams ks us) (b.instantiateLevelParams ks us) := rfl
theorem inst_lit (ks : List Name) (us : List Level) (l : Literal) :
    (Expr.lit l).instantiateLevelParams ks us = .lit l := rfl
theorem inst_proj (ks : List Name) (us : List Level) (s : Name) (i : Nat) (e : Expr) :
    (Expr.proj s i e).instantiateLevelParams ks us = .proj s i (e.instantiateLevelParams ks us) := rfl

/-- `Expr.instantiateLevelParams` depends on the lists only through `Level.subst`. -/
theorem inst_congr {ks ks' : List Name} {us us' : List Level}
    (h : ∀ l, Level.subst ks us l = Level.subst ks' us' l) :
    ∀ e : Expr, e.instantiateLevelParams ks us = e.instantiateLevelParams ks' us'
  | .bvar i => by rw [inst_bvar, inst_bvar]
  | .fvar i ty => by rw [ConLecheX86.F2.Prove.F9.PinEq.inst_fvar, ConLecheX86.F2.Prove.F9.PinEq.inst_fvar, inst_congr h ty]
  | .sort u => by rw [ConLecheX86.F2.Prove.F9.PinEq.inst_sort, ConLecheX86.F2.Prove.F9.PinEq.inst_sort, h]
  | .const n vs => by
    rw [ConLecheX86.F2.Prove.F9.PinEq.inst_const, ConLecheX86.F2.Prove.F9.PinEq.inst_const, (funext h : Level.subst ks us = Level.subst ks' us')]
  | .app f a => by rw [ConLecheX86.F2.Prove.F9.PinEq.inst_app, ConLecheX86.F2.Prove.F9.PinEq.inst_app, inst_congr h f, inst_congr h a]
  | .lam ty b => by rw [ConLecheX86.F2.Prove.F9.PinEq.inst_lam, ConLecheX86.F2.Prove.F9.PinEq.inst_lam, inst_congr h ty, inst_congr h b]
  | .forallE ty b => by rw [ConLecheX86.F2.Prove.F9.PinEq.inst_forallE, ConLecheX86.F2.Prove.F9.PinEq.inst_forallE, inst_congr h ty, inst_congr h b]
  | .letE ty v b => by rw [inst_letE, inst_letE, inst_congr h ty, inst_congr h v, inst_congr h b]
  | .lit l => by rw [inst_lit, inst_lit]
  | .proj s i e => by rw [inst_proj, inst_proj, inst_congr h e]

/-- **The count**: a term instantiated at the first `k ≥ min |ks| |us|` names and levels of each list is the one at
the full lists (`Level.subst.go` zips them). -/
theorem inst_take (e : Expr) (ks : List Name) (us : List Level) (k : Nat) (hk : min ks.length us.length ≤ k) :
    e.instantiateLevelParams (ks.take k) (us.take k) = e.instantiateLevelParams ks us :=
  inst_congr (subst_congr (go_take ks us k hk)) e

theorem subE_take (e : Expr) (lp ps : List Name) (k : Nat) (hk : k = min ps.length lp.length) :
    ConLecheX86.F2.Prove.F9.PinEq.subE (lp.take k) (ps.take k) e = e.instantiateLevelParams lp (ps.map .param) := by
  show e.instantiateLevelParams (lp.take k) ((ps.take k).map .param) = _
  rw [List.map_take]
  exact inst_take e lp (ps.map .param) k (by rw [List.length_map, hk, Nat.min_comm]; exact Nat.le_refl _)

/-! ## The model on a found record -/

theorem beqP_atLps (v pin : ConstantVal) :
    v.beqP (pin.atLps v.levelParams) =
      (v.name == pin.name && v.type == pin.type.instantiateLevelParams pin.levelParams (v.levelParams.map .param)) := by
  simp only [ConstantVal.beqP, ConstantVal.atLps, beq_self_eq_true, Bool.and_true]

/-- **The stored `Quot` the view's lookup finds** (by the handle of `Quot`'s name) decodes to the constant con-leche
finds, and the model's `quotStoredLiftedH` is `beqP` of its value against the lifted pin at its names. -/
theorem stored_found {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle}
    (hn : st.decodeN n = some quotName) {c : CInfoH} (hf : V.findV st n = some c) :
    ∃ ci, st.decCI c = some ci ∧ quotStoredLiftedH st V =
      some (ci.toConstantVal.beqP ((quotAOf true).toConstantVal.atLps ci.toConstantVal.levelParams)) := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hV hf)
  have h1 := hV.find n quotName hn
  rw [hf, Option.bind_some, hci] at h1
  refine ⟨ci, hci, ?_⟩
  rw [quotStoredLiftedH_eq hV.decode]
  simp only [quotStoredLifted, ← h1]

/-- **No stored `Quot`**: the model's `quotStoredLiftedH` is `false`. -/
theorem stored_none {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle}
    (hn : st.decodeN n = some quotName) (hf : V.findV st n = none) : quotStoredLiftedH st V = some false := by
  have h1 := hV.find n quotName hn
  rw [hf, Option.bind_none] at h1
  rw [quotStoredLiftedH_eq hV.decode]
  simp only [quotStoredLifted, ← h1]

theorem stored_bit {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) (hwf : st.WF2) {n : Handle}
    (hn : st.decodeN n = some quotName) {c : CInfoH} (hf : V.findV st n = some c) {ci : ConstantInfo}
    (hci : st.decCI c = some ci) {hs : List (BitVec 32)}
    (hpin : PinRecAt st hs (recBase 16) (quotAOf true).toConstantVal) :
    quotStoredLiftedH st V = some ((c.cv.name == (hs.getD 641 0#32).toNat) &&
      (ci.toConstantVal.type == (quotAOf true).toConstantVal.type.instantiateLevelParams
        (quotAOf true).toConstantVal.levelParams (ci.toConstantVal.levelParams.map .param))) := by
  obtain ⟨ci', hci', h⟩ := stored_found hV hn hf
  rw [hci] at hci'
  cases hci'
  rw [h, beqP_atLps]
  have h1 : st.decodeN c.cv.name = some ci.name := decCI_name hci
  have h2 : st.decodeN (hs.getD 641 0#32).toNat = some (quotAOf true).toConstantVal.name := hpin.1
  rw [handle_beq hwf.toWF h1 h2]
  rfl

theorem ofNat32_eq {n : Nat} {c : BitVec 32} (hn : n < 2 ^ 32) : (BitVec.ofNat 32 n = c) ↔ n = c.toNat := by
  constructor
  · intro h; rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, h]

theorem fld_lt (w : BitVec 64) (a b : Nat) : ConLecheX86.Prove.Store.fld w a b < 2 ^ b := by
  simp only [ConLecheX86.Prove.Store.fld]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-! ## The found CREC: where it lies, and 32-bit reads inside its word list -/

/-- The environment's eight state words. -/
def EnvState (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-- **Where the found CREC lies, uniformly**: in ENV or in the overlay record
area; the environment's cells are that word list and the rest. -/
theorem crec_where {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    [XHost] (hr : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Rest : SepProp),
      rax = base + BitVec.ofNat 64 (8 * o) ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest ∧ WrOK base (8 * ws.length) ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨o, ⟨hax, hdx, hc⟩ | ⟨hax, hdx, hc⟩⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o, EnvState S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), hax,
      hdx, hc, hr.et_le, ?_, hacc.1, hr.eb_geom.2⟩
    unfold EnvCells EnvState; ac_rfl
  · refine ⟨e.rb, e.rws, e.rt, o, EnvState S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), hax,
      hdx, hc, hr.rt_le, ?_, hacc.2.2.2, (Nat.le_of_lt hr.rb_geom.2)⟩
    unfold EnvCells EnvState; ac_rfl

/-- `ea` is the 32-bit value `v` at byte `o` of word `j` of the word list at `a`. Stated by the proof before a
run, it lets the stepping tactic read a CREC's fields and a list's count inside ONE word list (a list may lie
anywhere below the area's limit, so the list's words are not split into cells). -/
def CAt32 (ea a : BitVec 64) (ws : List (BitVec 64)) (v : BitVec 32) : Prop :=
  ∃ j o, ea = a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o ∧ o + 4 ≤ 8 ∧ j < ws.length ∧
    v = (ws.getD j 0#64 >>> (8 * o)).setWidth 32

/-- A 32-bit load at a `CAt32` place. -/
theorem MemRd.of_cat32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {v : BitVec 32}
    (hc : CAt32 ea a ws v) (h : P ⊢ (a ↦₆₄* ws) ∗ F) : X86WP.MemRd (Satisfies P) ea .W32 v := by
  obtain ⟨j, o, rfl, hin, hj, rfl⟩ := hc
  exact MemRd.of_words64_word (w := .W32) h hin hj

attribute [local xside] MemRd.of_cat32

theorem lo32 (w : BitVec 64) : (w >>> (8 * 0)).setWidth 32 = BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow]
  lia

theorem hi32 (w : BitVec 64) : (w >>> (8 * 4)).setWidth 32 = BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow]
  lia

theorem cat32_at {ea a : BitVec 64} {ws : List (BitVec 64)} {o j b : Nat}
    (hea : ea = a + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * j + b)) (hb : b + 4 ≤ 8)
    (hj : o + j < ws.length) :
    CAt32 ea a ws ((ws.getD (o + j) 0#64 >>> (8 * b)).setWidth 32) := by
  refine ⟨o + j, b, ?_, hb, hj, rfl⟩
  rw [hea]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-! ## The cuts: the entry, and `quot_form_ok__b` (the call of `quot_lifted`, reached on three paths) -/

variable [XHost]

def BPre (x : CArgs QK) (t : MachineData) (a : Bool) (f' : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec.toNat = x.a.cv.name ∧ s.regs.rbp.toBitVec = x.a.L.addr ∧
  s.regs.r12.toBitVec.toNat = x.a.cv.type ∧ s.regs.r13.toBitVec = (if a then 1#64 else 0#64) ∧
  quotStoredLiftedH x.x.st x.x.V = some a ∧ x.a.k = .sound ∧ f' ≤ x.x.f ∧
  t.regs.r14.toBitVec = x.x.S ∧ t.regs.r15.toBitVec = x.x.B ∧ CvA.ok x.x.st ⟨x.a.L, x.a.cv⟩ ∧ PRep x.x ∧
  x.x.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat ∧ PAcc x.x ∧ x.a.L.acc ∧ StackArea x.x.lo t.regs.rsp.toBitVec ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at `quot_form_ok__b` (`r` = `rsp`): the return cell, the four saved registers, the block and the
callee's return cell as bytes, the stack area below, the cells with the fuel `f'`, the caller's frame. -/
def BMem (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) (f' : Nat) (r : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ (((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (r + 16#64) 8 ∗
    memRegion (r + 8#64) 8 ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
    memRegion x.x.lo ((r - 8#64).toNat - x.x.lo.toNat)) ∗ (PCells x.x f' ∗ x.a.L.cells) ∗ R

omit [XHost] in
/-- `sete` of the two bits: `eax` = 1 iff `rax`'s bit `b` and `r13`'s bit `a` are equal. -/
theorem sete_bit (a b : Bool) (u v : BitVec 64) (hu : u = if b then 1#64 else 0#64)
    (hv : v = if a then 1#64 else 0#64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((0#64).replaceLow
      (BitVec.ofNat 8 (BitVec.setWidth 32 u == BitVec.setWidth 32 v).toNat))) = if (a == b) then 1#64 else 0#64 := by
  subst hu hv; cases a <;> cases b <;> decide

omit [XHost] in
/-- The 56-byte frame (four saved registers, the 24-byte block) and the callee's return cell, given back
(`r` = the block's `rsp`, the entry's `rsp` = `r + 56`). -/
theorem frame_close56 (lo r : BitVec 64) (h : lo.toNat + 64 ≤ (r + 56#64).toNat) (v1 v2 v3 v4 : BitVec 64) :
    ((r + 24#64) ↦₆₄ v4) ∗ ((r + 32#64) ↦₆₄ v3) ∗ ((r + 40#64) ↦₆₄ v2) ∗ ((r + 48#64) ↦₆₄ v1) ∗
      memRegion (r + 16#64) 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 8#64).toNat - lo.toNat) ⊢ memRegion lo ((r + 56#64).toNat - lo.toNat) := by
  have hc := QuotHit.fc_close lo (r + 56#64) h (memRegion (r + 56#64 - 40#64) 8) (memRegion (r + 56#64 - 48#64) 8)
    (memRegion (r + 56#64 - 56#64) 8) (entails_refl _) (entails_refl _) (entails_refl _) v1 v2 v3 v4
  have e1 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r + 56#64 - 64#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8] at hc
  exact hc

/-- **A return** of `quot_form_ok` from `quot_form_ok__b` with the model's answer in `rax`: the cells (fuel
`f' ≤ f`), the frame given back. -/
theorem b_ret {x : CArgs QK} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat} {r : BitVec 64}
    (hf : f' ≤ x.x.f) (hT : t.regs.rsp.toBitVec = r + 56#64) (hlo : x.x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (b : Bool)
    (hb : quotFormOkH x.x.st x.x.V x.a.k x.a.cv = some b)
    (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    {v1 v2 v3 v4 : BitVec 64}
    (hm : st.dmem ⊨ ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((((r + 24#64) ↦₆₄ v4) ∗ ((r + 32#64) ↦₆₄ v3) ∗
      ((r + 40#64) ↦₆₄ v2) ∗ ((r + 48#64) ↦₆₄ v1) ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 8#64) 8 ∗
      memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗ memRegion x.x.lo ((r - 8#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ x.a.L.cells) ∗ R)) :
    formC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hb, hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [formC, pC, qkSig, MachineData.noMem]
  have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (frame_close56 _ _ (by rw [← hT]; exact hlo) v1 v2 v3 v4))) hm
  rw [← hT] at h3
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ x.a.L.cells ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    simp only [PCells, HCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

omit [XHost] in
/-- `BMem` at the entry's `rsp` less 56, in the entry's offsets. -/
theorem bmem_at (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) (f' : Nat) (r : BitVec 64) :
    BMem x R ra t f' (r - 56#64) = ((r ↦₆₄ ra.toBitVec) ∗ (((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗
      memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion x.x.lo ((r - 64#64).toNat - x.x.lo.toNat)) ∗
      (PCells x.x f' ∗ x.a.L.cells) ∗ R) := by
  simp only [BMem]
  have e1 : r - 56#64 + 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 56#64 + 24#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 56#64 + 32#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 56#64 + 40#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 56#64 + 48#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 56#64 + 16#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 56#64 - 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

inductive Cut | entry | b (a : Bool) (f' : Nat)

def cuts2 (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "quot_form_ok" | .b _ _ => "quot_form_ok__b"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ formC.args x s ∧ formC.acc x s
    | .b a f' => fun s => BPre x t a f' s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (formC.pre x t.noMem ∗ R))
    | .b _ f' => fun s => SepProp.Satisfies (BMem x R ra t f' s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 1
    | .b _ _ => fun _ => 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem r_b {k : Nat} (hk : XInfixAt code k) (hL : liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted"))
    (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) (a : Bool) (f' : Nat) :
    (cuts2 x R ra t).Region (formC.Outcome 0 x R ra t) (.b a f') := by
  xenter hk
  obtain ⟨hr56, h14', h15', hdf, hkept, hbx, hbp, h12, h13, hA, hsnd, hf', h14, h15, hok, hrep, hneed, hpacc,
    hlacc, hsa, hal⟩ := hpre
  have hsa0 := hsa
  have hst : StackAt 64 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd64, hwr64⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have := hwr64.sub 0 8 (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 by
      rw [hr56]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  simp only [BMem, PCells, HCells] at hmem
  xrun hk
  xcallHe hL with (⟨{ x.x with f := f' }, x.a⟩ : CArgs QK) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [BMem, liftedC, ConLecheX86.F2.Prove.F9.PinsB.QuotPin.liftedC, pC, qkSig, PCells, HCells, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, ⟨?_, hbx, hbp, h12, hok⟩,
      ⟨hrep.img, hrep.env, hrep.okv, hrep.pins, Nat.lt_of_le_of_lt hf' hrep.fuel, hrep.slack⟩, ?_⟩
    · show s.regs.r14.toBitVec = x.x.S
      rw [h14']; exact h14
    · show s.regs.r15.toBitVec = x.x.B
      rw [h15']; exact h15
    · show (4#64 : BitVec 64).toNat = x.a.k.slot
      rw [hsnd]; rfl
    · show x.x.lo.toNat + 64 ≤ (s.regs.rsp.toBitVec - 8).toNat
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    refine ⟨hpacc, hlacc, ?_⟩
    show StackArea x.x.lo (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 64 by rw [hr56]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hsa0.below (by lia)
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw8
    · exact hw8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [liftedC, pC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    obtain ⟨b1, hb1, hr1⟩ := hres1
    have hr1' : s1.regs.rax.toBitVec = if b1 then 1#64 else 0#64 := hr1
    simp only [PCells, HCells, qkSig]
    have hrdS : RdOK (s.regs.rsp.toBitVec - 8#64) (64 + 8) := by
      have e : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hr56]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [← e]; exact hrd64
    xrun hk
    xend
    have hb1' : quotLiftedH x.x.st QuotKind.sound x.a.cv = some b1 := hsnd ▸ hb1
    have hmodel : quotFormOkH x.x.st x.x.V x.a.k x.a.cv = some (a == b1) := by
      rw [hsnd]; simp [quotFormOkH, hA, hb1']
    refine b_ret (f' := f1) (r := s.regs.rsp.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (Nat.le_trans hf1 hf') hr56 (by lia)
      (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hr56]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ?_ ?_ (a == b1) hmodel
      (sete_bit a b1 _ _ hr1' h13) ?_
    · exact ⟨rfl, rfl, rfl, rfl, h14', h15'⟩
    · exact hkept
    · simp only [PCells, HCells] at hm ⊢
      xsep hm

/-- The contract's `pre`, unfolded. -/
theorem fo_pre (x : CArgs QK) (t : MachineData) :
    formC.pre x t = PCells x.x x.x.f ∗ x.a.L.cells ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

omit [XHost] in
theorem slot_four {k : QuotKind} (h : k.slot = 4) : k = .sound := by
  cases k <;> simp_all [QuotKind.slot]

omit [XHost] in
/-- Every kind but `sound`: the model answers `true`. -/
theorem not_sound_true (st : Store) (V : EnvV) (cv : CValH) {k : QuotKind} (h : k.slot ≠ 4) :
    quotFormOkH st V k cv = some true := by
  cases k <;> simp_all [quotFormOkH, QuotKind.slot]

/-! ## The map block of the `pin_eqe` call -/

omit [XHost] in
/-- `cmpq %rsi, %rdx; cmovbq %rdx, %rsi` on the two zero-extended counts: their minimum. -/
theorem cmov_min {n m : Nat} (hn : n < 2 ^ 32) (c : BitVec 32) (hc : c.toNat = m) :
    (if (BitVec.setWidth 64 (BitVec.ofNat 32 n)).ult (BitVec.setWidth 64 c) = true then
      BitVec.setWidth 64 (BitVec.ofNat 32 n) else BitVec.setWidth 64 c) = BitVec.ofNat 64 (min n m) := by
  have h1 : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by lia)]
  have hcl := c.isLt
  have h2 : (BitVec.setWidth 64 c).toNat = m := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), hc]
  split
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq, h1, h2] at h
    apply BitVec.eq_of_toNat_eq
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq, h1, h2] at h
    apply BitVec.eq_of_toNat_eq
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia

omit [XHost] in
theorem getD_slice (ws : List (BitVec 64)) (p L i : Nat) (hi : i < L) :
    ((ws.drop p).take L).getD i 0#64 = ws.getD (p + i) 0#64 := by
  simp [List.getD_eq_getElem?_getD, hi, List.getElem?_drop]

omit [XHost] in
theorem mapM_take {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} (k : Nat), l.mapM f = some r → (l.take k).mapM f = some (r.take k)
  | [], r, k, h => by simp at h; subst h; simp
  | _ :: _, _, 0, _ => by simp
  | a :: l, r, k + 1, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [List.take_succ_cons, List.mapM_cons, hb, mapM_take k hbs]

omit [XHost] in
/-- The pin's first `k` level-parameter handles decode to the first `k` names. -/
theorem lpH_names_take {st : Store} {hs : List (BitVec 32)} {b : Nat} {cv : ConstantVal}
    (hp : PinRecAt st hs b cv) (k : Nat) (hk : k ≤ cv.levelParams.length) :
    (QuotHit.lpH hs b k).mapM st.decodeN = some (cv.levelParams.take k) := by
  refine QuotHit.mapM_of_getElem (by rw [QuotHit.lpH_length, List.length_take, Nat.min_eq_left hk])
    fun i hi => ?_
  rw [QuotHit.lpH_get]
  simp only [List.getElem_take]
  exact hp.2.2.2 i _ (List.getElem?_eq_getElem _)

omit [XHost] in
theorem slice_u32 (ws : List (BitVec 64)) (p L j : Nat) (hj : (j + 1) / 2 < L) :
    ConLecheX86.Prove.F1.Decl.u32At ((ws.drop p).take L) 0 (j + 1) = u32At ws p (j + 1) := by
  simp only [ConLecheX86.Prove.F1.Decl.u32At, u32At, ConLecheX86.Prove.Store.fld, Nat.zero_add, getD_slice _ _ _ _ hj]
  rfl

omit [XHost] in
/-- `movl %eax, %r13d` of a 0/1 word. -/
theorem bit_mov (b : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (if b then 1#64 else 0#64)) = if b then 1#64 else 0#64 := by
  cases b <;> decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x R ra t).Region (formC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hok⟩, hrep, hneed⟩,
    ⟨⟨hsacc, heacc, hhacc⟩, hlacc, hsa⟩⟩ := hpre
  simp only [qkSig] at hneed hdi hsi hdx hcx hok hlacc
  have hk4 : x.a.k.slot ≤ 4 := by cases x.a.k <;> decide
  have hsa0 := hsa
  rw [fo_pre]
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 64 (by lia), QuotHit.region64]
  have hst : StackAt 64 s.regs.rsp.toBitVec := hsa.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd64, hwr64⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw48 : WrOK (s.regs.rsp.toBitVec - 48#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw56 : WrOK (s.regs.rsp.toBitVec - 56#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw64 : WrOK (s.regs.rsp.toBitVec - 64#64) 8 := hwr64.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  have hpacc : PAcc x.x := ⟨hsacc, heacc, hhacc⟩
  rw [hlen] at hhacc
  rw [← h14] at hhacc
  have hrQ : RdOK (s.regs.r14.toBitVec + 8236#64) 4 := by
    have := hhacc.sub 44 4 (by lia)
    rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 44 = s.regs.r14.toBitVec + 8236#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrH (j : Nat) (hj : j + 4 ≤ 16384) : RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 (8192 + j)) 4 := by
    have := hhacc.sub j 4 (by lia)
    rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at this
  have hr641 : RdOK (s.regs.r14.toBitVec + 10756#64) 4 := hrH 2564 (by lia)
  have hr642 : RdOK (s.regs.r14.toBitVec + 10760#64) 4 := hrH 2568 (by lia)
  have hr643 : RdOK (s.regs.r14.toBitVec + 10764#64) 4 := hrH 2572 (by lia)
  have hrep0 := hrep
  obtain ⟨himg, henv, hokv, hpins, hfuel, -⟩ := hrep0
  have hdQ := pins_wk hpins .quotName
  simp only [WkN.idx, WkN.name] at hdQ
  simp only [PCells, HCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hja
    exfalso
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hja
    lia
  ·
    rename_i hja hne
    xend
    have hmodel : quotFormOkH x.x.st x.x.V x.a.k x.a.cv = some true := by
      refine not_sound_true _ _ _ (fun h4 => ?_)
      have e : s.regs.rdi.toBitVec = 4#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hdi, h4]; rfl
      rw [e] at hne; exact absurd hne (by decide)
    rw [h14, h15] at hm
    refine ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pc_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept true
      hmodel rfl ?_
    show _ ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((PCells x.x x.x.f ∗ x.a.L.cells ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R)
    rw [← hsp]
    rw [stack_split x.x.lo s.regs.rsp.toBitVec 64 (by lia), QuotHit.region64]
    simp only [PCells, HCells] at hm ⊢
    xsep hm
  rename_i hja hq _
  have hsnd : x.a.k = .sound := by
    apply slot_four; rw [← hdi, hq]; rfl
  xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, (x.x.hs.getD 11 0#32).toNat, 0, x.x.f⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨himg, henv, node_of_decodeN hdQ, ?_⟩, hfuel⟩
    simp only [callEntry, Reg64s.set64, Reg64s.get64, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 11 0#32).isLt; lia)
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64]
    rw [h14, h15]; exact ⟨hsacc, heacc⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8)
    rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw64
    · exact hw64
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [ConLecheX86.F2.Prove.Env.envFindC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    obtain ⟨hres, hdi1, h91, h101, h111⟩ := hres1
    rcases hfv : x.x.V.findV x.x.st (x.x.hs.getD 11 0#32).toNat with _ | c
    ·
      simp only [hfv] at hres
      obtain ⟨hax, hdx1⟩ := hres
      have hstn := stored_none hokv hdQ hfv
      xrun hk
      xcut (.b false f1)
      · refine ⟨?_, h14', h15', rfl, hkept, hsi, hdx, hcx, rfl, hstn, hsnd, hf1, ?_, ?_, hok, hrep, ?_, hpacc,
          hlacc, ?_, ?_⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
          rw [BitVec.sub_add_cancel, hsp]
        · rw [← h14']; exact h14
        · rw [← h15']; exact h15
        · rw [← hsp]; exact hneed
        · rw [← hsp]; exact hsa0
        · rw [← hsp]; exact hal
      · show m ⊨ BMem x R ra t f1 (s.regs.rsp.toBitVec - 56#64)
        rw [bmem_at, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        rw [h14, h15] at hm
        simp only [PCells, HCells]
        xsep hm
    ·
      simp only [hfv] at hres
      have hres' : CRecAt x.x.e c s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := hres
      have hnz : s1.regs.rax.toBitVec ≠ 0#64 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hres'
      obtain ⟨base, ws, lim, o, Rest, hax, hdx1, hcr, hlim, hcells, hwrb, hgeo⟩ :=
        crec_where henv heacc hres' s.regs.r14.toBitVec
      obtain ⟨ci, hci, hstf⟩ := stored_found hokv hdQ hfv
      obtain ⟨ho6, hnm, hlps, hty, -⟩ := hcr
      have hnm' : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 0 32 = c.cv.name := hnm
      have hty' : ConLecheX86.Prove.Store.fld (ws.getD (o + 2) 0#64) 0 32 = c.cv.type := hty
      have hc8 : CAt32 (s1.regs.rax.toBitVec + 8#64) base ws (BitVec.ofNat 32 c.cv.name) := by
        have := cat32_at (ea := s1.regs.rax.toBitVec + 8#64) (a := base) (ws := ws) (o := o) (j := 1) (b := 0)
          (by rw [hax]) (by lia) (by lia)
        rwa [lo32, hnm'] at this
      have hc12 : CAt32 (s1.regs.rax.toBitVec + 12#64) base ws
          (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32)) := by
        have := cat32_at (ea := s1.regs.rax.toBitVec + 12#64) (a := base) (ws := ws) (o := o) (j := 1) (b := 4)
          (by rw [hax]) (by lia) (by lia)
        rwa [hi32] at this
      have hc16 : CAt32 (s1.regs.rax.toBitVec + 16#64) base ws (BitVec.ofNat 32 c.cv.type) := by
        have := cat32_at (ea := s1.regs.rax.toBitVec + 16#64) (a := base) (ws := ws) (o := o) (j := 2) (b := 0)
          (by rw [hax]) (by lia) (by lia)
        rwa [lo32, hty'] at this
      have hrO (j : Nat) (hj : 8 * o + j + 4 ≤ 8 * ws.length) :
          RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 j) 4 := by
        rw [hax, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact RdOK.of_wr (hwrb.sub _ 4 hj)
      have hr8 : RdOK (s1.regs.rax.toBitVec + 8#64) 4 := hrO 8 (by lia)
      have hr12 : RdOK (s1.regs.rax.toBitVec + 12#64) 4 := hrO 12 (by lia)
      have hr16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := hrO 16 (by lia)
      erw [hcells]
      have hP640 : s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 640) = s.regs.r14.toBitVec + 10752#64 := by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [QuotHit.w32_split (s.regs.r14.toBitVec + 8192#64) x.x.hs 640 (by lia), hP640,
        QuotHit.drop4 _ _ _ (by lia)]
      clear hdi1 h91 h101 h111 hres hres' hrH hrO
      have hid := fun (_ : Unit) => (⟨hF, hE, hmem, hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hcx, hok,
        hrep, hneed, hsacc, heacc, hhacc, hlacc, hsa, hk4, hsa0, h14', h15', hrd64, hwr64, hw8, hw16, hw24, hw32,
        hw40, hw48, hw56, hw64, hlen, hpacc, hrQ, hr642, hr643, himg, henv, hokv, hpins, hfuel, hdQ, hja, hq, hsnd,
        hf1, hfv, hax, hdx1, hlim, hcells, hwrb, hgeo, hci, hstf, ho6, hnm, hlps, hty, hnm', hty', hc12, hc16, hr12,
        hr16, hP640⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hF hE hmem hsp hsaved hdf hkept hal h14 h15 hdi hsi hdx hcx hok hrep hneed hsacc heacc hhacc hlacc hsa
        hk4 hsa0 h14' h15' hrd64 hwr64 hw8 hw16 hw24 hw32 hw40 hw48 hw56 hw64 hlen hpacc hrQ hr642 hr643 himg henv
        hokv hpins hfuel hdQ hja hq hsnd hf1 hfv hax hdx1 hlim hcells hwrb hgeo hci hstf ho6 hnm hlps hty hnm' hty'
        hc12 hc16 hr12 hr16 hP640
      xrun hk
      all_goals (refine match hid () with
        | ⟨hF, hE, hmem, hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hcx, hok, hrep, hneed, hsacc, heacc,
          hhacc, hlacc, hsa, hk4, hsa0, h14', h15', hrd64, hwr64, hw8, hw16, hw24, hw32, hw40, hw48, hw56, hw64,
          hlen, hpacc, hrQ, hr642, hr643, himg, henv, hokv, hpins, hfuel, hdQ, hja, hq, hsnd, hf1, hfv, hax, hdx1,
          hlim, hcells, hwrb, hgeo, hci, hstf, ho6, hnm, hlps, hty, hnm', hty', hc12, hc16, hr12, hr16,
          hP640⟩ => ?_; clear hid)
      have e1 : s.regs.r14.toBitVec + 10756#64 = s.regs.r14.toBitVec + 10752#64 + 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.r14.toBitVec + 10760#64 = s.regs.r14.toBitVec + 10752#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e3 : s.regs.r14.toBitVec + 10764#64 = s.regs.r14.toBitVec + 10752#64 + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e4 : s.regs.r14.toBitVec + 10768#64 = s.regs.r14.toBitVec + 10752#64 + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1] at hr641
      rw [e2] at hr642
      rw [e3] at hr643
      rw [e1, e2, e3, e4]
      clear e1 e2 e3 e4
      generalize hPv : s.regs.r14.toBitVec + 10752#64 = Pv at hr641 hr642 hr643 ⊢
      have hpin := hpins.recAt rec_lifted_type
      have hwf : x.x.st.WF2 := hrep.img.wf2
      have hbit := stored_bit hokv hwf hdQ hfv hci hpin
      have hn32 : c.cv.name < 2 ^ 32 := by rw [← hnm']; exact fld_lt _ _ _
      have hid := fun (_ : Unit) => (⟨hF, hE, hmem, hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hcx, hok,
        hrep, hneed, hsacc, heacc, hhacc, hlacc, hsa, hk4, hsa0, h14', h15', hrd64, hwr64, hw8, hw16, hw24, hw32,
        hw40, hw48, hw56, hw64, hlen, hpacc, hrQ, himg, henv, hokv, hpins, hfuel, hdQ, hja, hq, hsnd, hf1, hfv, hnz,
        hax, hdx1, hlim, hcells, hwrb, hgeo, hci, hstf, ho6, hnm, hlps, hty, hnm', hty', hc16, hr16, hP640, hPv,
        hr642, hr643, hpin, hwf, hbit, hn32⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _)
      clear hF hE hmem hsp hsaved hdf hkept hal h14 h15 hdi hsi hdx hcx hok hrep hneed hsacc heacc hhacc hlacc hsa
        hk4 hsa0 h14' h15' hrd64 hwr64 hw8 hw16 hw24 hw32 hw40 hw48 hw56 hw64 hlen hpacc hrQ himg henv hokv hpins
        hfuel hdQ hja hq hsnd hf1 hfv hnz hax hdx1 hlim hcells hwrb hgeo hci hstf ho6 hnm hlps hty hnm' hty' hc16
        hr16 hP640 hPv hr642 hr643 hpin hwf hbit hn32
      xstep 4
      all_goals (refine match hid () with
        | ⟨hF, hE, hmem, hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hcx, hok, hrep, hneed, hsacc, heacc,
          hhacc, hlacc, hsa, hk4, hsa0, h14', h15', hrd64, hwr64, hw8, hw16, hw24, hw32, hw40, hw48, hw56, hw64,
          hlen, hpacc, hrQ, himg, henv, hokv, hpins, hfuel, hdQ, hja, hq, hsnd, hf1, hfv, hnz, hax, hdx1, hlim,
          hcells, hwrb, hgeo, hci, hstf, ho6, hnm, hlps, hty, hnm', hty', hc16, hr16, hP640, hPv, hr642, hr643,
          hpin, hwf, hbit, hn32⟩ => ?_; clear hid)
      ·
        rename_i hne
        have hne' : (c.cv.name == (x.x.hs.getD 641 0#32).toNat) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          rw [beq_eq_false_iff_ne] at hne; exact hne ((ofNat32_eq hn32).mpr h)
        rw [hne', Bool.false_and] at hbit
        xcut (.b false f1)
        · refine ⟨?_, h14', h15', rfl, hkept, hsi, hdx, hcx, rfl, hbit, hsnd, hf1, ?_, ?_, hok, hrep, ?_, hpacc,
            hlacc, ?_, ?_⟩
          · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
            rw [BitVec.sub_add_cancel, hsp]
          · rw [← h14']; exact h14
          · rw [← h15']; exact h15
          · rw [← hsp]; exact hneed
          · rw [← hsp]; exact hsa0
          · rw [← hsp]; exact hal
        · show m ⊨ BMem x R ra t f1 (s.regs.rsp.toBitVec - 56#64)
          rw [bmem_at, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
          simp only [PCells, HCells]
          rw [← h14, ← h15, hcells, QuotHit.w32_split _ _ 640 (by lia), hP640, QuotHit.drop4 _ _ _ (by lia), hPv]
          xsep hm
      ·
        rename_i heq
        have hheq : c.cv.name = (x.x.hs.getD 641 0#32).toNat := (ofNat32_eq hn32).mp heq
        have hbeq : (c.cv.name == (x.x.hs.getD 641 0#32).toNat) = true := by rw [beq_iff_eq]; exact hheq
        rw [hbeq, Bool.true_and] at hbit
        have hlps' : ListAt ws lim (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) c.cv.lps := hlps
        generalize hpdef : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 = p at hlps' ⊢
        have hp32 : p < 2 ^ 32 := by rw [← hpdef]; exact fld_lt _ _ _
        obtain ⟨hpL, hcnt0, hlv⟩ := hlps'
        have hLW : 1 ≤ listWords c.cv.lps.length := by simp only [listWords]; lia
        have hQeq : s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 p) * 8#64 =
            base + BitVec.ofNat 64 (8 * p) := by
          rw [hdx1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        generalize hQv : s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 p) * 8#64 = Qv
        rw [hQv] at hQeq
        have hcntC : CAt32 Qv base ws (BitVec.ofNat 32 c.cv.lps.length) := by
          refine ⟨p, 0, by rw [hQeq]; simp, by lia, by lia, ?_⟩
          rw [lo32]
          congr 1
          rw [← hcnt0]
          rfl
        have hrC : RdOK Qv 4 := by rw [hQeq]; exact RdOK.of_wr (hwrb.sub _ 4 (by lia))
        have hid := fun (_ : Unit) => (⟨hF, hE, hmem, hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hcx,
          hok, hrep, hneed, hsacc, heacc, hhacc, hlacc, hsa, hk4, hsa0, h14', h15', hrd64, hwr64, hw8, hw16, hw24,
          hw32, hw64, hlen, hpacc, hrQ, himg, henv, hokv, hpins, hfuel, hdQ, hja, hq, hsnd, hf1, hfv, hnz, hax,
          hdx1, hlim, hcells, hwrb, hgeo, hci, hstf, ho6, hnm, hlps, hty, hnm', hty', hc8, hr8, hP640, hPv, hr641,
          hpin, hwf, hbit, hn32, heq, hheq, hbeq, hpdef, hp32, hpL, hcnt0, hlv, hLW, hQeq, hQv⟩ : _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
        clear hF hE hmem hsp hsaved hdf hkept hal h14 h15 hdi hsi hdx hcx hok hrep hneed hsacc heacc hhacc hlacc hsa
          hk4 hsa0 h14' h15' hrd64 hwr64 hw8 hw16 hw24 hw32 hw64 hlen hpacc hrQ himg henv hokv hpins hfuel hdQ hja
          hq hsnd hf1 hfv hnz hax hdx1 hlim hcells hwrb hgeo hci hstf ho6 hnm hlps hty hnm' hty' hc8 hr8 hP640 hPv
          hr641 hpin hwf hbit hn32 heq hheq hbeq hpdef hp32 hpL hcnt0 hlv hLW hQeq hQv
        xrun hk
        all_goals (refine match hid () with
          | ⟨hF, hE, hmem, hsp, hsaved, hdf, hkept, hal, h14, h15, hdi, hsi, hdx, hcx, hok, hrep, hneed, hsacc,
            heacc, hhacc, hlacc, hsa, hk4, hsa0, h14', h15', hrd64, hwr64, hw8, hw16, hw24, hw32, hw64, hlen, hpacc,
            hrQ, himg, henv, hokv, hpins, hfuel, hdQ, hja, hq, hsnd, hf1, hfv, hnz, hax, hdx1, hlim, hcells, hwrb,
            hgeo, hci, hstf, ho6, hnm, hlps, hty, hnm', hty', hc8, hr8, hP640, hPv, hr641, hpin, hwf, hbit, hn32,
            heq, hheq, hbeq, hpdef, hp32, hpL, hcnt0, hlv, hLW, hQeq, hQv⟩ => ?_; clear hid)
        have hdv := decCV_iff.mp (decCI_cv hci)
        have hnl : ci.toConstantVal.levelParams.length = c.cv.lps.length := mapM_some_length hdv.2.1
        have hml : (x.x.hs.getD 643 0#32).toNat = (quotAOf true).toConstantVal.levelParams.length :=
          hpin.2.2.1
        have hpin2 : x.x.st.decodeE (x.x.hs.getD 642 0#32).toNat = some (quotAOf true).toConstantVal.type :=
          hpin.2.1
        have hn32' : c.cv.lps.length < 2 ^ 32 := by rw [← hcnt0]; exact fld_lt _ _ _
        have hty32 : c.cv.type < 2 ^ 32 := by rw [← hty']; exact fld_lt _ _ _
        have hbd : 640 + 4 + (quotAOf true).toConstantVal.levelParams.length ≤ 4096 :=
          QuotHit.rec_bound rec_lifted_type
        have hrb : recBase 16 = 640 := rfl
        have hLWd : listWords c.cv.lps.length = (c.cv.lps.length + 2) / 2 := rfl
        obtain ⟨kk, hkk⟩ : ∃ kk, kk = min ci.toConstantVal.levelParams.length
            (quotAOf true).toConstantVal.levelParams.length := ⟨_, rfl⟩
        have hcm := cmov_min hn32' (x.x.hs.getD 643 0#32) hml
        rw [show min c.cv.lps.length (quotAOf true).toConstantVal.levelParams.length = kk by rw [hkk, hnl]] at hcm
        have hH : X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.x.hs =
            X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) (x.x.hs.take 640) ∗
            X86WP.Heap.pointsToWords32 Pv (x.x.hs.drop 640) := by
          rw [QuotHit.w32_split _ _ 640 (by lia), hP640, hPv]
        have hW : (base ↦₆₄* ws) = (base ↦₆₄* ws.take p) ∗
            ((Qv ↦₆₄* (ws.drop p).take (listWords c.cv.lps.length)) ∗
            ((Qv + BitVec.ofNat 64 (8 * listWords c.cv.lps.length)) ↦₆₄*
              (ws.drop p).drop (listWords c.cv.lps.length))) := by
          rw [QuotHit.w64_split base ws p (by lia), ← hQeq,
            QuotHit.w64_split Qv (ws.drop p) (listWords c.cv.lps.length) (by rw [List.length_drop]; lia)]
        have hA : s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * (recBase 16 + 4)) = Pv + 16#64 := by
          rw [show 4 * (recBase 16 + 4) = 2576 from rfl, ← hPv]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [← QuotHit.drop4 Pv x.x.hs 640 (by lia), ← hH, hW, hcm]
        xcallHe hE with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.x.st, x.x.img.us, x.x.hs, Qv,
            (ws.drop p).take (listWords c.cv.lps.length), s.regs.rsp.toBitVec - 56#64, recBase 16 + 4, 0,
            QuotHit.lpH x.x.hs (recBase 16) kk, c.cv.lps.take kk,
            (quotAOf true).toConstantVal.levelParams.take kk, ci.toConstantVal.levelParams.take kk,
            x.x.lo, x.x.lim, c.cv.type, (x.x.hs.getD 642 0#32).toNat, ci.toConstantVal.type,
            (quotAOf true).toConstantVal.type⟩ : ConLecheX86.F2.Prove.F9.PinEq.PArgs Expr) (frame := F2)
        case hd => decide
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, ConLecheX86.F2.Prove.F9.PinEq.PCells, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64, StoreCells2, LimitCell]
          rw [hA, QuotHit.lpH_length]
          rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
          xnormt
          xent
        case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => first | rfl | exact hdf
        case hargs =>
          simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨trivial, trivial, trivial, ?_, ?_, hwf, hrep.img.arena, ?_, hdv.2.2, hpin2, ?_⟩
          · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt hty32, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hty32 (by decide))]
          · have := (x.x.hs.getD 642 0#32).isLt
            simp only [BitVec.toNat_setWidth]
            lia
          · refine ⟨fun j hj => (QuotHit.lpH_get _ _ _ j hj).symm, ?_, by rw [hlen]; lia, ?_, ?_, ?_, ?_,
              lpH_names_take hpin kk (by lia), mapM_take kk hdv.2.1⟩
            · rw [QuotHit.lpH_length, hlen, hrb]; lia
            · rw [QuotHit.lpH_length, List.length_take]; lia
            · intro j hj
              rw [List.length_take] at hj
              simp only [List.getElem_take]
              rw [slice_u32 _ _ _ _ (by simp only [listWords]; lia)]
              exact hlv j (by lia)
            · rw [List.length_take, List.length_take, List.length_drop]; simp only [listWords]; lia
            · rw [List.length_take]; simp only [listWords]; lia
          · have := hrep.slack; simp only [cSlack] at this; lia
        case hacc =>
          simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, callEntry, MachineData.noMem]
          refine ⟨?_, by rw [hlen]; exact hhacc, ?_, ?_, ?_, ?_⟩
          · rw [h15]; exact hsacc.2.1
          · rw [hQeq]
            exact RdOK.of_wr (hwrb.sub _ _ (by rw [List.length_take, List.length_drop]; simp only [listWords]; lia))
          · rw [h14]; exact (RdOK.of_wr hsacc.1).sub 56 8 (by lia)
          · have h := hrd64.sub 8 24 (by lia)
            rwa [show s.regs.rsp.toBitVec - 64#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
          · have h := hsa.below (n := 64) (by lia)
            rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8)
          rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
          · exact RdOK.of_wr hw64
          · exact hw64
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
        case hret =>
          intro s2 hres2
          simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC] at hres2
          obtain ⟨hax2, -⟩ := hres2
          rw [pinEqE_eq hdv.2.2, subE_take _ _ _ _ hkk] at hax2
          obtain ⟨bt, hbt⟩ : ∃ bt, (ci.toConstantVal.type == (quotAOf true).toConstantVal.type.instantiateLevelParams
              (quotAOf true).toConstantVal.levelParams (ci.toConstantVal.levelParams.map .param)) = bt := ⟨_, rfl⟩
          rw [hbt] at hax2 hbit
          xrun hk
          xcut (.b bt f1)
          · refine ⟨?_, h14', h15', rfl, hkept, hsi, hdx, hcx, ?_, hbit, hsnd, hf1, ?_, ?_, hok, hrep, ?_, hpacc,
              hlacc, ?_, ?_⟩
            · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
              rw [BitVec.sub_add_cancel, hsp]
            · have hax3 : s2.regs.rax.toBitVec = if bt then 1#64 else 0#64 := hax2
              show BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) = _
              rw [hax3]; exact bit_mov bt
            · rw [← h14']; exact h14
            · rw [← h15']; exact h15
            · rw [← hsp]; exact hneed
            · rw [← hsp]; exact hsa0
            · rw [← hsp]; exact hal
          · show m ⊨ BMem x R ra t f1 (s.regs.rsp.toBitVec - 56#64)
            rw [bmem_at, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
            simp only [PCells, HCells, StoreCells2, LimitCell]
            rw [← h14, ← h15, hcells, hW]
            simp only [ConLecheX86.F2.Prove.F9.PinEq.eqeC, ConLecheX86.F2.Prove.F9.PinEq.pinC, ConLecheX86.F2.Prove.F9.PinEq.PCells, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64] at hm
            rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
            xsep hm

/-- The code `b0 ++ b1 ++ b2` meets `formC`, relative to its three callees. -/
theorem form_meets_code {k : Nat} (hk : XInfixAt code k)
    (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (hL : liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted")) :
    formC.Meets 0 (Kraken.Labels.label! "quot_form_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 x R ra t).runs_label
    (fun | .entry => r_entry hk hF hE x R ra t | .b a f' => r_b hk hL x R ra t a f') .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsB.QuotForm

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotPin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.QuotPin

variable [XHost]

end ConLecheX86.F2.Prove.F9.PinsB.QuotPin
