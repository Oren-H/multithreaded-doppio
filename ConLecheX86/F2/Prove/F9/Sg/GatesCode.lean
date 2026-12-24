import ConLecheX86.F2.Prove.F9.Sg.GatesLib
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

namespace StrPin

def b0 : Program := ⸨prog|
str_cert_pin:
  subq $104, %rsp
  callq sg_str_env
  testl %eax, %eax
  je cl_decline
  movl $0, (%rsp)
  movl $0, 4(%rsp)
  movl %eax, 8(%rsp)
  movl $6, 12(%rsp)
  leaq 20480(%r14), %rax
  movq %rax, 16(%rsp)
  movl $128, %eax
  shlq $3, %rax
  addq $128, %rax
  movq %rax, 24(%rsp)
  movq %rsp, %rdi
  callq sg_loop
  addq $104, %rsp
  retq⸩

/-- `str_cert_pin`. -/
def code : Program := b0

end StrPin

namespace OfList

def b0 : Program := ⸨prog|
of_list_gate:
  pushq %rbx
  subq $96, %rsp
  movl %edi, %ebx
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  movl 8276(%r14), %edi
  xorl %esi, %esi
  movl 8484(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je cl_decline
  movl 8276(%r14), %edi
  xorl %esi, %esi
  movl 21396(%r14), %edx
  xorl %ecx, %ecx
  callq field0_ok
  testl %eax, %eax
  je cl_decline
  movl 21392(%r14), %edi
  xorl %esi, %esi
  movl 14996(%r14), %edx
  movl $1, %ecx
  callq field0_ok
  testl %eax, %eax
  je cl_decline
  movl 14996(%r14), %edi
  movl $1, %esi
  movl 15000(%r14), %edx
  movl $1, %ecx
  callq field0_ok
  testl %eax, %eax
  je cl_decline
  movl 15000(%r14), %edi
  movl $1, %esi
  movl 8468(%r14), %edx
  xorl %ecx, %ecx
  callq field0_ok
  testl %eax, %eax
  je cl_decline
  movl 12(%rbx), %eax
  movq 1112(%r14), %rcx
  cmpl $0, (%rcx,%rax,8)
  jne cl_decline
  movl 8(%rbx), %eax
  movl %eax, (%rsp)
  movl 20(%rbx), %ecx
  movl %ecx, 4(%rsp)
  cmpl 8260(%r14), %eax
  jne of_list_gate__char
  movl 16(%rbx), %eax
  cmpl 8496(%r14), %eax
  jne cl_decline
  callq str_table_ok
  testl %eax, %eax
  je cl_decline
  callq sg_str_env
  testl %eax, %eax
  je cl_decline
  movl %eax, 8(%rsp)
  movl (%rsp), %edi
  movl 4(%rsp), %esi
  movl 21376(%r14), %edx
  callq subst_const0
  movl %eax, %edi
  movl 21380(%r14), %esi
  movl $1, %edx
  callq defeq
  testl %eax, %eax
  je cl_decline
  movl $6, 12(%rsp)
  leaq 20864(%r14), %rax
  movq %rax, 16(%rsp)
  movl $9, %eax
  jmp of_list_gate__run⸩

def b1 : Program := ⸨prog|
of_list_gate__char:
  movl 16(%rbx), %eax
  cmpl 8492(%r14), %eax
  jne cl_decline
  callq nat_lit_ok
  testl %eax, %eax
  je cl_decline
  movl 8324(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  movl 8192(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  movl 8360(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  movl 8364(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  movl $0, 8(%rsp)
  movl $2, 12(%rsp)
  leaq 21248(%r14), %rax
  movq %rax, 16(%rsp)
  movl $10, %eax⸩

def b2 : Program := ⸨prog|
of_list_gate__run:
  movl $128, %ecx
  imulq %rcx, %rax
  addq $128, %rax
  movq %rax, 24(%rsp)
  movq %rsp, %rdi
  callq sg_loop
  addq $96, %rsp
  popq %rbx
  retq⸩

/-- `of_list_gate`. -/
def code : Program := b0 ++ b1 ++ b2

end OfList

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-! ## The frame -/

/-- The words of a task record at `r - 104`, `r` the entry's `rsp`, the last of them left out. -/
def TaskW (r : BitVec 64) (c v u n : BitVec 32) (q : BitVec 64) : SepProp :=
  ((r - 104#64) ↦₃₂ c) ∗ ((r - 100#64) ↦₃₂ v) ∗ ((r - 96#64) ↦₃₂ u) ∗ ((r - 92#64) ↦₃₂ n) ∗ ((r - 88#64) ↦₆₄ q)

theorem frame_split (lo r : BitVec 64) (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 104#64).toNat - lo.toNat) ∗ memRegion (r - 104#64) 4 ∗ memRegion (r - 100#64) 4 ∗
        memRegion (r - 96#64) 4 ∗ memRegion (r - 92#64) 4 ∗ memRegion (r - 88#64) 8 ∗ memRegion (r - 80#64) 8 ∗
        memRegion (r - 72#64) 64 ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  rw [ConLecheX86.F2.Prove.F9.Arms.stack_split lo r 104 h]
  congr 1
  rw [memRegion_split _ 4 100 (by lia), memRegion_split _ 4 96 (by lia), memRegion_split _ 4 92 (by lia),
    memRegion_split _ 4 88 (by lia), memRegion_split _ 8 80 (by lia), memRegion_split _ 8 72 (by lia),
    memRegion_split _ 64 8 (by lia)]
  have e1 : r - BitVec.ofNat 64 104 + BitVec.ofNat 64 4 = r - 100#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 100#64 + BitVec.ofNat 64 4 = r - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 96#64 + BitVec.ofNat 64 4 = r - 92#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 92#64 + BitVec.ofNat 64 4 = r - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 88#64 + BitVec.ofNat 64 8 = r - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 80#64 + BitVec.ofNat 64 8 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 72#64 + BitVec.ofNat 64 64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- What `sg_loop` holds of the frame. -/
theorem loopX_eq (r S : BitVec 64) (k : Task) (fld : GateFld) (fl : LitFl) :
    LoopX S ⟨r - 104#64, k, fld, fl⟩ =
      TaskW r (BitVec.ofNat 32 (sbC k.s)) (BitVec.ofNat 32 (sbV k.s)) (BitVec.ofNat 32 (k.u.getD 0))
        (BitVec.ofNat 32 k.Q.length) (slotAddr S k.i0) ∗ ((r - 80#64) ↦₆₄ BitVec.ofNat 64 (128 + 128 * k.f)) ∗
        memRegion (r - 72#64) 64 := by
  unfold LoopX TaskCells TaskW
  have e1 : r - 104#64 + 4#64 = r - 100#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 104#64 + 8#64 = r - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 104#64 + 12#64 = r - 92#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 104#64 + 16#64 = r - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 104#64 + 24#64 = r - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 104#64 + 32#64 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  dsimp only
  rw [e1, e2, e3, e4, e5, e6]
  ac_rfl

/-- The first slots of the three statement areas, and the op blocks' offsets of the three fields, as the text has
them. -/
theorem slot_str (S : BitVec 64) : slotAddr S 3072 = S + 20480#64 := congrArg (S + ·) (by decide)
theorem slot_ofList (S : BitVec 64) : slotAddr S 3168 = S + 20864#64 := congrArg (S + ·) (by decide)
theorem slot_char (S : BitVec 64) : slotAddr S 3264 = S + 21248#64 := congrArg (S + ·) (by decide)
theorem off_8 : BitVec.ofNat 64 (128 + 128 * 8) = 1152#64 := by decide

/-- A handle in the low half of a register. -/
theorem ofNat_low {r : BitVec 64} {u : Handle} (h : r.toNat = u) : BitVec.ofNat 32 u = BitVec.setWidth 32 r := by
  rw [← h]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

variable [XHost] {A : ArmsIR}

/-- **The call of `sg_loop`** with a task record in the frame, the `amXCR` form of `g_call`. -/
theorem g_loop {α' β' : Type} {ι : Type} {C : Cuts ι} {n0 : Nat} {sig0 : ASigR A α' β'}
    {m0 : AArgsR A α' → Except Exit (β' × DS A.C)} {x : AArgsR A α'} {R : SepProp} {ra0 : Int64} {t : MachineData}
    {e : Int64} (hc : (loopA A x.S).Meets 0 e) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {s : MachineData} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (a : LoopA) {σ : DS A.C} {g : A.G} {sp : BitVec 64} (F : SepProp)
    (hmem : P ⊢ ACellsR A x.S x.B x.d σ g ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗ LoopX x.S a ∗ (F ∗ R))
    {n : Nat} (hst : GStk x.lo t n sp) (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (h14t : t.regs.r14.toBitVec = x.S) (h15t : t.regs.r15.toBitVec = x.B)
    (hdi : s.regs.rdi.toBitVec = a.T) (hT : TaskOK A σ a.k) (hF : FldOK a.k a.fld)
    (hfl : FlOK (stOR A σ) (A.fv σ g) a.fl) (hlo : A.LoOK g x.lo) (hw : WrOK a.T 96)
    (hneed : x.lo.toNat + (n + 1544) ≤ t.regs.rsp.toBitVec.toNat) (hacc : A.Acc x.S x.B ∧ DeclRd x.S x.d)
    (hret : ∀ (s' : MachineData) (σ' : DS A.C) (g' : A.G),
      pinC A.C (gateLoopHF2 A.C (A.fv σ g) a.fl a.k.s a.k.Q a.k.u a.fld σ.inl 0 σ.pst σ.pins) σ = .ok ((), σ') →
      A.Grows σ g σ' g' →
      wpS rest Q (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) (afterCall s s')
        (Satisfies (ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (sp.toNat - x.lo.toNat) ∗ LoopX x.S a ∗
          (F ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a' s'' => X86WP.Runs a' s'' (C.Tgt ((amCR A sig0 m0).Outcome 0 x R ra0 t) n0)) s (Satisfies P) := by
  subst hsp
  refine wpS_callX A hc htgt ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ (F ∗ R) hmem hst.al hdf (by rw [h14]; exact h14t)
    (by rw [h15]; exact h15t) ⟨rfl, hdi, hT, hF, hfl⟩ hlo ?_ hacc hw hst.area ?_ ?_
  · have key : ∀ m : Nat, m = 1536 → x.lo.toNat + (m + 8) ≤ s.regs.rsp.toBitVec.toNat := by
      intro m hm
      have := hst.nat
      lia
    exact key _ rfl
  · intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm'⟩))
  · intro s' v σ' g' h1 _ h3 _
    exact hret s' σ' g' h1 h3

/-! ## The declaration record of a definition -/

def DRd (S : BitVec 64) (d : DeclImg) (k : Nat) (cv : CValH) (v : Handle) : Prop :=
  ∃ (nm lp ty vl cnt : BitVec 32), nm.toNat = cv.name ∧ ty.toNat = cv.type ∧ vl.toNat = v ∧
    cnt.toNat = cv.lps.length ∧
    RdOK (d.db + BitVec.ofNat 64 (32 * k)) 32 ∧ RdOK (d.bb + BitVec.setWidth 64 lp * 8#64) 4 ∧
    ∀ P R : SepProp, (P ⊢ DeclCells S d ∗ R) →
      MemRd (Satisfies P) (S + 1080#64) .W64 d.db ∧ MemRd (Satisfies P) (S + 1112#64) .W64 d.bb ∧
      MemRd (Satisfies P) (d.db + BitVec.ofNat 64 (32 * k) + 8#64) .W32 nm ∧
      MemRd (Satisfies P) (d.db + BitVec.ofNat 64 (32 * k) + 12#64) .W32 lp ∧
      MemRd (Satisfies P) (d.db + BitVec.ofNat 64 (32 * k) + 16#64) .W32 ty ∧
      MemRd (Satisfies P) (d.db + BitVec.ofNat 64 (32 * k) + 20#64) .W32 vl ∧
      MemRd (Satisfies P) (d.bb + BitVec.setWidth 64 lp * 8#64) .W32 cnt

omit [XHost] in
theorem word_hi (w : BitVec 64) : ((w >>> (8 * 4)).setWidth 32).toNat = w.toNat / 2 ^ 32 := by
  have := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
theorem word_lo (w : BitVec 64) : ((w >>> (8 * 0)).setWidth 32).toNat = w.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

/-- The declaration cells inside the arms' cells. -/
theorem acells_d (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) (K : SepProp) :
    ACellsR A S B d σ g ∗ K ⊢ DeclCells S d ∗ (A.V S B σ g ∗ K) := by
  unfold ACellsR
  exact Entails.of_eq (sepConj_assoc _ _ _)

/-- The declaration record of a definition, read. -/
theorem drd_of {S : BitVec 64} {d : DeclImg} {k : Nat} {cv : CValH} {v : Handle} {h : ReducibilityHint}
    (hk : k < d.n) (hsh : ConLecheX86.Prove.F9.Decl.DeclShape d)
    (hr : ConLecheX86.Prove.F1.Decl.RecAt d.dw d.bw d.top k (.defnDecl cv v h)) (ha : DeclRd S d) :
    DRd S d k cv v := by
  obtain ⟨-, hda, hba⟩ := ha
  obtain ⟨hn, hdl, -, -, ht, -, -⟩ := hsh
  obtain ⟨-, ⟨h1, ⟨hl1, hl2, -⟩, h2⟩, h3, -⟩ := hr
  have hlw : 1 ≤ ConLecheX86.Prove.F1.Decl.lpsWords cv.lps.length := by
    unfold ConLecheX86.Prove.F1.Decl.lpsWords; lia
  obtain ⟨p, hp⟩ : ∃ p, (d.dw.getD (4 * k + 1) 0#64).toNat / 2 ^ 32 = p := ⟨_, rfl⟩
  rw [hp] at hl1 hl2
  have hw := (d.dw.getD (4 * k + 1) 0#64).isLt
  have hp32 : p < 2 ^ 32 := by rw [← hp]; lia
  have hlp : BitVec.setWidth 64 ((d.dw.getD (4 * k + 1) 0#64 >>> (8 * 4)).setWidth 32) = BitVec.ofNat 64 p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, word_hi, hp, BitVec.toNat_ofNat]
  have ab : d.bb + BitVec.setWidth 64 ((d.dw.getD (4 * k + 1) 0#64 >>> (8 * 4)).setWidth 32) * 8#64 =
      d.bb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 0 := by
    rw [hlp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.mod_mul_mod]
    lia
  have a8 : d.db + BitVec.ofNat 64 (8 * (4 * k + 1)) + BitVec.ofNat 64 0 = d.db + BitVec.ofNat 64 (32 * k) + 8#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a12 : d.db + BitVec.ofNat 64 (8 * (4 * k + 1)) + BitVec.ofNat 64 4 = d.db + BitVec.ofNat 64 (32 * k) + 12#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : d.db + BitVec.ofNat 64 (8 * (4 * k + 2)) + BitVec.ofNat 64 0 = d.db + BitVec.ofNat 64 (32 * k) + 16#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a20 : d.db + BitVec.ofNat 64 (8 * (4 * k + 2)) + BitVec.ofNat 64 4 = d.db + BitVec.ofNat 64 (32 * k) + 20#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨(d.dw.getD (4 * k + 1) 0#64 >>> (8 * 0)).setWidth 32, (d.dw.getD (4 * k + 1) 0#64 >>> (8 * 4)).setWidth 32,
    (d.dw.getD (4 * k + 2) 0#64 >>> (8 * 0)).setWidth 32, (d.dw.getD (4 * k + 2) 0#64 >>> (8 * 4)).setWidth 32,
    (d.bw.getD p 0#64 >>> (8 * 0)).setWidth 32, ?_, ?_, ?_, ?_, ?_, ?_, fun P R hP => ?_⟩
  · rw [word_lo]; exact h1
  · rw [word_lo]; exact h2
  · rw [word_hi]; exact h3
  · rw [word_lo]
    have e : ConLecheX86.Prove.F1.Decl.u32At d.bw p 0 = (d.bw.getD p 0#64).toNat % 2 ^ 32 := by
      simp [ConLecheX86.Prove.F1.Decl.u32At]
    rw [← e]; exact hl2
  · exact hda.sub (32 * k) 32 (by lia)
  · rw [ab, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hba.sub (8 * p) 4 (by lia)
  · unfold DeclCells at hP
    obtain ⟨X, hX⟩ : ∃ X, X = ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗ ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗
      ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) := ⟨_, rfl⟩
    have hP' : P ⊢ ((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗ (d.db ↦₆₄* d.dw) ∗ (d.bb ↦₆₄* d.bw) ∗
        (X ∗ R) := by
      rw [hX]; exact entails_trans hP (Entails.of_eq (by ac_rfl))
    have hdw : P ⊢ (d.db ↦₆₄* d.dw) ∗ (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗ (d.bb ↦₆₄* d.bw) ∗
        (X ∗ R)) := entails_trans hP' (Entails.of_eq (by ac_rfl))
    have hbw : P ⊢ (d.bb ↦₆₄* d.bw) ∗ (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗ (d.db ↦₆₄* d.dw) ∗
        (X ∗ R)) := entails_trans hP' (Entails.of_eq (by ac_rfl))
    refine ⟨MemRd.of_pts64 hP', MemRd.of_pts64 (entails_trans hP' (Entails.of_eq (sepConj_left_comm _ _ _))), ?_, ?_,
      ?_, ?_, ?_⟩
    · have h := MemRd.of_words64_word (j := 4 * k + 1) (o := 0) (w := .W32) hdw (by decide) (by lia)
      rwa [a8] at h
    · have h := MemRd.of_words64_word (j := 4 * k + 1) (o := 4) (w := .W32) hdw (by decide) (by lia)
      rwa [a12] at h
    · have h := MemRd.of_words64_word (j := 4 * k + 2) (o := 0) (w := .W32) hdw (by decide) (by lia)
      rwa [a16] at h
    · have h := MemRd.of_words64_word (j := 4 * k + 2) (o := 4) (w := .W32) hdw (by decide) (by lia)
      rwa [a20] at h
    · rw [ab]
      exact MemRd.of_words64_word (j := p) (o := 0) (w := .W32) hbw (by decide) (by lia)

end

end ConLecheX86.F2.Prove.F9.Sg
