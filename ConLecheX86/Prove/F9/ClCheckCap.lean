import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.Prove.F9.DeclTbl30C16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.ClCheckCap

open ConLecheX86.Prove.F9.ClCheck (zbytes padOf zb_region pre_frame pre_frame2 keep_tail ret_tail drop_two wr_at
  addr_boot addr_zero ArgCells Gaps saved0 exitCells_def exit_cells_open block0 carve boot_of_ult wr_from callPre_def
  BootOK Wof Lof ArgCellsOf RO3 GrantAcc cuts Cut ExitsAt exit_cont wbase_aligned)

/-- The text of the capped set, its main block. -/
def b0 : Program := ⸨prog|
cl_check:
  movq %r8, %rax
  negq %rax
  andl $2097151, %eax
  leaq 2097152(%rax), %r11
  cmpq %r11, %r9
  jb cl_check__small
  leaq (%r8,%rax), %r10
  leaq 0(%r10), %r11
  movq %rsp, 0(%r11)
  movq %rbx, 8(%r11)
  movq %rbp, 16(%r11)
  movq %r12, 24(%r11)
  movq %r13, 32(%r11)
  movq %r14, 40(%r11)
  movq %r15, 48(%r11)
  movq %r11, %r14
  movq %r10, 512(%r14)
  movq %rdi, 1408(%r14)
  movq %rsi, 520(%r14)
  movq %rdx, 1416(%r14)
  movq %rcx, 1424(%r14)
  subq %rax, %r9
  movq %r9, 1208(%r14)
  movabsq $4611686018427387904, %rax
  movq %rax, 64(%r14)
  leaq 2097152(%r10), %rsp
  callq entry_layout
  movq 2144(%r14), %r15
  movq 1216(%r14), %rsp
  callq fr_main
  callq cap_tiers
  callq drv_fold
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

/-- The whole text: the main block and the NO_CLAIM block (unchanged). -/
def code : Program := b0 ++ ConLecheX86.Prove.F9.ClCheck.b1

open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top

variable [XHost]

open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.Decl (room StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI)

/-- `FrontOut` with its entry state read only through `rsp` (it is read only there, by `StackCells`). -/
def FrontOutR (I : ConLecheX86.Prove.F9.Decl.Iface) (b pb : ByteArray) (S B lo r : BitVec 64) : SepProp :=
  ∃∗ q : FrontGhost I,
    ⌜I.P.front b pb = .ok (q.σ0, q.rs) ∧ ConLecheX86.Prove.F9.Decl.DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧
      ConLecheX86.Prove.F9.Decl.RecsV I q.d q.os q.rs ∧ (∀ r ∈ q.rs, I.Live q.σ0 r) ∧ I.LoOK q.g0 lo ∧
      ConLecheX86.Prove.F9.Decl.AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)⌝ ∗
    ((ConLecheX86.Prove.F9.Decl.Cells I S B q.d q.σ0 q.g0 ∗ ConLecheX86.Prove.F9.Decl.OrderCells S q.ob q.os) ∗
      memRegion lo (r.toNat - lo.toNat))

theorem frontOut_eq {I : ConLecheX86.Prove.F9.Decl.Iface} {b pb : ByteArray} {S B lo : BitVec 64} {t : MachineData} :
    FrontOut I b pb S B lo t = FrontOutR I b pb S B lo t.regs.rsp.toBitVec := rfl

def FrontOutT (I : ConLecheX86.Prove.F9.Decl.Iface) (tier : I.P.St → I.P.St) (Ok : I.P.St → Prop)
    (Lv : I.P.St → I.G → I.P.Rec → Prop) (Tl : I.P.St → I.G → Prop)
    (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData) : SepProp :=
  ∃∗ q : FrontGhost I,
    ⌜(∃ σ, I.P.front b pb = .ok (σ, q.rs) ∧ Ok σ ∧ q.σ0 = tier σ) ∧ ConLecheX86.Prove.F9.Decl.DeclShape q.d ∧
      q.os.length < 2 ^ 32 ∧ ConLecheX86.Prove.F9.Decl.RecsV I q.d q.os q.rs ∧ (∀ r ∈ q.rs, Lv q.σ0 q.g0 r) ∧
      I.LoOK q.g0 lo ∧ ConLecheX86.Prove.F9.Decl.AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length) ∧ Tl q.σ0 q.g0⌝ ∗
    ((ConLecheX86.Prove.F9.Decl.Cells I S B q.d q.σ0 q.g0 ∗ ConLecheX86.Prove.F9.Decl.OrderCells S q.ob q.os) ∗
      StackCells lo t)

structure PartsC (code ro : Program) (k0 k1 : Nat) where
  /-- The model at the call: one interface per map, the instance takes
  `M a := M' (Lof a)`; the map is fixed for a whole run. -/
  M : CallArgs → TopModel
  /-- The flush's interface at the call's model. -/
  L : ∀ a, FlushI (M a).I
  fold : ∀ a, (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (M a).I (L a)).Meets 0
    (Kraken.Labels.label! "drv_fold")
  EA : Type
  elC : Contract EA
  el : elC.Meets 0 (Kraken.Labels.label! "entry_layout")
  elx : CallArgs → EA
  ElF : CallArgs → SepProp
  el_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a →
    ArgCellsOf a ∗ Gaps (Wof a) ⊢ elC.pre (elx a) e ∗ ElF a
  el_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a → SliceOk a.work a.wlen →
    a.b.size < 2 ^ 64 → a.wlen < 2 ^ 64 → elC.args (elx a) e
  el_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → WrOK (Wof a) 4096 → elC.acc (elx a) e
  el_ends : ∀ a (e : MachineData) a' s, elC.ends (elx a) e a' s → GiveUpAt e a' s
  ElOK : CallArgs → Prop
  top : CallArgs → BitVec 64
  /-- The arena's base, as the layout chose it (S_ARENA_B): `W' + W_ARENA` in the full map,
  `W' + W_ARENA_SM` in the small map. -/
  B : CallArgs → BitVec 64
  ElOut : CallArgs → SepProp
  Hole : CallArgs → SepProp
  hole : ∀ a, BootOK a → ElOK a →
    zbytes (Wof a + 2097152#64) (Lof a - 2097152) ⊢ memRegion (top a - 8#64) 8 ∗ Hole a
  el_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → elC.res (elx a) e e' → ElOK a ∧
    (elC.post (elx a) e e' ∗ ElF a ⊢ ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ElOut a)
  FA : Type
  frC : Contract FA
  fr : frC.Meets 0 (Kraken.Labels.label! "fr_main")
  frx : CallArgs → FA
  FrF : CallArgs → SepProp
  lo : CallArgs → BitVec 64
  fr_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ElOut a ∗ zbytes (Wof a + 4096#64) 2093048 ∗
      Hole a ∗ RO3 code ro k0 k1 a ⊢ frC.pre (frx a) e ∗ FrF a
  fr_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.inp a.b.size →
    SliceOk a.pins a.pb.size → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → frC.args (frx a) e
  fr_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    GrantAcc code ro k0 k1 a → frC.acc (frx a) e
  fr_ends : ∀ a (e : MachineData) a' s, frC.ends (frx a) e a' s → GiveUpAt e a' s
  /-- The words `cap_tiers` takes beyond the front's view (`emp` allowed). -/
  TierIn : CallArgs → SepProp
  fr_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.inp a.b.size →
    SliceOk a.pins a.pb.size → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc code ro k0 k1 a → frC.res (frx a) e e' →
    frC.post (frx a) e e' ∗ FrF a ⊢ (FrontOut (M a).I a.b a.pb (Wof a) (B a) (lo a) e ∗ TierIn a) ∗ anyHeap
  tier : ∀ a, (M a).I.P.St → (M a).I.P.St
  TierOk : ∀ a, (M a).I.P.St → Prop
  acceptT : ∀ a σ rs g0 σn gn, (M a).I.P.front a.b a.pb = .ok (σ, rs) → TierOk a σ →
    (∀ r ∈ rs, (L a).LiveF (tier a σ) g0 r) →
    ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (M a).I (L a).Fl (tier a σ) g0 rs σn gn → PureAccepts a.b
  CA : Type
  ctC : Contract CA
  ct : ctC.Meets 0 (Kraken.Labels.label! "cap_tiers")
  ctx : CallArgs → CA
  CtF : CallArgs → SepProp
  ct_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    FrontOut (M a).I a.b a.pb (Wof a) (B a) (lo a) e ∗ TierIn a ⊢ ctC.pre (ctx a) e ∗ CtF a
  ct_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen → ctC.args (ctx a) e
  ct_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    WrOK (Wof a) 4096 → GrantAcc code ro k0 k1 a → ctC.acc (ctx a) e
  ct_ends : ∀ a (e : MachineData) a' s, ctC.ends (ctx a) e a' s → GiveUpAt e a' s
  ct_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    GrantAcc code ro k0 k1 a → ctC.res (ctx a) e e' →
    ctC.post (ctx a) e e' ∗ CtF a ⊢ FrontOutT (M a).I (tier a) (TierOk a) (L a).LiveF
      (fun σ g => ((L a).bnd (Wof a) (B a) σ g).small = 0 ∨ (L a).Tiled σ g)
      a.b a.pb (Wof a) (B a) (lo a) e ∗ anyHeap
  stk : ∀ a, BootOK a → ElOK a → SliceOk a.work a.wlen → WrOK a.work a.wlen →
    StackArea (lo a) (top a - 8#64) ∧ (lo a).toNat + (room + 80) ≤ (top a - 8#64).toNat ∧
      (top a).toNat % 16 = 0 ∧ WrOK (top a - 8#64) 8

omit [XHost] in
/-- Two `anyHeap` parts are one. -/
theorem any2 {F : SepProp} : anyHeap ∗ (anyHeap ∗ F) ⊢ anyHeap ∗ F := by
  rw [← sepConj_assoc]
  exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.Prove.F9.ClCheckCap
