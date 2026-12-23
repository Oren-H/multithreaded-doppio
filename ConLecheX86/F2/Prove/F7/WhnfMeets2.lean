import ConLecheX86Text.Version14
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
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.WhnfUaCall
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.ReduceNatBinEntry
import ConLecheX86.F2.Prove.F7.NatTest
import ConLecheX86.Hand.Prove.F7.ProjLazyAppBase
import ConLecheX86.F2.Models.Head.Machine
import ConLecheX86.F2.Prove.F7.Infer.AppMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The code -/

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
  subq $1, 64(%r14)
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

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-! ## The cut table -/

/-- **`whnf`'s body**: a closed term is run by `run`; an open one, or one for which `run` has no room, goes through the loop. -/
noncomputable def bodyR (run : Handle → RM (Option (Handle × Bool))) (k : KnotH) (fe : EnvV) (d : Nat) (i : Handle) : RM Handle := do
  let loop : RM Handle := M3c.whnfLoopFHF2 k fe d whnfLoopFuel i
  if (← ConLecheX86.Link.Head.lbrM i) = 0 then
    match ← run i with
    | some (v, _) => pure v
    | none => loop
  else loop

section BodyR

variable {run : Handle → RM (Option (Handle × Bool))} {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit} {k : KnotH} {fe : EnvV}
  {d : Nat} {i : Handle} {σ σ₁ σ₂ : RState}

omit [XHost] in
theorem slot_miss (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) :
    slotH probe put (bodyR run k fe d) i σ = (do let r ← bodyR run k fe d i; put i r; pure r : RM Handle) σ₁ := by
  simp [slotH, h, hp, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

omit [XHost] in
/-- An open term: the loop. -/
theorem slot_open (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) (hl : σ₁.store.lbr i ≠ 0) :
    slotH probe put (bodyR run k fe d) i σ = tailH k fe d put i whnfLoopFuel i σ₁ := by
  rw [slot_miss h hp]
  simp [bodyR, ConLecheX86.Link.Head.lbrM, hl, tailH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

omit [XHost] in
theorem slot_noroom (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) (hl : σ₁.store.lbr i = 0) (hr : run i σ₁ = .ok (none, σ₂)) :
    slotH probe put (bodyR run k fe d) i σ = tailH k fe d put i whnfLoopFuel i σ₂ := by
  rw [slot_miss h hp]
  simp [bodyR, ConLecheX86.Link.Head.lbrM, hl, hr, tailH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure,
    Except.bind]

omit [XHost] in
theorem slot_run {v : Handle} {b : Bool} (h : σ.store.isWhnfEasy i = false) (hp : probe i σ = .ok (none, σ₁)) (hl : σ₁.store.lbr i = 0)
    (hr : run i σ₁ = .ok (some (v, b), σ₂)) : slotH probe put (bodyR run k fe d) i σ = putRet put i v σ₂ := by
  rw [slot_miss h hp]
  simp [bodyR, ConLecheX86.Link.Head.lbrM, hl, hr, putRet, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure,
    Except.bind]

end BodyR

structure WR where
  t : Handle
  d : Nat

def resWR (v : Option (Handle × Bool)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (h, _) => s.regs.rax.toBitVec.toNat = h ∧ LiveE σ'.store h

/-- **The run of a closed term**, as `whnf` calls it: `rdx` = 0, no field is wanted. -/
def runC (m : EnvV → Bool → Nat → Handle → RM (Option (Handle × Bool))) (nw f : Nat) : Contract (KArgs V WR) :=
  rmC V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.t ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = 0 ∧ LiveE σ.store x.t ∧
            σ.store.lbr x.t = 0,
          res := resWR, need := nw } (fun x fe e => m fe e x.d x.t) f

omit [XHost] in
/-- A node's stored range, as the 16-bit test reads it. -/
theorem lbr_test {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16 ↔ st.lbr h = 0) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have h1 := ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hok hv
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h1
  have h2 := (img.us.getD h 0#32 >>> 16).isLt
  constructor
  · intro hz
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  · intro h0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

inductive Cut (V : KView) where
  | entry
  /-- `whnf__full`: the term is not easy, `S_FUEL` is one below the entry's value -/
  | full
  /-- the loop head: rank `f + 1`, the model state, the image, `S_FUEL`, the model loop's fuel, the current
  handle -/
  | loop (f : Nat) (σc : RState) (xc : KImg V) (φc mf cur : Nat)
  /-- `whnf__wc`, after a `whnf_core` answer `v1` on `cur` at the model state `σc` (from the loop head or from
  `whnf_core_ua`): rank `f + 1`, the model loop's fuel `mf + 1` at `cur`, the state, image and `S_FUEL` after the
  answer -/
  | wc (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat)
  /-- `whnf__rn`: the same ghost as at `whnf__wc`, the answer `v1` in `r13` -/
  | rn (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat)
  /-- `whnf__unfold`: after `reduceNatHMkF2`'s `none` on `v1` at `σ1`, the state, image and `S_FUEL` after it -/
  | unf (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (v1 : Nat) (σ2 : RState) (x2 : KImg V) (φ2 : Nat)
  /-- `whnf__put`: the model state, the image, `S_FUEL`, the answer (in `eax`) -/
  | put (σp : RState) (xp : KImg V) (φp v : Nat)

/-- What holds at the loop head besides the memory. -/
def LoopPre (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (xc : KImg V) (φc mf cur : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.rbp.toBitVec.toNat = cur ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i mf cur σc ∧
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc + 1 ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧ φc ≤ mf ∧
  LiveE σc.store cur ∧ LiveE σc.store y.a.i ∧ KAcc V y.S y.B xc ∧ φc ≤ f

/-- What holds at `whnf__wc` besides the memory. -/
def WcPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.rax.toBitVec.toNat = v1 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i (mf + 1) cur σc ∧
  (K y.fe f y.e).whnfCore false y.a.d cur σc = .ok (v1, σ1) ∧
  KRep V y.fe x1 σ1 ∧ KGeom V y.x x1 ∧ y.σ.store.Ext σ1.store ∧ φ1 + 1 ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img ∧ φ1 ≤ mf ∧
  LiveE σ1.store v1 ∧ LiveE σ1.store y.a.i ∧ KAcc V y.S y.B x1 ∧ φ1 ≤ f

/-- What holds at `whnf__rn` besides the memory: `WcPre` with the answer in `r13`. -/
def RnPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.r13.toBitVec.toNat = v1 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i (mf + 1) cur σc ∧
  (K y.fe f y.e).whnfCore false y.a.d cur σc = .ok (v1, σ1) ∧
  KRep V y.fe x1 σ1 ∧ KGeom V y.x x1 ∧ y.σ.store.Ext σ1.store ∧ φ1 + 1 ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img ∧ φ1 ≤ mf ∧
  LiveE σ1.store v1 ∧ LiveE σ1.store y.a.i ∧ KAcc V y.S y.B x1 ∧ φ1 ≤ f

/-- What holds at `whnf__unfold` besides the memory: the answer `v1` in `r13`, and `reduceNatHMkF2`'s `none` on it. -/
def UnfPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (v1 : Nat) (σ2 : RState) (x2 : KImg V) (φ2 : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧ s.regs.r13.toBitVec.toNat = v1 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  n = f + 1 ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ =
    tailH (K y.fe f y.e) y.fe y.a.d (putW y.fe y.e) y.a.i (mf + 1) cur σc ∧
  (K y.fe f y.e).whnfCore false y.a.d cur σc = .ok (v1, σ1) ∧
  M3c.reduceNatHMkF2 (K y.fe f y.e) y.fe y.a.d v1 σ1 = .ok (none, σ2) ∧
  KRep V y.fe x2 σ2 ∧ KGeom V y.x x2 ∧ y.σ.store.Ext σ2.store ∧ φ2 + 1 ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ2.store y.x.img x2.img ∧ φ2 ≤ mf ∧
  LiveE σ2.store v1 ∧ LiveE σ2.store y.a.i ∧ KAcc V y.S y.B x2 ∧ φ2 ≤ f

/-- What holds at `whnf__put` besides the memory. -/
def PutPre (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (t : MachineData)
    (σp : RState) (xp : KImg V) (φp v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rax.toBitVec.toNat = v ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  (K y.fe n y.e).whnf y.a.d y.a.i y.σ = putRet (putW y.fe y.e) y.a.i v σp ∧
  KRep V y.fe xp σp ∧ KGeom V y.x xp ∧ y.σ.store.Ext σp.store ∧ φp ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σp.store y.x.img xp.img ∧
  LiveE σp.store v ∧ LiveE σp.store y.a.i ∧ KAcc V y.S y.B xp

def cuts (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "whnf" | .full => "whnf__full" | .loop .. => "whnf__loop" | .wc .. => "whnf__wc"
    | .rn .. => "whnf__rn" | .unf .. => "whnf__unfold" | .put .. => "whnf__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfC V K n).args y s ∧ (whnfC V K n).acc y s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfC V K n).args y s ∧ (whnfC V K n).acc y s ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ 1 ≤ y.φ ∧ y.σ.store.isWhnfEasy y.a.i = false
    | .loop f σc xc φc mf cur => LoopPre V K probeW putW n y t f σc xc φc mf cur
    | .wc f σc cur mf σ1 x1 φ1 v1 => WcPre V K putW n y t f σc cur mf σ1 x1 φ1 v1
    | .rn f σc cur mf σ1 x1 φ1 v1 => RnPre V K putW n y t f σc cur mf σ1 x1 φ1 v1
    | .unf f σc cur mf σ1 v1 σ2 x2 φ2 => UnfPre V K putW n y t f σc cur mf σ1 v1 σ2 x2 φ2
    | .put σp xp φp v => PutPre V K putW n y t σp xp φp v
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((whnfC V K n).pre y t.noMem ∗ R))
    | .full => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) y.e ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .loop _ _ xc φc _ _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .wc _ _ _ _ _ x1 φ1 _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .rn _ _ _ _ _ x1 φ1 _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .unf _ _ _ _ _ _ _ x2 φ2 => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells V y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
    | .put _ xp φp _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells V y.S y.B xp ∗ KnotWords y.S y.lim φp y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 65
    | .full => fun _ => 2 ^ 64
    | .loop _ _ _ φc _ _ => fun _ => 3 * φc + 1
    | .wc _ _ _ _ _ _ φ1 _ => fun _ => 3 * φ1 + 3
    | .rn _ _ _ _ _ _ φ1 _ => fun _ => 3 * φ1 + 2
    | .unf _ _ _ _ _ _ _ _ φ2 => fun _ => 3 * φ2 + 1
    | .put .. => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      slotH (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hn, htop, hlo, hneed⟩,
    ⟨hacc, hxacc, harea⟩, hrs⟩ := hpre
  have hok := hrep.1
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := live_facts hok hlive
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; omega
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗ (KCells V y.S y.B y.x ∗
      TowerCell y.S y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · simp only [whnfC, rmC, KnotWords, LimitCell, FuelCell, h14]
    xent
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  have hB : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < y.x.img.us.length := by omega
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [h14]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [h14]
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
    X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗
    KRest V y.S y.B y.x ∗ TowerCell y.S y.e ∗
    memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) ?_ ?_
  · rw [KCells_eq_at V _ h15, hrt]
    xent
  xrun hk
  all_goals first
    | (xend
       exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
         (end_any hm (by xent)))
    | skip
  all_goals first
    | (have hf : (BitVec.ofNat 64 y.φ).ult 1#64 = false := by assumption
       have hφ1 := fuel_pos hf htop'
       rename_i htg
       rw [hdi] at htg
       have he := easy_of_tag hok.arena hv htg (by simp)
       obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
       xend
       refine rmC.out_ret V y.a.i y.σ y.x (y.φ - 1) ?_ hdf hsaved hkept
         ⟨?_, ⟨zext32 hdi hi32, hlive⟩, hrep, KGeom.refl _, Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
       · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
         rw [hrt]
       · show (K y.fe (f + 1) y.e).whnf y.a.d y.a.i y.σ = _
         rw [hK]; exact slotH_easy he
       · refine SepProp.Satisfies.mono (ret_cell (v := ra.toBitVec) ?_) hm
         rw [hrt, KCells_eq_at V _ h15]
         simp only [KnotWords, LimitCell, FuelCell]
         rw [h56, h64, ← fuel_sub1 hφ1 htop']
         xent)
    | skip
  all_goals
    have hf : (BitVec.ofNat 64 y.φ).ult 1#64 = false := by assumption
    have hne : y.σ.store.isWhnfEasy y.a.i = false := by
      first
      | (rename_i h7 h3 h2 h9 h10
         rw [hdi] at h7 h3 h2 h9 h10
         exact noteasy_of_tag hok.arena hv h7 h3 h2 h9 h10)
      | (rename_i h3 h4 h6
         rw [hdi] at h4 h6
         exact noteasy_of_range hok.arena hv h4 h6)
    have hφ1 := fuel_pos hf htop'
    xcut .full
    · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hn, htop, hlo, hneed⟩,
        ⟨hacc, hxacc, harea⟩, hrs, hφ1, hne⟩
    · simp only [KnotWords, LimitCell, FuelCell]
      rw [hrt, KCells_eq_at V _ h15, h56, h64, ← fuel_sub1 hφ1 htop']
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      slotH (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    {ng nw : Nat} (hng : ng + 48 ≤ cStackSlack) (hnw : nw + 48 ≤ cStackSlack)
    (hget : (getC V probeW ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, KnotBelow V K (f + 1) → (runC V (fun fe e => run fe e (K fe f e)) nw f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hn, htop, hlo, -⟩,
    ⟨hacc, -, harea⟩, hrs, hφ1, hne⟩ := hpre
  have hok := hrep.1
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := live_facts hok hlive
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; omega
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 (y.φ - 1)) ∗ (KCells V y.S y.B y.x ∗
      TowerCell y.S y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · simp only [KnotWords, LimitCell, FuelCell, h14]
    xent
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  have hB : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hacc.1.2.1
  have hdil : s.regs.rdi.toBitVec.toNat < y.x.img.us.length := by omega
  xstep 3
  ·
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  rename_i hg
  have hg' : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; omega)
  have hlo' : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [h14]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [h14]
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 (y.φ - 1)) ∗
    X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗
    KRest V y.S y.B y.x ∗ TowerCell y.S y.e ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    memRegion y.lo ((s.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ R) ?_ ?_
  · rw [KCells_eq_at V _ h15, hrt, area_split40 (r := s.regs.rsp.toBitVec) hlo']
    xent
  xrun hk
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  have h40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := sub40_toNat (by omega)
  wcallK2 hget with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ - 1, y.e, y.lo, y.lim, y.a.i⟩ : KArgs V Handle)
    (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell]
    rw [KCells_eq_at V _ h15, h56, h64]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, rfl, hlive⟩
  case hrep => exact hrep
  case hn => show y.φ - 1 ≤ fuelTop; omega
  case htop => show y.φ - 1 ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed => show y.lo.toNat + ng + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; unfold cStackSlack at hlo hng; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 48) (by unfold cStackSlack at hlo; omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hφ1'' : φ1 ≤ y.φ - 1 := hφ1'
    have hsp40 : 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have hacc1 : KAcc V y.S y.B x1 := hacc.of_geom hgeo1
    have hB1 : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := h15 ▸ hacc1.1.2.1
    have hlive1 := hlive.ext hext1
    obtain ⟨-, -, -, hi1, -⟩ := live_facts hrep1.1 hlive1
    have hbxi := zext32 hdi hi32
    have hbx1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x1.img.us.length := by rw [hbxi]; omega
    have hmark := hbx1
    rw [KCells_eq_at V x1 h15]
    xrun hk
    ·
      have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
      have hc : BitVec.setWidth 16 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 >>> 16) = 0#16 := by assumption
      rw [hbxi] at hc
      have hcl : σ1.store.lbr y.a.i = 0 := (lbr_test hrep1.1 hlive1).mp hc
      have hmiss : v1 = none := by
        cases v1 with
        | none => rfl
        | some r =>
          obtain ⟨hr1, hr2⟩ := hres1
          obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep1.1 hr2
          exact absurd (low32_eq0 hr1 hr32 hz) hr0
      subst hmiss
      wcallK2 (hrun f hbelow) with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.i, y.a.d⟩⟩ : KArgs V WR) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [KCells_eq_at V x1 h15, h56, h64]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨(by first | exact zext32 hdi hi32 | exact zext32 hbxi hi32), hsi, (by first | rfl | decide), hlive1, hcl⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ f; omega
      case htop => show φ1 ≤ fuelTop; omega
      case hlo => exact hlo
      case hneed => show y.lo.toNat + nw + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; unfold cStackSlack at hlo hnw; omega
      case hacc => exact hacc1
      case hxacc => trivial
      case harea =>
        have := harea.below (n := 48) (by unfold cStackSlack at hlo; omega)
        rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; omega
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2' hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hφ2'' : φ2 ≤ φ1 := hφ2'
        xrun hk
        all_goals first
        |
          have hz2 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
          cases v2 with
          | some r =>
            obtain ⟨hr1, hr2⟩ := hres2
            obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep2.1 hr2
            exact absurd (low32_eq0 hr1 hr32 hz2) hr0
          | none =>
          xcut (.loop f σ2 x2 φ2 whnfLoopFuel y.a.i)
          · refine ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zext32 hdi hi32, hsi,
              (by first | exact zext32 hdi hi32 | exact zext32 hbxi hi32), ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; omega, by rw [hrt]; exact harea,
              hlo, htop, rfl, ?_, hrep2, hgeo1.trans hgeo2, hext1.trans hext2, by omega, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk,
              by rw [whnfLoopFuel_eq]; omega, hlive1.ext hext2, hlive1.ext hext2, hacc1.of_geom hgeo2, by omega⟩
            · rw [← hsaved.2.2.2.2.1]; exact h14
            · rw [← hsaved.2.2.2.2.2]; exact h15
            · rw [hK]; exact slot_noroom hne hm1 hcl hm2
          · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
            rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
            xsep hm
          · show 3 * φ2 + 1 < 2 ^ 64; unfold fuelTop at htop; omega
        |
          have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          rcases v2 with _ | ⟨r, b⟩
          · exact absurd (low32_ne0 hres2 hz2) id
          obtain ⟨hr1, hr2⟩ := hres2
          xcut (.put σ2 x2 φ2 r)
          · refine ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zext32 hdi hi32, hr1, ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; omega,
              by rw [hrt]; exact harea, hlo, htop, ?_, hrep2, hgeo1.trans hgeo2, hext1.trans hext2, by omega,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hr2, hlive1.ext hext2, hacc1.of_geom hgeo2⟩
            · rw [← hsaved.2.2.2.2.1]; exact h14
            · rw [← hsaved.2.2.2.2.2]; exact h15
            · rw [hK]; exact slot_run hne hm1 hcl hm2
          · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
            rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
            xsep hm
    ·
      have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      cases v1 with
      | none => exact absurd (low32_ne0 hres1 hz) id
      | some r =>
      obtain ⟨hr1, hr2⟩ := hres1
      xend
      refine rmC.out_ret V r σ1 x1 φ1 ?_ rfl hsaved hkept
        ⟨?_, ⟨hr1, hr2⟩, hrep1, hgeo1, hext1, by omega, hext1_pk⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hrt]
      · show (K y.fe (f + 1) y.e).whnf y.a.d y.a.i y.σ = _
        rw [hK]; exact slotH_hit hne hm1
      · rw [hrt]
        refine ret_mem (ra := ra.toBitVec) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec)
          (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
          (C := { regs := HD.regs, res := resH : KSig HD Handle }.xcells y.a) hlo' (SepProp.Satisfies.mono ?_ hm)
        simp only [KnotWords, LimitCell, FuelCell, TowerCell]
        rw [KCells_eq_at V x1 h15]
        xent
    ·
      have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
      have hc : (BitVec.setWidth 16 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 >>> 16) == 0#16) = false := by assumption
      rw [hbxi] at hc
      have hop : σ1.store.lbr y.a.i ≠ 0 := fun h0 => by
        rw [(lbr_test hrep1.1 hlive1).mpr h0] at hc; exact absurd hc (by decide)
      cases v1 with
      | some r =>
        obtain ⟨hr1, hr2⟩ := hres1
        obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep1.1 hr2
        exact absurd (low32_eq0 hr1 hr32 hz) hr0
      | none =>
      xcut (.loop f σ1 x1 φ1 whnfLoopFuel y.a.i)
      · refine ⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zext32 hdi hi32, hsi,
          zext32 hdi hi32, ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; omega, by rw [hrt]; exact harea,
          hlo, htop, rfl, ?_, hrep1, hgeo1, hext1, by omega, hext1_pk, by rw [whnfLoopFuel_eq]; omega,
          hlive.ext hext1, hlive.ext hext1, hacc.of_geom hgeo1, by omega⟩
        · rw [← hsaved.2.2.2.2.1]; exact h14
        · rw [← hsaved.2.2.2.2.2]; exact h15
        · rw [hK]; exact slot_open hne hm1 hop
      · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [KCells_eq_at V x1 h15, hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xsep hm
      · show 3 * φ1 + 1 < 2 ^ 64; unfold fuelTop at htop; omega

theorem r_put {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) {np : Nat} (hnp : np + 48 ≤ cStackSlack)
    (hput : (putC V putW np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σp : RState) (xp : KImg V)
    (φp v : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.put σp xp φp v) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hax, hS14, hB15, hal, hlo1, harea, hlo, htop, hmod, hrep, hgeo, hext,
    hφ, hext_pk, hv, hi, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨-, -, -, -, hv32⟩ := live_facts hrep.1 hv
  obtain ⟨-, -, -, -, hi32⟩ := live_facts hrep.1 hi
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells V y.S y.B xp ∗ KnotWords y.S y.lim φp y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; omega)
  rw [hb] at hsr hsw
  xrun hk
  wcallK2 hput with (⟨y.S, y.B, y.fe, xp, σp, φp, y.e, y.lo, y.lim, ⟨y.a.i, v⟩⟩ : KArgs V HV) (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => rw [h14]; exact hS14
  case h15 => rw [h15]; exact hB15
  case hregs => exact ⟨zext32 hbx hi32, rfl, zext32 hax hv32, hi, hv⟩
  case hrep => exact hrep
  case hn => show φp ≤ fuelTop; omega
  case htop => show φp ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed => show y.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnp; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 u σ1 x1 φ1 hm1 _ hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    xrun hk
    xend
    refine rmC.out_ret V v σ1 x1 φ1 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hmod.trans (putRet_run hm1), ⟨zext32 hax hv32, hv.ext hext1⟩, hrep1, hgeo.trans hgeo1,
        hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; bv_omega
    · rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
        (C := { regs := HD.regs, res := resH : KSig HD Handle }.xcells y.a) (by rw [← hb]; unfold cStackSlack at hlo1; omega)
        (by omega) (SepProp.Satisfies.mono ?_ hm)
      xent

theorem r_loop {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (xc : KImg V) (φc mf cur : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.loop f σc xc φc mf cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, hbp, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hrep,
    hgeo, hext, hφ, hext_pk, hφm, hcur, hi, hacc, hφf⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨hc0, -, -, -, hc32⟩ := live_facts hrep.1 hcur
  have htop' : φc < 2 ^ 64 := by unfold fuelTop at htop; omega
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [hS]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [hS]
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
      ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 φc) ∗ (KCells V y.S y.B xc ∗ TowerCell y.S y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    simp only [KnotWords, LimitCell, FuelCell]
    rw [h56, h64]
    xent
  simp only [FrameS]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this
  xrun hk
  ·
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  have hf : (BitVec.ofNat 64 φc).ult 1#64 = false := by assumption
  have hφ1 := fuel_pos hf htop'
  wcallK2 (hbelow f (by omega)).whnfCore with
    (⟨y.S, y.B, y.fe, xc, σc, φc - 1, y.e, y.lo, y.lim, ⟨cur, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell]
    rw [h56, h64, ← fuel_sub1 hφ1 htop']
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 hbp hc32, rfl, h12, hcur⟩
  case hrep => exact hrep
  case hn => show φc - 1 ≤ f; omega
  case htop => show φc - 1 ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt]
    have hφ1'' : φ1 ≤ φc - 1 := hφ1'
    obtain ⟨hr1, hl1⟩ := hres1
    obtain ⟨mf', rfl⟩ : ∃ mf', mf = mf' + 1 := ⟨mf - 1, by omega⟩
    xrun hk
    xcut (.wc f σc cur mf' σ1 x1 φ1 v1)
    · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, hr1, hS14, hB15, hal, hlo1, harea, hlo,
        htop, rfl, hmod, hm1, hrep1, hgeo.trans hgeo1, hext.trans hext1, by omega,
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), by omega, hl1, hi.ext hext1,
        hacc.of_geom hgeo1, by omega⟩
    · rw [frame_rel hb, ← hsp]
      simp only [FrameS]
      xsep hm
    · show 3 * φ1 + 3 < 3 * φc + 1; omega

set_option maxHeartbeats 4000000 in
theorem r_wc {k : Nat} (hk : XInfixAt code k) (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.wc f σc cur mf σ1 x1 φ1 v1) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, hax, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1,
    hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩ := hpre
  have hok := hrep1.1
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hl1
  obtain ⟨-, hfl, -, hv3, hv32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hSr : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hBw : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hacc1.1.2.1
  have h13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = v1 := zext32 hax hv32
  have h13l : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 3 ≤ x1.img.us.length := by
    omega
  rw [KCells_eq_at V _ hB.symm]
  simp only [KRest]
  rw [hSr]
  xrun hk
  ·
    have h5 : (BitVec.setWidth 8 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        0#32) == 5#8) = false := by assumption
    rw [h13] at h5
    have hne : ∀ g a, ev ≠ .app g a := by
      intro g a hga
      exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mpr ⟨g, a, hga⟩)
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv h5)
    xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
    · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo,
        htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_notapp hv hne, hrep1, hgeo1, hext1, hφ,
        hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
    · rw [KCells_eq_at V _ hB.symm]
      simp only [KRest]
      rw [hSr]
      xsep hm
    · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
  ·
    have h5 : BitVec.setWidth 8 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        0#32) = 5#8 := by assumption
    rw [h13] at h5
    obtain ⟨f1, bb, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mp
      (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv h5)
    have hkid : x1.img.us.getD (v1 + 1) 0 = BitVec.ofNat 32 f1 ∧ x1.img.us.getD (v1 + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨-, -, hf1l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
    obtain ⟨ev1, hv1⟩ := Option.isSome_iff_exists.mp hf1l
    obtain ⟨-, hfl1, -, hf13, hf132⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv1
    have hrcx : (BitVec.setWidth 64 (x1.img.us.getD
        ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 1) 0#32)).toNat = f1 := by
      rw [h13]; exact unit_val hkid.1 hf132
    generalize BitVec.setWidth 64 (x1.img.us.getD
      ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 1) 0#32) = r1 at hrcx ⊢
    have hr1 := hrcx
    have hr13 : r1.toNat + 3 ≤ x1.img.us.length := by omega
    have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by
      rw [← hSr]; exact hacc1.2.2.2.1
    xrun hk
    ·
      have h5e : BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) = 5#8 := by assumption
      rw [hr1] at h5e
      obtain ⟨f2, aa, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h5e)
      have hkid1 : x1.img.us.getD (f1 + 1) 0 = BitVec.ofNat 32 f2 ∧ x1.img.us.getD (f1 + 2) 0 = BitVec.ofNat 32 aa := hfl1
      obtain ⟨-, -, hf2l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv1
      obtain ⟨ev2, hv2⟩ := Option.isSome_iff_exists.mp hf2l
      obtain ⟨-, -, -, hf23, hf232⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv2
      have hr2 : (BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 1) 0#32)).toNat = f2 := by
        rw [hr1]; exact unit_val hkid1.1 hf232
      generalize BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 1) 0#32) = r2 at hr2 ⊢
      have hr23 : r2.toNat + 3 ≤ x1.img.us.length := by omega
      xrun hk
      ·
        have h4 : (BitVec.setWidth 8 (x1.img.us.getD r2.toNat 0#32) == 4#8) = false := by assumption
        rw [hr2] at h4
        have hnc : ∀ c us, ev2 ≠ .const c us := by
          intro c us he
          exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev2).mpr ⟨c, us, he⟩)
            (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv2 h4)
        xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_head hv hv1 hv2 hnc, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
        · rw [KCells_eq_at V _ hB.symm]
          simp only [KRest]
          rw [hSr]
          xsep hm
        · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
      ·
        have h4 : BitVec.setWidth 8 (x1.img.us.getD r2.toNat 0#32) = 4#8 := by assumption
        rw [hr2] at h4
        obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev2).mp
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv2 h4)
        obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv2
        obtain ⟨-, hcn6, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.name_facts hok hcn
        obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hus
        have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
        have hend := (ConLecheX86.Prove.Store.live_facts2 hok hv2).2.2.2.1
        have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
        rw [hu8] at hend
        have hr28 : r2.toNat + 8 ≤ x1.img.us.length := by omega
        xrun hk
        have hrU : (BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 3) 0#32)).toNat = us := by
          rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
        generalize BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 3) 0#32) = rU at hrU ⊢
        have hrU4 : rU.toNat + 4 ≤ x1.img.us.length := by omega
        xstep
        ·
          rename_i hz0
          have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
          clear hz0
          have hnn : σ1.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
          xrun hk
          xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
          · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_lv hv hv1 hv2 hnn, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
          · rw [KCells_eq_at V _ hB.symm]
            simp only [KRest]
            rw [hSr]
            xsep hm
          · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
        ·
          rename_i hz0
          have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
          clear hz0
          subst hnil
          have hF := hRn y.fe x1 σ1 hrep1
          have hrC : (BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 2) 0#32)).toNat = c := by
            rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
          generalize BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 2) 0#32) = rC at hrC ⊢
          have hrC6 : rC.toNat + 6 ≤ x1.img.us.length := by omega
          have hz64 := ConLecheX86.F2.Prove.F7.ReduceNat.be_flag_eq (us := x1.img.us) hrC
          have hF32 : (u64At x1.img.us (rC.toNat + 4) >>> 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
          xrun hk
          ·
            rename_i hjbe
            simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe
            have h8 := ConLecheX86.Prove.F7.ReduceNat.fl_le8 hF32 hjbe
            xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
            · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_flag hF hv hv1 hv2 hus hcn (by omega), hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
            · rw [KCells_eq_at V _ hB.symm]
              simp only [KRest]
              rw [hSr]
              xsep hm
            · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
          ·
            xcut (.rn f σc cur mf σ1 x1 φ1 v1)
            · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
            · rw [KCells_eq_at V _ hB.symm]
              simp only [KRest]
              rw [hSr]
              xsep hm
            · show 3 * φ1 + 2 < 3 * φ1 + 3; omega
    ·
      have h5e : (BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) == 5#8) = false := by assumption
      have h4 : (BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) == 4#8) = false := by assumption
      rw [hr1] at h5e h4
      have hna : ∀ f a, ev1 ≠ .app f a := by
        intro f a he
        exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mpr ⟨f, a, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h5e)
      have hnc : ∀ c us, ev1 ≠ .const c us := by
        intro c us he
        exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mpr ⟨c, us, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h4)
      xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_head_other hv hv1 hnc hna, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
      · rw [KCells_eq_at V _ hB.symm]
        simp only [KRest]
        rw [hSr]
        xsep hm
      · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
    ·
      have h4 : BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) = 4#8 := by assumption
      rw [hr1] at h4
      obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h4)
      obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv1
      obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hus
      have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
      have hend := (ConLecheX86.Prove.Store.live_facts2 hok hv1).2.2.2.1
      have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      rw [hu8] at hend
      have hr18 : r1.toNat + 8 ≤ x1.img.us.length := by omega
      xrun hk
      have hrU : (BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 3) 0#32)).toNat = us := by
        rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
      generalize BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 3) 0#32) = rU at hrU ⊢
      have hrU4 : rU.toNat + 4 ≤ x1.img.us.length := by omega
      xstep
      ·
        rename_i hz0
        have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
        clear hz0
        have hnn : σ1.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
        xrun hk
        xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_lv hv hv1 hnn, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
        · rw [KCells_eq_at V _ hB.symm]
          simp only [KRest]
          rw [hSr]
          xsep hm
        · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
      ·
        rename_i hz0
        have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
        clear hz0
        subst hnil
        have hF := hRn y.fe x1 σ1 hrep1
        have hrC : (BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 2) 0#32)).toNat = c := by
          rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
        generalize BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 2) 0#32) = rC at hrC ⊢
        have h5s := @id ((x1.hs.getD 5 0).toNat = y.fe.wk.get .natSuccName) hF.1
        obtain ⟨us0, hz70, -⟩ := hF.2.1
        have h70 := @id (70 < x1.hs.length) (ConLecheX86.Prove.F7.ReduceNat.slot70 hok.wf hz70)
        have hR5 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 :=
          RdOK.within hHr (by rw [ConLecheX86.Prove.F7.ReduceNat.hs_off5]; omega)
        xstep 1
        xstep
        ·
          xcut (.rn f σc cur mf σ1 x1 φ1 v1)
          · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
          · rw [KCells_eq_at V _ hB.symm]
            simp only [KRest]
            rw [hSr]
            xsep hm
          · show 3 * φ1 + 2 < 3 * φ1 + 3; omega
        ·
          rename_i hne5
          have hc5 := @id (c ≠ (x1.hs.getD 5 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hne5)
          have hs := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false h5s hc5
          have h101 := @id (101 < x1.hs.length) hF.2.2.2.2.2
          have hR101 : RdOK (s.regs.r14.toBitVec + 8596#64) 4 :=
            RdOK.within hHr (by rw [ConLecheX86.Hand.Prove.F7.ProjLazy.ap_hs_off101]; omega)
          have hsz := @id ((x1.hs.getD 101 0).toNat = y.fe.wk.get .byteArraySizeName) hF.2.2.2.2.1
          xrun hk
          all_goals first
            | (rename_i hneS
               have hcS := @id (c ≠ (x1.hs.getD 101 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hneS)
               have hz := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false hsz hcS
               xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
               · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_other hv hv1 hus hs hz, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
               · rw [KCells_eq_at V _ hB.symm]
                 simp only [KRest]
                 rw [hSr]
                 xsep hm
               · show 3 * φ1 + 1 < 3 * φ1 + 3; omega)
            | (
               xcut (.rn f σc cur mf σ1 x1 φ1 v1)
               · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
               · rw [KCells_eq_at V _ hB.symm]
                 simp only [KRest]
                 rw [hSr]
                 xsep hm
               · show 3 * φ1 + 2 < 3 * φ1 + 3; omega)

theorem r_rn {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) {nr : Nat} (hnr : nr + 48 ≤ cStackSlack)
    (hrn : ∀ f, KnotBelow V K (f + 1) → (rnC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.rn f σc cur mf σ1 x1 φ1 v1) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1,
    hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨hv0, -, -, -, hv32⟩ := live_facts hrep1.1 hl1
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this
  xrun hk
  wcallK2 (hrn f hbelow) with
    (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨v1, y.a.d⟩⟩ : KArgs V HD) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 h13 hv32, h12, hl1⟩
  case hrep => exact hrep1
  case hn => show φ1 ≤ f; omega
  case htop => show φ1 ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnr; omega
  case hacc => exact hacc1
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt]
    have hG2 : KGeom V y.x x2 := hgeo1.trans hgeo2
    have hX2 : y.σ.store.Ext σ2.store := hext1.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
    have hφ2' : φ2 ≤ φ1 := hφ2
    have hacc2 : KAcc V y.S y.B x2 := hacc1.of_geom hgeo2
    xstep 2
    ·
      rename_i hz
      cases v2 with
      | some r2 =>
        obtain ⟨hr2, hl2⟩ := hres2
        obtain ⟨h0, -, -, -, -⟩ := live_facts hrep2.1 hl2
        exact (rax_some hr2 h0 hz).elim
      | none =>
      xcut (.unf f σc cur mf σ1 v1 σ2 x2 φ2)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo,
          htop, rfl, hmod, hm1, hm2, hrep2, hG2, hX2, by omega, hX2_pk, by omega, hl1.ext hext2, hi.ext hext2,
          hacc2, by omega⟩
      · rw [frame_rel hb, ← hsp]
        simp only [FrameS]
        xsep hm
      · show 3 * φ2 + 1 < 3 * φ1 + 2; omega
    ·
      rename_i hz
      cases v2 with
      | none => exact (rax_none hres2 hz).elim
      | some r2 =>
      obtain ⟨hr2, hl2⟩ := hres2
      have hr2' : s2.regs.rax.toBitVec.toNat = r2 := hr2
      obtain ⟨h0, -, -, hr2l, hr232⟩ := live_facts hrep2.1 hl2
      obtain ⟨ev2, hv2⟩ := Option.isSome_iff_exists.1 hl2
      have hB2 : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB ▸ hacc2.1.2.1
      have hr2a : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by omega
      rw [KCells_eq_at V _ hB.symm]
      xrun hk
      ·
        have hlit := lit_of_tag hrep2.1.arena hv2 (by rw [← hr2']; assumption) (Or.inl rfl)
        xcut (.put σ2 x2 φ2 r2)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hr2', hS14, hB15, hal, hlo1, harea, hlo,
            htop, hmod.trans (tail_lit hm1 hm2 hlit), hrep2, hG2, hX2, by omega, hX2_pk, hl2,
            hi.ext hext2, hacc2⟩
        · rw [frame_rel hb, ← hsp, KCells_eq_at V _ hB.symm]
          simp only [FrameS]
          xsep hm
        · show 0 < 3 * φ1 + 2; omega
      ·
        have hlit := lit_of_tag hrep2.1.arena hv2 (by rw [← hr2']; assumption) (Or.inr rfl)
        xcut (.put σ2 x2 φ2 r2)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hr2', hS14, hB15, hal, hlo1, harea, hlo,
            htop, hmod.trans (tail_lit hm1 hm2 hlit), hrep2, hG2, hX2, by omega, hX2_pk, hl2,
            hi.ext hext2, hacc2⟩
        · rw [frame_rel hb, ← hsp, KCells_eq_at V _ hB.symm]
          simp only [FrameS]
          xsep hm
        · show 0 < 3 * φ1 + 2; omega
      ·
        rename_i h9 h10
        rw [hr2'] at h9 h10
        have hnl := notlit_of_tag hrep2.1.arena hv2 h9 h10
        xcut (.loop f σ2 x2 φ2 mf r2)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, zext32 hr2' hr232, hS14, hB15, hal,
            hlo1, harea, hlo, htop, rfl, hmod.trans (tail_nat hm1 hm2 hnl), hrep2, hG2,
            hX2, by omega, hX2_pk, by omega, hl2, hi.ext hext2, hacc2, by omega⟩
        · rw [frame_rel hb, ← hsp, KCells_eq_at V _ hB.symm]
          simp only [FrameS]
          xsep hm
        · show 3 * φ2 + 1 < 3 * φ1 + 2; omega

theorem r_unf {k : Nat} (hk : XInfixAt code k) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit) {nua : Nat} (hnua : nua + 48 ≤ cStackSlack)
    (hua : ∀ f, KnotBelow V K (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC V K nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (n : Nat) (hbelow : KnotBelow V K n) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (v1 : Nat) (σ2 : RState) (x2 : KImg V) (φ2 : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t)
      (.unf f σc cur mf σ1 v1 σ2 x2 φ2) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hm2,
    hrep2, hG2, hX2, hφ, hX2_pk, hφm, hl1, hi, hacc2, hφf⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  obtain ⟨hv0, -, -, -, hv32⟩ := live_facts hrep2.1 hl1
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells V y.S y.B x2 ∗ KnotWords y.S y.lim φ2 y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.WhnfUaCall.wpS_callUA _ _ (F := ?F3) (by xtgt) (hua f hbelow)
    (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨v1, y.a.d⟩⟩ : KArgs V HD) ?hmem
    ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 h13 hv32, h12, hl1⟩
  case hrep => exact hrep2
  case hn => show φ2 ≤ f; omega
  case htop => show φ2 ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + nua + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnua; omega
  case hacc => exact hacc2
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hstr3 hext3_pk
    simp only [KAt, ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig]
    have hG3 : KGeom V y.x x3 := hG2.trans hgeo3
    have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
    have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
    have hφ3' : φ3 ≤ φ2 := hφ3
    xstep 2
    ·
      rename_i hz3
      cases v3 with
      | none => exact (rax_none hres3 hz3).elim
      | some r3 =>
      obtain ⟨hr3, hl3⟩ := hres3
      obtain ⟨A, σu, hu, hw⟩ := ConLecheX86.Hand.Prove.F7.WhnfUaCall.uaH_some hm3
      have hs3 : φ3 + 1 ≤ φ2 := by
        rcases hstr3 with h | h
        · cases h
        · exact h
      obtain ⟨mf', rfl⟩ : ∃ mf', mf = mf' + 1 := ⟨mf - 1, by omega⟩
      xcut (.wc f σu A mf' σ3 x3 φ3 r3)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, hr3, hS14, hB15, hal, hlo1, harea,
          hlo, htop, rfl, hmod.trans (tail_unfold hm1 hm2 hu), hw, hrep3, hG3, hX3, by omega, hX3_pk, by omega,
          hl3, hi.ext hext3, hacc2.of_geom hgeo3, by omega⟩
      · rw [frame_rel hb, ← hsp]
        simp only [FrameS]
        xsep hm
      · show 3 * φ3 + 3 < 3 * φ2 + 1; omega
    ·
      rename_i hz3
      cases v3 with
      | some r3 =>
        obtain ⟨hr3, hl3⟩ := hres3
        obtain ⟨h0, -, -, -, -⟩ := live_facts hrep3.1 hl3
        exact (rax_some hr3 h0 hz3).elim
      | none =>
      have hu := ConLecheX86.Hand.Prove.F7.WhnfUaCall.uaH_none hm3
      xrun hk
      xcut (.put σ3 x3 φ3 v1)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, zext32 h13 hv32, hS14, hB15, hal, hlo1,
          harea, hlo, htop, hmod.trans (tail_stuck hm1 hm2 hu), hrep3, hG3, hX3, by omega, hX3_pk,
          hl1.ext hext3, hi.ext hext3, hacc2.of_geom hgeo3⟩
      · rw [frame_rel hb, ← hsp]
        simp only [FrameS]
        xsep hm
      · show 0 < 3 * φ2 + 1; omega

/-- **`whnf` meets its contract at rank `n`** on every host that holds its code, at every placement `k`, from the
family below `n` (`whnf_core` at rank `n - 1`), `reduce_nat` and `whnf_core_ua` at rank `n - 1` (from the family
below `n`), and `kr_x_get`, `kr_x_put` at `fuelTop`, when the knot's whnf slot at every level `f + 1` is the memo
slot around M3c's loop over level `f` (`hK`; the model's knot: `today_slot`). -/
theorem whnf_meets_code {k : Nat} (hk : XInfixAt code k) (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      slotH (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    {ng nw np nr nua : Nat} (hng : ng + 48 ≤ cStackSlack) (hnw : nw + 48 ≤ cStackSlack) (hnp : np + 48 ≤ cStackSlack)
    (hnr : nr + 48 ≤ cStackSlack) (hnua : nua + 48 ≤ cStackSlack)
    (hget : (getC V probeW ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, KnotBelow V K (f + 1) → (runC V (fun fe e => run fe e (K fe f e)) nw f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hput : (putC V putW np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hrn : ∀ f, KnotBelow V K (f + 1) → (rnC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, KnotBelow V K (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC V K nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K probeW putW n y R ra t).runs_label
    (fun
      | .entry => r_entry V K hk probeW putW run hK n y R ra t
      | .full => r_full V K hk probeW putW run hK hng hnw hget hrun n hbelow y R ra t
      | .loop f σc xc φc mf cur => r_loop V K hk probeW putW n hbelow y R ra t f σc xc φc mf cur
      | .wc f σc cur mf σ1 x1 φ1 v1 => r_wc V K hk hRn probeW putW n y R ra t f σc cur mf σ1 x1 φ1 v1
      | .rn f σc cur mf σ1 x1 φ1 v1 => r_rn V K hk probeW putW hnr hrn n hbelow y R ra t f σc cur mf σ1 x1 φ1 v1
      | .unf f σc cur mf σ1 v1 σ2 x2 φ2 =>
          r_unf V K hk probeW putW hnua hua n hbelow y R ra t f σc cur mf σ1 v1 σ2 x2 φ2
      | .put σp xp φp v => r_put V K hk probeW putW hnp hput n y R ra t σp xp φp v)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by omega)⟩ hmem

omit [XHost] in
/-- The blocks are the reader's reading of the pinned text's `whnf.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.whnf := by rfl

/-- **`whnf` meets its contract.** The code the reader reads from the pinned text's `whnf.s`,
placed anywhere in any host program, meets the layer's `whnfC V K n` (the knot form `rmC` at rank `n`,
over any view `V` and any knot `K` whose whnf slot is the memo slot around M3c's loop) whenever the family below `n`
holds and the code at `reduce_nat`, `whnf_core_ua`, `kr_x_get`, `kr_x_put` meets theirs: for every model state the
bytes stand for (`KRep`), every live handle `i` in `rdi` and depth `d` in `rsi`, the call returns `rax` = the value
of `(K fe n eager).whnf d i` with the new state's image in memory, or ends at a give-up. -/
theorem whnf_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.whnf k) (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V)
    (probeW : EnvV → Bool → Handle → RM (Option Handle)) (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      slotH (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    {ng nw np nr nua : Nat} (hng : ng + 48 ≤ cStackSlack) (hnw : nw + 48 ≤ cStackSlack) (hnp : np + 48 ≤ cStackSlack)
    (hnr : nr + 48 ≤ cStackSlack) (hnua : nua + 48 ≤ cStackSlack)
    (hget : (getC V probeW ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, KnotBelow V K (f + 1) → (runC V (fun fe e => run fe e (K fe f e)) nw f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hput : (putC V putW np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hrn : ∀ f, KnotBelow V K (f + 1) → (rnC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, KnotBelow V K (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC V K nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf") :=
  whnf_meets_code V K (code_eq_text ▸ hk) hRn probeW putW run hK hng hnw hnp hnr hnua hget hrun hput hrn hua n hbelow

end ConLecheX86.F2.Prove.F7.Whnf
