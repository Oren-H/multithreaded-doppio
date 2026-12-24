import ConLecheX86.F2.Prove.F7.ByteLit.Callees
import ConLecheX86.F2.Prove.F7.ByteLit.Facts
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ByteData
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- `byte_lit_data:` (7 instructions). -/
def b0 : Program := ⸨prog|
byte_lit_data:
  pushq %rbx
  pushq %r12
  pushq %r13
  movl %edi, %edi
  movq 8(%r15,%rdi,4), %r12
  leaq 16(%r15,%rdi,4), %rbx
  movl 8612(%r14), %r13d⸩

/-- `byte_lit_data__loop:` (16 instructions). -/
def b1 : Program := ⸨prog|
byte_lit_data__loop:
  testq %r12, %r12
  je byte_lit_data__done
  movzbl -1(%rbx,%r12), %edi
  subq $1, %r12
  callq st_mk_natlit
  movl 8608(%r14), %edi
  movl %eax, %esi
  callq st_mk_app
  movl 8616(%r14), %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, %edi
  movl %r13d, %esi
  callq st_mk_app
  movl %eax, %r13d
  jmp byte_lit_data__loop⸩

/-- `byte_lit_data__done:` (7 instructions). -/
def b2 : Program := ⸨prog|
byte_lit_data__done:
  movl 8620(%r14), %edi
  movl %r13d, %esi
  callq st_mk_app
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The model's run -/

/-- One byte of the fold: `List.cons UInt8 (UInt8.ofNat (lit b)) e`. -/
def step (ofNat consU : Handle) (b : UInt8) (e : Handle) : RM Handle := do
  let l ← mkEF2 (.natLit b.toNat)
  let y ← Red.mkAppF2 ofNat l
  let a ← Red.mkAppF2 consU y
  Red.mkAppF2 a e

/-- The model from its four terms: the fold, then the last application. -/
theorem model_eq {σ : RState} {b : ByteArray} {t mkU consU ofNat nilU : Handle}
    (hb : σ.store.viewB? t = some b) (ht : ByteLit.byteTermsHF2 σ = .ok ((mkU, consU, ofNat, nilU), σ)) :
    (do Red.byteLitDataHF2 (← Red.bytesOf t)) σ =
      (b.data.toList.foldrM (step ofNat consU) nilU >>= fun e => Red.mkAppF2 mkU e) σ := by
  have h1 : Red.bytesOf t σ = .ok (b, σ) := by
    simp [Red.bytesOf, Red.readS, hb, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      StateT.pure, Except.pure, Except.bind]
  rw [RM.bind_ok h1, ByteLit.byteLitDataHF2_eq, RM.bind_ok ht]
  rfl

/-- The fold over a list with one more byte at its end. -/
theorem fold_snoc {f : UInt8 → Handle → RM Handle} {bs : List UInt8} {b : UInt8} {e e' : Handle} {σ σ' : RState}
    (h : f b e σ = .ok (e', σ')) : ((bs ++ [b]).foldrM f e) σ = (bs.foldrM f e') σ' := by
  rw [List.foldrM_append]
  show ((f b e >>= fun x => pure x) >>= fun i => bs.foldrM f i) σ = _
  have h2 : (f b e >>= fun x => (pure x : RM Handle)) σ = .ok (e', σ') := by rw [RM.bind_ok h]; rfl
  rw [RM.bind_ok h2]

theorem step_run {ofNat consU l y a r e : Handle} {b : UInt8} {σ σ1 σ2 σ3 σ4 : RState}
    (h1 : mkNatLitHF2 b.toNat σ = .ok (l, σ1)) (h2 : mkAppHF2 ofNat l σ1 = .ok (y, σ2))
    (h3 : mkAppHF2 consU y σ2 = .ok (a, σ3)) (h4 : mkAppHF2 a e σ3 = .ok (r, σ4)) :
    step ofNat consU b e σ = .ok (r, σ4) := by
  unfold step
  have h1' : mkEF2 (.natLit b.toNat) σ = .ok (l, σ1) := h1
  have h2' : Red.mkAppF2 ofNat l σ1 = .ok (y, σ2) := h2
  have h3' : Red.mkAppF2 consU y σ2 = .ok (a, σ3) := h3
  rw [RM.bind_ok h1', RM.bind_ok h2', RM.bind_ok h3']
  exact h4

theorem run_done {σ σ' σ1 : RState} {b : ByteArray} {t mkU consU ofNat nilU e r : Handle} {j : Nat} (hj : j = 0)
    (hb : σ.store.viewB? t = some b) (ht : ByteLit.byteTermsHF2 σ = .ok ((mkU, consU, ofNat, nilU), σ))
    (hf : (b.data.toList.foldrM (step ofNat consU) nilU) σ = ((b.data.toList.take j).foldrM (step ofNat consU) e) σ')
    (h : mkAppHF2 mkU e σ' = .ok (r, σ1)) : (do Red.byteLitDataHF2 (← Red.bytesOf t)) σ = .ok (r, σ1) := by
  subst hj
  rw [model_eq hb ht]
  have hf' : (b.data.toList.foldrM (step ofNat consU) nilU) σ = .ok (e, σ') := hf
  rw [RM.bind_ok hf']
  exact h

/-! ## The cut table -/

section Region

variable [XHost] (V : KView)

inductive Cut
  | entry
  | loop (m : Nat) (e : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat)

/-- What holds of the model and the image at the loop head, with the first `m` bytes still to be taken. -/
structure Inv (x : KArgs V ConLecheX86.Prove.F7.N1) (b : ByteArray) (m : Nat) (e : Handle) (σ' : RState) (x' : KImg V)
    (φ' : Nat) : Prop where
  le : m ≤ b.data.toList.length
  fold : (b.data.toList.foldrM (step (x.x.hs.getD 104 0#32).toNat (x.x.hs.getD 106 0#32).toNat)
      (x.x.hs.getD 105 0#32).toNat) x.σ =
    ((b.data.toList.take m).foldrM (step (x.x.hs.getD 104 0#32).toNat (x.x.hs.getD 106 0#32).toNat) e) σ'
  live : LiveE σ'.store e
  rep : KRep V x.fe x' σ'
  geo : KGeom V x.x x'
  ext : x.σ.store.Ext σ'.store
  fuel : φ' ≤ x.φ
  pads : KPadsKept x.σ.store σ'.store x.x.img x'.img

/-- The memory at the loop head: the reduction state, the knot's words, the stack area, the three pushed words, the return
cell, the caller's frame. -/
def LMem (x : KArgs V ConLecheX86.Prove.F7.N1) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (φ' : Nat)
    (s : MachineData) : SepProp :=
  KCells V x.S x.B x' ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ') ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
    memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R

def cuts (nd : Nat) (x : KArgs V ConLecheX86.Prove.F7.N1) (b : ByteArray) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "byte_lit_data"
    | .loop .. => "byte_lit_data__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (byteDataK V nd).args x s ∧ (byteDataK V nd).acc x s
    | .loop m e σ' x' φ' => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        s.regs.rbx.toBitVec = x.B + BitVec.ofNat 64 (4 * x.a.v + 16) ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 m ∧
        s.regs.r13.toBitVec.toNat = e ∧ Inv V x b m e σ' x' φ'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .loop _ _ _ x' φ' => fun s => SepProp.Satisfies (LMem V x R ra t x' φ' s)
  meas
    | .entry => fun _ => 2 * b.data.toList.length + 2
    | .loop m .. => fun _ => 2 * m + 1

omit [XHost] in
/-- A term of the H area is live in every later store, below `2^32`. -/
theorem live_lt {x : KArgs V ConLecheX86.Prove.F7.N1} {σ' : RState} {x' : KImg V} (hr : KRep V x.fe x' σ') {h : Handle}
    (hl : LiveE σ'.store h) : h < 2 ^ 32 := LiveE.lt32 hr.1.wf2 hl

omit [XHost] in
/-- A 32-bit handle in a register, zero-extended. -/
theorem zext32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))

/-- A span of the stack area, up to the cell at its top, is readable. -/
theorem rd_stack {lo r a : BitVec 64} {n : Nat} (ha : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : RdOK a n := by
  obtain ⟨_, h8, hw⟩ := ha
  refine RdOK.within_wr hw ?_
  have e : (a - lo).toNat = a.toNat - lo.toNat := by
    have := a.isLt; simp only [BitVec.toNat_sub]; lia
  rw [e]; lia

omit [XHost] in
/-- The address of the byte that the loop reads. -/
theorem byte_ea {B rbx r12 : BitVec 64} {tn m : Nat} (hbx : rbx = B + BitVec.ofNat 64 (4 * tn + 16))
    (h12 : r12 = BitVec.ofNat 64 m) :
    rbx + r12 - 1#64 = B + BitVec.ofNat 64 (4 * tn + 16 + m - 1) := by
  rw [hbx, h12]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- **The byte that the loop reads**: byte `m - 1` of the list. -/
theorem byte_rd {P F : SepProp} {B rbx r12 : BitVec 64} {us : List (BitVec 32)} {tn m : Nat} {bs : List UInt8}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hspan : tn + 4 + 2 * ((bs.length + 7) / 8) ≤ us.length)
    (hm : m ≤ bs.length)
    (hbyte : ∀ i (hi : i < bs.length),
      ((us.getD (tn + 4 + i / 4) 0#32 >>> (8 * (i % 4))).setWidth 8).toNat = (bs[i]'hi).toNat)
    (hbx : rbx = B + BitVec.ofNat 64 (4 * tn + 16)) (h12 : r12 = BitVec.ofNat 64 m) :
    ∃ v : BitVec 8, (∀ h0 : 0 < m, v.toNat = (bs[m - 1]'(by lia)).toNat) ∧
      MemRd (Satisfies P) (rbx + r12 - 1#64) .W8 v := by
  have hrd := MemRd.of_words32_unitU (j := (4 * tn + 16 + m - 1) / 4) (o := (4 * tn + 16 + m - 1) % 4) (w := .W8) h
    (by simp [Width.bytes]; lia) (by lia)
  have e : B + BitVec.ofNat 64 (4 * ((4 * tn + 16 + m - 1) / 4)) + BitVec.ofNat 64 ((4 * tn + 16 + m - 1) % 4) =
      rbx + r12 - 1#64 := by
    rw [byte_ea hbx h12, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; lia
  rw [e] at hrd
  refine ⟨_, fun h0 => ?_, hrd⟩
  have e1 : (4 * tn + 16 + m - 1) / 4 = tn + 4 + (m - 1) / 4 := by lia
  have e2 : (4 * tn + 16 + m - 1) % 4 = (m - 1) % 4 := by lia
  have := hbyte (m - 1) (by lia)
  rw [← e1, ← e2] at this
  exact this

theorem byte_rdok {B rbx r12 : BitVec 64} {L tn m len : Nat} (hB : RdOK B (4 * L)) (hL : L ≤ 2 ^ 32)
    (hspan : tn + 4 + 2 * ((len + 7) / 8) ≤ L) (hm : m ≤ len)
    (hbx : rbx = B + BitVec.ofNat 64 (4 * tn + 16)) (h12 : r12 = BitVec.ofNat 64 m) : RdOK (rbx + r12 - 1#64) 1 :=
  hB.within (by
    rw [byte_ea hbx h12, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia)

omit [XHost] in
/-- **The stack area at the frame of the three pushed words**: `s` is `rsp` in the loop, `r` at the entry. -/
theorem frame_up {lo r s : BitVec 64} (h : r = s + 24#64) (hlo : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion s 8 ∗ (memRegion (s + 8#64) 8 ∗ (memRegion (s + 16#64) 8 ∗
      memRegion lo (s.toNat - lo.toNat))) := by
  rw [frame3 hlo]
  have e1 : r - 24#64 = s := by rw [h, BitVec.add_sub_cancel]
  have e2 : r - 16#64 = s + 8#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 8#64 = s + 16#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]

omit [XHost] in
/-- The list up to `m`, with its last byte apart. -/
theorem take_last {bs : List UInt8} {m : Nat} (h0 : 0 < m) (hm : m ≤ bs.length) :
    bs.take m = bs.take (m - 1) ++ [bs[m - 1]'(by lia)] := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by lia⟩
  simp only [Nat.add_sub_cancel]
  rw [List.take_succ_eq_append_getElem (by lia)]

end Region
end
end ConLecheX86.F2.Prove.F7.ByteData
