import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Pilot.NatAdd
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86.Prove.Nat.F3bSpecs
import ConLecheX86.Prove.Nat.DivmodMath
import ConLecheX86.Prove.Nat.DivmodCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

/-! ## Facts of the arguments -/

/-- The pure facts the contract's arguments give, and the access facts of the four buffers. -/
def Facts [XHost] (x : DivArgs) : Prop :=
  x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ 1 ≤ x.b.length ∧
    x.a.length ≤ x.q.length ∧ x.b.length + 1 ≤ x.r.length ∧ x.q.length < 2 ^ 53 ∧ x.r.length < 2 ^ 53 ∧
    Canonical x.a ∧ Canonical x.b ∧
    X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.pq (8 * x.q.length) ∧ X86WP.WrOK x.pr (8 * x.r.length)

/-- `A`, `B`: the two numbers. -/
abbrev _root_.ConLecheX86.Prove.Nat.DivArgs.A (x : DivArgs) : Nat := natOfWords x.a
abbrev _root_.ConLecheX86.Prove.Nat.DivArgs.B (x : DivArgs) : Nat := natOfWords x.b

/-- The words of `a` that path L's bit loop walks: `la - lb + 1`. -/
def _root_.ConLecheX86.Prove.Nat.DivArgs.mw (x : DivArgs) : Nat := x.a.length - x.b.length + 1

/-! ## The cut table -/

inductive Cut
  | entry | sLoop | wLoop | cLoop | qzLoop | tLoop
  | bit (Q R : List (BitVec 64))
  | dbl (Q R : List (BitVec 64)) (β : Bool)
  | cmp (Q R : List (BitVec 64))
  | sub (Q R : List (BitVec 64))
  | stripR (Q R : List (BitVec 64))
  | stripQ (Q R : List (BitVec 64))

variable [XHost]

/-- The frame every cut keeps, with the return cell readable. -/
def Frame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    X86WP.RdOK t.regs.rsp.toBitVec 8

/-- The registers of path L that hold for the whole bit loop. -/
def LRegs (x : DivArgs) (s : MachineData) : Prop :=
  s.regs.rdx.toBitVec = x.pb ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
  s.regs.r8.toBitVec = x.pq ∧ s.regs.r9.toBitVec = x.pr ∧
  s.regs.r10.toBitVec = BitVec.ofNat 64 x.b.length ∧ 2 ≤ x.b.length ∧ x.b.length ≤ x.a.length

/-- The remainder buffer during path L: `R` (`lb + 1` words) then the rest of the caller's buffer. -/
def rbuf (x : DivArgs) (R : List (BitVec 64)) : List (BitVec 64) := R ++ x.r.drop (x.b.length + 1)

/-- The quotient buffer during path L: `Q` (`la` words) then the rest of the caller's buffer. -/
def qbuf (x : DivArgs) (Q : List (BitVec 64)) : List (BitVec 64) := Q ++ x.q.drop x.a.length

def cuts (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_divmod" | .sLoop => "nat_divmod__s_loop" | .wLoop => "nat_divmod__w_loop"
    | .cLoop => "nat_divmod__c_loop" | .qzLoop => "nat_divmod__qz_loop"
    | .tLoop => "nat_divmod__t_loop" | .bit _ _ => "nat_divmod__bit_loop"
    | .dbl _ _ _ => "nat_divmod__dbl_loop" | .cmp _ _ => "nat_divmod__cmp_loop"
    | .sub _ _ => "nat_divmod__sub_loop" | .stripR _ _ => "nat_divmod__strip_r"
    | .stripQ _ _ => "nat_divmod__strip_q_loop"
  pre
    | .entry => fun s => Frame t s ∧ natDivC.args x s ∧ natDivC.acc x s
    | .sLoop => fun s => Frame t s ∧ Facts x ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
        s.regs.r9.toBitVec = x.pr ∧ x.a.length < x.b.length ∧ s.regs.r10.toBitVec.toNat ≤ x.a.length
    | .wLoop => fun s => Frame t s ∧ Facts x ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
        s.regs.r8.toBitVec = x.pq ∧ s.regs.r9.toBitVec = x.pr ∧ x.b.length = 1 ∧
        s.regs.r10.toBitVec = x.b.getD 0 0#64 ∧ s.regs.rcx.toBitVec.toNat ≤ x.a.length ∧
        s.regs.rdx.toBitVec.toNat = natOfWords (x.a.drop s.regs.rcx.toBitVec.toNat) % x.B
    | .cLoop => fun s => Frame t s ∧ Facts x ∧ LRegs x s ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.mw ∧
        s.regs.r11.toBitVec.toNat < x.mw
    | .qzLoop => fun s => Frame t s ∧ Facts x ∧ LRegs x s ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.mw ∧
        x.mw ≤ s.regs.r11.toBitVec.toNat ∧ s.regs.r11.toBitVec.toNat < x.a.length
    | .tLoop => fun s => Frame t s ∧ Facts x ∧ LRegs x s ∧
        s.regs.rdi.toBitVec = x.pa + BitVec.ofNat 64 (8 * x.mw) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.mw ∧
        s.regs.r11.toBitVec.toNat + 1 < x.b.length
    | .bit Q R' => fun s => Frame t s ∧ Facts x ∧ LRegs x s ∧
        s.regs.rcx.toBitVec.toNat ≤ 64 * x.a.length ∧ Q.length = x.a.length ∧ R'.length = x.b.length + 1 ∧
        natOfWords Q = qv x.A x.B s.regs.rcx.toBitVec.toNat ∧ natOfWords R' = rv x.A x.B s.regs.rcx.toBitVec.toNat
    | .dbl Q R' β => fun s => Frame t s ∧ Facts x ∧ LRegs x s ∧
        s.regs.rcx.toBitVec.toNat < 64 * x.a.length ∧ Q.length = x.a.length ∧ R'.length = x.b.length + 1 ∧
        natOfWords Q = qc x.A x.B s.regs.rcx.toBitVec.toNat ∧
        natOfWords R' = rv x.A x.B (s.regs.rcx.toBitVec.toNat + 1) ∧ β = x.A.testBit s.regs.rcx.toBitVec.toNat ∧
        s.regs.r11.toBitVec.toNat ≤ x.b.length + 1 ∧
        s.regs.rdi.toBitVec = mask (dblLoop R' β s.regs.r11.toBitVec.toNat).2
    | .cmp Q R' => fun s => Frame t s ∧ Facts x ∧ LRegs x s ∧
        s.regs.rcx.toBitVec.toNat < 64 * x.a.length ∧ Q.length = x.a.length ∧ R'.length = x.b.length + 1 ∧
        natOfWords Q = qc x.A x.B s.regs.rcx.toBitVec.toNat ∧ natOfWords R' = r2 x.A x.B s.regs.rcx.toBitVec.toNat ∧
        s.regs.r11.toBitVec.toNat ≤ x.b.length ∧ TopEq R' x.b s.regs.r11.toBitVec.toNat
    | .sub Q R' => fun s => Frame t s ∧ Facts x ∧ LRegs x s ∧
        s.regs.rcx.toBitVec.toNat < 64 * x.a.length ∧ Q.length = x.a.length ∧ R'.length = x.b.length + 1 ∧
        natOfWords Q = qc x.A x.B s.regs.rcx.toBitVec.toNat ∧ natOfWords R' = r2 x.A x.B s.regs.rcx.toBitVec.toNat ∧
        x.B ≤ r2 x.A x.B s.regs.rcx.toBitVec.toNat ∧
        s.regs.r11.toBitVec.toNat ≤ x.b.length ∧
        s.regs.rdi.toBitVec = mask (subLoop R' x.b s.regs.r11.toBitVec.toNat).2
    | .stripR Q R' => fun s => Frame t s ∧ Facts x ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧ s.regs.r8.toBitVec = x.pq ∧
        s.regs.r9.toBitVec = x.pr ∧ Q.length = x.a.length ∧ R'.length = x.b.length + 1 ∧
        natOfWords Q = x.A / x.B ∧ natOfWords R' = x.A % x.B ∧
        s.regs.rdx.toBitVec.toNat ≤ x.b.length + 1 ∧
        ∀ i, s.regs.rdx.toBitVec.toNat ≤ i → i < x.b.length + 1 → R'.getD i 0#64 = 0#64
    | .stripQ Q R' => fun s => Frame t s ∧ Facts x ∧
        s.regs.r8.toBitVec = x.pq ∧ Q.length = x.a.length ∧ natOfWords Q = x.A / x.B ∧
        R'.length = x.r.length ∧ s.regs.rdx.toBitVec.toNat ≤ x.b.length ∧
        natOfWords (R'.take s.regs.rdx.toBitVec.toNat) = x.A % x.B ∧
        Canonical (R'.take s.regs.rdx.toBitVec.toNat) ∧
        R'.drop (x.b.length + 1) = x.r.drop (x.b.length + 1) ∧
        s.regs.rax.toBitVec.toNat ≤ x.a.length ∧
        ∀ i, s.regs.rax.toBitVec.toNat ≤ i → i < x.a.length → Q.getD i 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natDivC.pre x t.noMem ∗ R))
    | .sLoop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* x.q) ∗
          (s.regs.r9.toBitVec ↦₆₄* (x.a.take s.regs.r10.toBitVec.toNat ++
            x.r.drop s.regs.r10.toBitVec.toNat))) ∗ R))
    | .wLoop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗
          (x.pq ↦₆₄* (x.q.take s.regs.rcx.toBitVec.toNat ++
            wordsOf (x.a.length - s.regs.rcx.toBitVec.toNat)
              (natOfWords (x.a.drop s.regs.rcx.toBitVec.toNat) / x.B) ++ x.q.drop x.a.length)) ∗
          (x.pr ↦₆₄* x.r)) ∗ R))
    | .cLoop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗
          (x.pq ↦₆₄* (x.a.take s.regs.r11.toBitVec.toNat ++ x.q.drop s.regs.r11.toBitVec.toNat)) ∗
          (x.pr ↦₆₄* x.r)) ∗ R))
    | .qzLoop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗
          (x.pq ↦₆₄* ((x.a.take x.mw ++ List.replicate (s.regs.r11.toBitVec.toNat - x.mw) 0#64) ++
            x.q.drop s.regs.r11.toBitVec.toNat)) ∗
          (x.pr ↦₆₄* x.r)) ∗ R))
    | .tLoop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a.take x.mw) ∗ ((x.pa + BitVec.ofNat 64 (8 * x.mw)) ↦₆₄ᵣ* x.a.drop x.mw) ∗
          (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* qbuf x (x.a.take x.mw ++ List.replicate (x.a.length - x.mw) 0#64)) ∗
          (x.pr ↦₆₄* ((x.a.drop x.mw).take s.regs.r11.toBitVec.toNat ++ x.r.drop s.regs.r11.toBitVec.toNat))) ∗ R))
    | .bit Q R' => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* qbuf x Q) ∗
          (x.pr ↦₆₄* rbuf x R')) ∗ R))
    | .dbl Q R' β => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* qbuf x Q) ∗
          (x.pr ↦₆₄* ((dblLoop R' β s.regs.r11.toBitVec.toNat).1 ++
            (rbuf x R').drop s.regs.r11.toBitVec.toNat))) ∗ R))
    | .cmp Q R' => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* qbuf x Q) ∗
          (x.pr ↦₆₄* rbuf x R')) ∗ R))
    | .sub Q R' => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* qbuf x Q) ∗
          (x.pr ↦₆₄* ((subLoop R' x.b s.regs.r11.toBitVec.toNat).1 ++
            (rbuf x R').drop s.regs.r11.toBitVec.toNat))) ∗ R))
    | .stripR Q R' => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* qbuf x Q) ∗
          (x.pr ↦₆₄* rbuf x R')) ∗ R))
    | .stripQ Q R' => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* qbuf x Q) ∗
          (x.pr ↦₆₄* R')) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 200
    | .sLoop => fun s => 2 ^ 54 - s.regs.r10.toBitVec.toNat
    | .wLoop => fun s => 2 ^ 54 + s.regs.rcx.toBitVec.toNat
    | .cLoop => fun s => 2 ^ 60 * (64 * x.a.length) + 2 ^ 58 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .qzLoop => fun s => 2 ^ 60 * (64 * x.a.length) + 2 ^ 57 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .tLoop => fun s => 2 ^ 60 * (64 * x.a.length) + 2 ^ 56 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .bit _ _ => fun s => 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55
    | .dbl _ _ _ => fun s => 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + 3 * 2 ^ 54 +
        (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .cmp _ _ => fun s => 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + 2 * 2 ^ 54 +
        s.regs.r11.toBitVec.toNat + 1
    | .sub _ _ => fun s => 2 ^ 60 * s.regs.rcx.toBitVec.toNat + 2 ^ 55 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .stripR _ _ => fun s => 2 ^ 54 + s.regs.rdx.toBitVec.toNat
    | .stripQ _ _ => fun s => s.regs.rax.toBitVec.toNat + 1

/-! ## The return -/

/-- A return of `nat_divmod`: what the contract's outcome asks, from the result relation and the memory. -/
theorem dm_ret {x : DivArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (q' r' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : DivResult x st.regs.rax.toBitVec st.regs.rdx.toBitVec q' r')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* q') ∗ (x.pr ↦₆₄* r')) ∗ R)) :
    natDivC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natDivC_eq, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right q' (X86WP.Heap.Entails.sepExists_right r' (SepProp.pure_intro hres))

/-! ## The regions -/

omit [XHost] in
theorem ult_true {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem ult_false {u v : BitVec 64} (h : u.ult v = false) : ¬u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

omit [XHost] in
/-- A read-only word array, its first word split off, in the normaliser's form. -/
theorem wordsRO_split0 (a : BitVec 64) (l : List (BitVec 64)) (h : 0 < l.length) :
    (a ↦₆₄ᵣ* l) = (a ↦₆₄ᵣ* l.take 0) ∗ (a ↦₆₄ᵣ l.getD 0 0#64) ∗ ((a + 8#64) ↦₆₄ᵣ* l.drop 1) := by
  have := ConLecheX86.WordArrays.wordsRO_split a l 0 h
  rw [this]; congr 2 <;> simp

theorem natDivC_pre (x : DivArgs) (t : MachineData) :
    natDivC.pre x t = ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* x.q) ∗ (x.pr ↦₆₄* x.r)) := rfl

theorem result_small (x : DivArgs) (hF : Facts x) (hlt : x.a.length < x.b.length) :
    DivResult x 0#64 (BitVec.ofNat 64 x.a.length) x.q (x.a ++ x.r.drop x.a.length) := by
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, _⟩ := hF
  have hAB : x.A < x.B := natOfWords_lt_of_length_lt x.a x.b hcb hlt
  have hla : (BitVec.ofNat 64 x.a.length).toNat = x.a.length := toNat_ofNat_lt (by omega)
  have htk : (x.a ++ x.r.drop x.a.length).take x.a.length = x.a := List.take_left' rfl
  refine ⟨rfl, ?_, by simp, by rw [hla]; omega, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [List.length_append, List.length_drop]; omega
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, natOfWords_nil]
    exact (Nat.div_eq_of_lt hAB).symm
  · rw [hla, htk]; exact (Nat.mod_eq_of_lt hAB).symm
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero]; exact Or.inl rfl
  · rw [hla, htk]; exact hca
  · rw [List.drop_append, List.drop_of_length_le (by omega : x.a.length ≤ x.b.length + 1), List.nil_append,
      List.drop_drop]
    congr 1; omega

omit [XHost] in
theorem take_succ_getD (l : List (BitVec 64)) {n : Nat} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0#64] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

omit [XHost] in
theorem mid_take (P S : List (BitVec 64)) (u : BitVec 64) : (P ++ u :: S).take P.length = P :=
  List.take_left' rfl

omit [XHost] in
theorem mid_getD (P S : List (BitVec 64)) (u : BitVec 64) : (P ++ u :: S).getD P.length 0#64 = u := by
  simp [List.getD_eq_getElem?_getD]

omit [XHost] in
theorem mid_drop (P S : List (BitVec 64)) (u : BitVec 64) : (P ++ u :: S).drop (P.length + 1) = S := by
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]; rfl

omit [XHost] in
theorem mid_take' (P S : List (BitVec 64)) (u : BitVec 64) {n : Nat} (h : P.length = n) :
    (P ++ u :: S).take n = P := by subst h; exact mid_take P S u

omit [XHost] in
theorem mid_getD' (P S : List (BitVec 64)) (u : BitVec 64) {n : Nat} (h : P.length = n) :
    (P ++ u :: S).getD n 0#64 = u := by subst h; exact mid_getD P S u

omit [XHost] in
theorem mid_drop' (P S : List (BitVec 64)) (u : BitVec 64) {n : Nat} (h : P.length = n) :
    (P ++ u :: S).drop (n + 1) = S := by subst h; exact mid_drop P S u

omit [XHost] in
theorem B_one (x : DivArgs) (h : x.b.length = 1) : x.B = (x.b.getD 0 0#64).toNat := by
  match hb : x.b, h with
  | [w], _ => simp [DivArgs.B, hb]

omit [XHost] in
/-- `negq; sbbq; negq` on the remainder word: `1` when it is not zero, else `0`. -/
theorem neg_sbb_neg (r : BitVec 64) :
    -(-r - -r - BitVec.ofNat 64 (r != 0#64).toNat) = BitVec.ofNat 64 (r != 0#64).toNat := by
  rw [BitVec.sub_self, BitVec.zero_sub, BitVec.neg_neg]

omit [XHost] in
/-- The remainder of path W as a list: the word, cut to its length (`0` or `1`). -/
theorem rem_word (r : BitVec 64) (rt : List (BitVec 64)) :
    (BitVec.ofNat 64 (r != 0#64).toNat).toNat ≤ 1 ∧
    natOfWords ((r :: rt).take (BitVec.ofNat 64 (r != 0#64).toNat).toNat) = r.toNat ∧
    Canonical ((r :: rt).take (BitVec.ofNat 64 (r != 0#64).toNat).toNat) := by
  by_cases h : r = 0#64
  · subst h; simp [Canonical]
  · have e : (r != 0#64) = true := by simpa using h
    rw [e]; simp [Canonical, h]

end ConLecheX86.Prove.Nat.Divmod
