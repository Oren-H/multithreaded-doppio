import ConLecheX86.F2.Prove.Env.TypeValuedTest
import ConLecheX86.F2.Prove.F9.PinsC.SubstConst0Base

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.F2.Prove.F9.PinsC.NatShape (wpS_rd)
open ConLecheX86.F2.Prove.F11.G0.PiResult (node_facts tag_byte)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- The type of `T`'s field 0 in its projection table is a term of the store. -/
def BodyOK (st : Store) (V : EnvV) (T : Handle) : Prop :=
  ∀ e, V.findProjV st T 0 = some e → (st.viewE? e.body).isSome

/-- The arguments of `field0_ok`. -/
structure FldA where
  T : Handle
  p : Nat
  b : Handle
  k : Nat

def sigF0 : ESig FldA where
  regs x a t := t.regs.rdi.toBitVec.toNat % 2 ^ 32 = a.T ∧ (∃ v, x.st.node? a.T = some (.n v)) ∧
    t.regs.rsi.toBitVec.toNat % 2 ^ 32 = a.p ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = a.b ∧
    t.regs.rcx.toBitVec.toNat % 2 ^ 32 = a.k ∧ TypeOK x.st x.V a.T ∧ BodyOK x.st x.V a.T
  need := 16

theorem isEmpty_false {α : Type} {l : List α} (h : ¬ l.length = 0) : l.isEmpty = false := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- The test of a field's type. -/
def bodyM (st : Store) (b k e : Handle) : Bool := if k = 0 then e == b else appOfConstM st b e

theorem fieldM_none {st : Store} {V : EnvV} {T p b k : Nat} (h : V.findProjV st T 0 = none) :
    fieldM st V T p b k = false := by unfold fieldM; rw [h]; rfl

theorem fieldM_some {st : Store} {V : EnvV} {T p b k : Nat} {e : ProjEntryH} (h : V.findProjV st T 0 = some e) :
    fieldM st V T p b k =
      ((e.numParams == p && e.levelParams.isEmpty && bodyM st b k e.body) && typeValuedM st V T) := by
  unfold fieldM; rw [h]; rfl

theorem appOf_tag {st : Store} {b e : Handle} {v : NodeE} (hv : st.viewE? e = some v) (h : tagOf (.e v) ≠ 5) :
    appOfConstM st b e = false := by
  unfold appOfConstM; rw [hv]
  cases v <;> first | rfl | exact absurd rfl h

theorem appOf_fun {st : Store} {b e f a : Handle} {v : NodeE} (hv : st.viewE? e = some (.app f a))
    (hf : st.viewE? f = some v) (h : tagOf (.e v) ≠ 4) : appOfConstM st b e = false := by
  unfold appOfConstM; rw [hv]; simp only; rw [hf]
  cases v <;> first | rfl | exact absurd rfl h

theorem appOf_const {st : Store} {b e f a c us : Handle} {l : List Handle} (hv : st.viewE? e = some (.app f a))
    (hf : st.viewE? f = some (.const c us)) (hl : st.viewLs? us = some l) :
    appOfConstM st b e = (c == b && l.isEmpty) := by
  unfold appOfConstM; rw [hv]; simp only; rw [hf]; simp only; rw [hl]
  cases l <;> rfl

/-- **A constant node with its level list**: the words the code reads. -/
theorem const_node {st : Store} {img : StoreImg2} (hi : StoreImgOK2 st img) {f : Handle} {v : NodeE}
    (hv : st.viewE? f = some v) (h4 : tagOf (.e v) = 4) :
    ∃ (c u : Nat) (l : List Handle), v = .const c u ∧ st.viewLs? u = some l ∧
      img.us.getD (f + 2) 0#32 = BitVec.ofNat 32 c ∧ img.us.getD (f + 3) 0#32 = BitVec.ofNat 32 u ∧
      c < 2 ^ 32 ∧ u < 2 ^ 32 ∧ u + 4 ≤ img.us.length ∧ f + 8 ≤ img.us.length ∧
      u64At img.us (u + 2) = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  obtain ⟨c, u, rfl⟩ : ∃ c u, v = .const c u := by
    cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd h4 (by simp [tagOf])
  obtain ⟨hc, hu, l, hl⟩ := ConLecheX86.F2.Prove.F9.PinsC.SC0.const_facts hi.wf (ConLecheX86.Link.node?_of_viewE hv)
  obtain ⟨hcnt, hl32⟩ := ConLecheX86.F2.Prove.F9.PinsC.SC0.ls_count hi.wf hi.arena hl
  have hsp := (ConLecheX86.F2.Prove.F11.viewE_span hi.wf2 hi.arena hv).2
  have hfl : u64At img.us (f + 2) = pack c u := ConLecheX86.F2.Prove.F11.viewE_fields hi.arena hv
  have hlen := hi.arena.len
  have hcap := hi.wf2.cap_le
  have hu8 : Node.units (.e (.const c u)) = 8 := rfl
  have hf32 : (f : Nat) + 8 ≤ 2 ^ 32 := by rw [hu8] at hsp; exact Nat.le_trans hsp (by rw [hlen]; exact hcap)
  have hc32 : c < 2 ^ 32 := Nat.lt_of_lt_of_le hc (Nat.le_trans (Nat.le_add_right _ 8) hf32)
  have hu32 : u < 2 ^ 32 := Nat.lt_of_lt_of_le hu (Nat.le_trans (Nat.le_add_right _ 8) hf32)
  obtain ⟨entu, hentu, heu⟩ := node?_eq_some hl
  have hspu := hi.wf2.span _ _ hentu
  rw [heu] at hspu
  have hlu : 4 ≤ Node.units (.ls l) := by
    have hwl : 2 ≤ Node.words (.ls l) := by simp [Node.words]
    have hwl' : Node.units (.ls l) = 2 * Node.words (.ls l) := rfl
    lia
  have hul : u + 4 ≤ img.us.length := by
    rw [hlen]; exact Nat.le_trans (Nat.add_le_add_left hlu u) (Nat.le_trans hspu.2 hi.wf2.top_le)
  refine ⟨c, u, l, rfl, ConLecheX86.F2.Prove.F9.PinsC.SC0.viewLs_of_node hl, ?_, ?_, hc32, hu32, hul, ?_, hcnt, hl32⟩
  · rw [← ConLecheX86.Prove.Store.WordsU.u64At_lo, hfl, pack_loU]
  · rw [show f + 3 = f + 2 + 1 from rfl, ← ConLecheX86.Prove.Store.WordsU.u64At_hi, hfl, pack_hiU hc32]
  · rw [hu8] at hsp; exact hsp

theorem body_reg {w r : BitVec 64} {e b : Nat} (hw : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = e)
    (hr : r.toNat % 2 ^ 32 = b) (h : e = b) : BitVec.setWidth 32 w = BitVec.setWidth 32 r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth] at hw ⊢; lia

theorem body_reg' {w r : BitVec 64} {e b : Nat} (hw : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = e)
    (hr : r.toNat % 2 ^ 32 = b) (h : BitVec.setWidth 32 w = BitVec.setWidth 32 r) : e = b := by
  have h := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at hw h; lia

theorem reg_eq {r : BitVec 64} {b c : Nat} (hr : r.toNat % 2 ^ 32 = b) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 32 r = BitVec.ofNat 32 c) ↔ c = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

variable [XHost]

/-- **The contract of `field0_ok`.** -/
def fieldC : Contract (EArgs FldA) := eC sigF0 (fun x a => fieldM x.st x.V a.T a.p a.b a.k)

def f0 : Program := ⸨prog|
field0_ok:
    subq $8, %rsp
    movl %edi, %edi
    movl %esi, %r9d
    movl %edx, %r10d
    movl %ecx, %r11d
    xorl %esi, %esi
    callq env_find_proj
    testq %rax, %rax
    je field0_ok__no
    cmpl 8(%rax), %r9d
    jne field0_ok__no
    movl 12(%rdx), %r8d
    cmpl $0, (%rcx,%r8,8)
    jne field0_ok__no
    movl 16(%rax), %eax
    testl %r11d, %r11d
    je field0_ok__eq
    cmpb $5, 0(%r15,%rax,4)
    jne field0_ok__no
    movl 4(%r15,%rax,4), %eax
    cmpb $4, 0(%r15,%rax,4)
    jne field0_ok__no
    cmpl 8(%r15,%rax,4), %r10d
    jne field0_ok__no
    movl 12(%r15,%rax,4), %eax
    cmpq $0, 8(%r15,%rax,4)
    jne field0_ok__no
    addq $8, %rsp
    jmp type_valued⸩

def f1 : Program := ⸨prog|
field0_ok__eq:
    cmpl %r10d, %eax
    jne field0_ok__no
    addq $8, %rsp
    jmp type_valued⸩

def f2 : Program := ⸨prog|
field0_ok__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq⸩

def codeF0 : Program := f0 ++ f1 ++ f2

open Tbl

/-- The cut at the two ways into the test of the field's type: the entry's facts are known, `rax` is the type's handle. -/
inductive FCut | entry | no

/-- The cut table: the entry and the answer 0. -/
def cutsF (x : EArgs FldA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "field0_ok" | .no => "field0_ok__no"
  pre
    | .entry => fun s => s = t
    | .no => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.df = false ∧
        Kraken.X64.SysV.SavedRegs t { s with regs := { s.regs with rsp := t.regs.rsp } } ∧
        fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (fieldC.pre x t.noMem ∗ R))
    | .no => fun _ => SepProp.Satisfies (Body x.x R ra t x.x.f)
  meas | .entry => fun _ => 1 | .no => fun _ => 0

/-- What the code after the projection table's entry knows of the state `st`: `s` is the entry's. -/
structure InF (x : EArgs FldA) (s st : MachineData) : Prop where
  rsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64
  df : st.df = false
  rbx : st.regs.rbx = s.regs.rbx
  rbp : st.regs.rbp = s.regs.rbp
  r12 : st.regs.r12 = s.regs.r12
  r13 : st.regs.r13 = s.regs.r13
  r14 : st.regs.r14 = s.regs.r14
  r15 : st.regs.r15 = s.regs.r15
  rdi : st.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.a.T
  r10 : st.regs.r10.toBitVec.toNat % 2 ^ 32 = x.a.b

omit [XHost] in
/-- The body's memory with the store's cells in the registers of `st`. -/
theorem body_st {x : EArgs FldA} {R : SepProp} {ra : Int64} {s st : MachineData} (h : InF x s st) :
    Body x.x R ra s x.x.f = ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((((X86WP.Heap.pointsToWords32 st.regs.r15.toBitVec x.x.img.us) ∗ SRestE s.regs.r14.toBitVec x.x.img) ∗
        EnvCells s.regs.r14.toBitVec x.x.e ∗ FuelCell s.regs.r14.toBitVec x.x.f ∗
        LimitCell s.regs.r14.toBitVec x.x.lim ∗ HCells s.regs.r14.toBitVec x.x.hs) ∗
        memRegion x.x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.x.lo.toNat)) ∗ R) := by
  unfold Body ECells; rw [storeCells2_eq, h.r15]

set_option maxHeartbeats 2000000 in
/-- The end of `field0_ok`'s application branch: the head's node at `rax` is the constant `b` at no levels. -/
theorem f0_const {k : Nat} (hk : XInfixAt codeF0 k) (htv : typeValuedC.Meets 0 (Kraken.Labels.label! "type_valued"))
    {x : EArgs FldA} {R : SepProp} {ra : Int64} {s st : MachineData} (hx : Ent sigF0 x s) (hS : InF x s st)
    {e f a : Handle} {vf : NodeE}
    (hF1 : fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k = (appOfConstM x.x.st x.a.b e && typeValuedM x.x.st x.x.V x.a.T))
    (hvb : x.x.st.viewE? e = some (.app f a)) (hvf : x.x.st.viewE? f = some vf) (hrf : st.regs.rax.toBitVec.toNat = f) :
    wpS (⸨prog|
        cmpb $4, 0(%r15,%rax,4)
        jne field0_ok__no
        cmpl 8(%r15,%rax,4), %r10d
        jne field0_ok__no
        movl 12(%r15,%rax,4), %eax
        cmpq $0, 8(%r15,%rax,4)
        jne field0_ok__no
        addq $8, %rsp
        jmp type_valued⸩)
      (fun s' => Runs (Host.addrOf (k + List.length f0)) s' ((cutsF x R ra s).Tgt (fieldC.Outcome 0 x R ra s) 1))
      (fun a s' => Runs a s' ((cutsF x R ra s).Tgt (fieldC.Outcome 0 x R ra s) 1)) st
      (Satisfies (Body x.x R ra s x.x.f)) := by
  obtain ⟨hal, hdf, ⟨hdi, hT, hsi, hdx, hcx, hty, hbo⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom16 : x.x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨htagf, -, -, hf3, -⟩ := node_facts ⟨hrep.img.wf2, hrep.img.arena⟩ hvf
  have hrB : RdOK st.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [hS.r15]; exact hacc.1.arena
  have hrf0 : st.regs.rax.toBitVec.toNat < x.x.img.us.length := by
    rw [hrf]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3
  have hrf2 : st.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by
    rw [hrf]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hf3
  have ht4 : (BitVec.setWidth 8 (x.x.img.us.getD st.regs.rax.toBitVec.toNat 0#32) = 4#8) ↔ tagOf (.e vf) = 4 := by
    rw [hrf]; exact tag_cmp htagf (by decide)
  have hsv : Kraken.X64.SysV.SavedRegs s st := ⟨hS.rbx, hS.rbp, hS.r12, hS.r13, hS.r14, hS.r15⟩
  have h10 := hS.r10
  rw [body_st hS]
  xrun hk
  ·
    xcut .no
    · refine ⟨hS.rsp, hS.df, hsv, ?_⟩
      have h4 : ¬ tagOf (.e vf) = 4 := fun h => absurd (ht4.2 h) (by simpa using ‹(BitVec.setWidth 8 (x.x.img.us.getD st.regs.rax.toBitVec.toNat 0#32) == 4#8) = false›)
      rw [hF1, appOf_fun hvb hvf h4]; rfl
    · rw [body_st hS]; exact hm
  ·
    obtain ⟨c, u, l, rfl, hvl, hw2, -, hc32, -⟩ := const_node hrep.img hvf (ht4.1 ‹_›)
    have hcb : ¬ c = x.a.b := fun h => absurd ((reg_eq h10 hc32).2 h) (by
      rw [← hw2, ← hrf]; simpa using ‹(BitVec.setWidth 32 st.regs.r10.toBitVec == x.x.img.us.getD (st.regs.rax.toBitVec.toNat + 2) 0#32) = false›)
    xcut .no
    · refine ⟨hS.rsp, hS.df, hsv, ?_⟩
      rw [hF1, appOf_const hvb hvf hvl, show (c == x.a.b) = false from beq_false_of_ne hcb]; rfl
    · rw [body_st hS]; exact hm
  obtain ⟨c, u, l, rfl, hvl, hw2, hw3, hc32, hu32, hul, hf8, hcnt, hl32⟩ := const_node hrep.img hvf (ht4.1 ‹_›)
  have hcb : c = x.a.b := (reg_eq h10 hc32).1 (by rw [← hw2, ← hrf]; assumption)
  have hru : (BitVec.setWidth 64 (x.x.img.us.getD (st.regs.rax.toBitVec.toNat + 3) 0#32)).toNat = u := by
    rw [hrf, hw3, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
      Nat.mod_eq_of_lt (Nat.lt_trans hu32 (by decide))]
  have hrf3 : st.regs.rax.toBitVec.toNat + 3 < x.x.img.us.length := by
    rw [hrf]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hf8
  have hru3 : (BitVec.setWidth 64 (x.x.img.us.getD (st.regs.rax.toBitVec.toNat + 3) 0#32)).toNat + 2 + 1 < x.x.img.us.length := by rw [hru]; lia
  have hF2 : fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k = (l.isEmpty && typeValuedM x.x.st x.x.V x.a.T) := by
    rw [hF1, appOf_const hvb hvf hvl, hcb, beq_self_eq_true, Bool.true_and]
  have hzl : (u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (st.regs.rax.toBitVec.toNat + 3) 0#32)).toNat + 2) = 0#64) ↔ l.length = 0 := by
    rw [hru, hcnt, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  xstep
  ·
    xcut .no
    · refine ⟨hS.rsp, hS.df, hsv, ?_⟩
      have hl0 : ¬ l.length = 0 := fun h => absurd (hzl.2 h) (by simpa using ‹(u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (st.regs.rax.toBitVec.toNat + 3) 0#32)).toNat + 2) == 0#64) = false›)
      rw [hF2, isEmpty_false hl0]; rfl
    · rw [body_st hS]; exact hm
  · have hl0 : l.isEmpty = true := List.isEmpty_iff.2 (List.length_eq_zero_iff.1 (hzl.1 ‹_›))
    refine tail_eC (sig := sigTV) (sig' := sigF0) (m' := fun x a => fieldM x.st x.V a.T a.p a.b a.k) (t := s)
      (f := x.x.f) x.a.T x.a htv
      (by rw [body_st hS]; exact Entails.refl _)
      (by show st.regs.rsp.toBitVec + 8#64 = _; rw [hS.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      ⟨hS.rbx, hS.rbp, hS.r12, hS.r13, hS.r14, hS.r15⟩ hS.df
      ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _) (by lia) hroom hacc harea ⟨hS.rdi, hT, hty⟩
      (by show typeValuedM _ _ _ = _; rw [hF2, hl0]; rfl) ?_
    exact fun st ho => Or.inl ho

set_option maxHeartbeats 8000000 in
/-- `field0_ok`'s application branch: the field's type at `rax` is an application of the constant `b`. -/
theorem f0_app {k : Nat} (hk : XInfixAt codeF0 k) (htv : typeValuedC.Meets 0 (Kraken.Labels.label! "type_valued"))
    {x : EArgs FldA} {R : SepProp} {ra : Int64} {s st : MachineData} (hx : Ent sigF0 x s) (hS : InF x s st)
    {e : Handle} {vb : NodeE}
    (hF1 : fieldM x.x.st x.x.V x.a.T x.a.p x.a.b x.a.k = (appOfConstM x.x.st x.a.b e && typeValuedM x.x.st x.x.V x.a.T))
    (hvb : x.x.st.viewE? e = some vb) (hrb : st.regs.rax.toBitVec.toNat = e) :
    wpS (⸨prog|
        cmpb $5, 0(%r15,%rax,4)
        jne field0_ok__no
        movl 4(%r15,%rax,4), %eax
        cmpb $4, 0(%r15,%rax,4)
        jne field0_ok__no
        cmpl 8(%r15,%rax,4), %r10d
        jne field0_ok__no
        movl 12(%r15,%rax,4), %eax
        cmpq $0, 8(%r15,%rax,4)
        jne field0_ok__no
        addq $8, %rsp
        jmp type_valued⸩)
      (fun s' => Runs (Host.addrOf (k + List.length f0)) s' ((cutsF x R ra s).Tgt (fieldC.Outcome 0 x R ra s) 1))
      (fun a s' => Runs a s' ((cutsF x R ra s).Tgt (fieldC.Outcome 0 x R ra s) 1)) st
      (Satisfies (Body x.x R ra s x.x.f)) := by
  have hrep := hx.rep
  obtain ⟨htag, hfl, -, hb3, hus32⟩ := node_facts ⟨hrep.img.wf2, hrep.img.arena⟩ hvb
  have hrB : RdOK st.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [hS.r15]; exact hx.acc.1.arena
  have hrb0 : st.regs.rax.toBitVec.toNat < x.x.img.us.length := by
    rw [hrb]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hb3
  have hrb1 : st.regs.rax.toBitVec.toNat + 1 < x.x.img.us.length := by
    rw [hrb]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hb3
  have ht5 : (BitVec.setWidth 8 (x.x.img.us.getD st.regs.rax.toBitVec.toNat 0#32) = 5#8) ↔ tagOf (.e vb) = 5 := by
    rw [hrb]; exact tag_cmp htag (by decide)
  rw [body_st hS]
  xrun hk
  ·
    xcut .no
    · refine ⟨hS.rsp, hS.df, ⟨hS.rbx, hS.rbp, hS.r12, hS.r13, hS.r14, hS.r15⟩, ?_⟩
      have h5 : ¬ tagOf (.e vb) = 5 := fun h => absurd (ht5.2 h) (by simpa using ‹(BitVec.setWidth 8 (x.x.img.us.getD st.regs.rax.toBitVec.toNat 0#32) == 5#8) = false›)
      rw [hF1, appOf_tag hvb h5]; rfl
    · rw [body_st hS]; exact hm
  have h5 : tagOf (.e vb) = 5 := ht5.1 ‹_›
  obtain ⟨f, a, rfl⟩ : ∃ f a, vb = .app f a := by
    cases vb <;> first | exact ⟨_, _, rfl⟩ | exact absurd h5 (by simp [tagOf])
  obtain ⟨hfb, -, -, -⟩ := ConLecheX86.F2.Prove.F9.PinsC.SC0.app_facts hrep.img.wf (ConLecheX86.Link.node?_of_viewE hvb)
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Prove.F11.WalkPureAux.kids hrep.img.wf hvb).1.1
  have hwf1 : x.x.img.us.getD (e + 1) 0#32 = BitVec.ofNat 32 f := hfl.1
  have hf32 : f < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hfb (Nat.le_trans (Nat.le_add_right _ 3) hb3)) hus32
  have hrf : (BitVec.setWidth 64 (x.x.img.us.getD (st.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hrb, hwf1, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32,
      Nat.mod_eq_of_lt (Nat.lt_trans hf32 (by decide))]
  rw [← body_st hS]
  exact f0_const hk htv hx ⟨hS.rsp, hS.df, hS.rbx, hS.rbp, hS.r12, hS.r13, hS.r14, hS.r15, hS.rdi, hS.r10⟩ hF1 hvb hvf hrf

end ConLecheX86.F2.Prove.Env.Tests
