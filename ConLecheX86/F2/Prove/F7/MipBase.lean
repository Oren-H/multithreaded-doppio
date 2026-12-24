-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.Env.Base
import X86WP.Heap.Store
import ConLecheX86.M3b.Runs
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.MajorIsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.MajorIsProof

/-! ## The model's run equations -/

section Model

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {m : Handle} {rulesF2 : List RecRuleH}

/-- `rulesNeverZeroH`'s answer, a pure read of the store's declaration numbers. -/
def nzOf (fe : EnvV) (st : Store) : List RecRuleH → Bool
  | [] => false
  | rl :: _ =>
    match fe.findV st rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match fe.findV st T with
      | some (.indInfo _ capsF2) => capsF2.neverZero
      | _ => false
    | _ => false

theorem rnz_eq (rulesF2 : List RecRuleH) (σ : RState) :
    rulesNeverZeroH fe rulesF2 σ = .ok (nzOf fe σ.store rulesF2, σ) := by
  cases rulesF2 with
  | nil => rfl
  | cons rl rs =>
    simp only [rulesNeverZeroH, ctorFamilyH, Red.findC, nzOf]
    cases h1 : fe.findV σ.store rl.ctor with
    | none => rm_simp [h1]
    | some c =>
      cases c with
      | ctorInfo cvF2 np nf T =>
        cases h2 : fe.findV σ.store T with
        | none => rm_simp [h1, h2]
        | some c22 => cases c22 <;> rm_simp [h1, h2]
      | _ => rm_simp [h1]

/-- The tail of `majorIsProofH` after `rulesNeverZeroH` answered `false`. -/
noncomputable def tlPW (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (m : Handle) : RM Bool := do
  let pw ← M3c.proofPWLHF2 fe m
  if M3c.notPWO pw then pure false
  else if M3c.isPWO pw then pure true
  else do
    let t ← asks (k.inferIO d m)
    isPropTypeHF2 fe e k d t

theorem mip_eq : majorIsProofHF2 fe e k d rulesF2 m =
    (do if ← rulesNeverZeroH fe rulesF2 then pure false else tlPW fe e k d m) := rfl

theorem mip_nz {σ : RState} (h : nzOf fe σ.store rulesF2 = true) :
    majorIsProofHF2 fe e k d rulesF2 m σ = .ok (false, σ) := by
  rw [mip_eq, ConLecheX86.Prove.F7.RM.bind_ok (rnz_eq rulesF2 σ), h]; rfl

theorem mip_z {σ : RState} (h : nzOf fe σ.store rulesF2 = false) :
    majorIsProofHF2 fe e k d rulesF2 m σ = tlPW fe e k d m σ := by
  rw [mip_eq, ConLecheX86.Prove.F7.RM.bind_ok (rnz_eq rulesF2 σ), h]; rfl

theorem tl_1 {σ σ1 : RState} {pw : Option PropWhen} (h : M3c.proofPWLHF2 fe m σ = .ok (pw, σ1))
    (hc : pwCode pw = 1) : tlPW fe e k d m σ = .ok (false, σ1) := by
  unfold tlPW
  rw [ConLecheX86.Prove.F7.RM.bind_ok h]
  cases pw with
  | none => simp [pwCode] at hc
  | some p =>
    cases hp : p.isProp
    · simp only [M3c.notPWO, hp]; rfl
    · simp [pwCode, hp] at hc

theorem tl_2 {σ σ1 : RState} {pw : Option PropWhen} (h : M3c.proofPWLHF2 fe m σ = .ok (pw, σ1))
    (hc : pwCode pw = 2) : tlPW fe e k d m σ = .ok (true, σ1) := by
  unfold tlPW
  rw [ConLecheX86.Prove.F7.RM.bind_ok h]
  cases pw with
  | none => simp [pwCode] at hc
  | some p =>
    cases hp : p.isProp
    · simp [pwCode, hp] at hc
    · simp only [M3c.notPWO, M3c.isPWO, hp]; rfl

theorem tl_0 {σ σ1 σ2 : RState} {pw : Option PropWhen} {t : Handle} (h : M3c.proofPWLHF2 fe m σ = .ok (pw, σ1))
    (hc : pwCode pw = 0) (hi : asks (k.inferIO d m) σ1 = .ok (t, σ2)) :
    tlPW fe e k d m σ = isPropTypeHF2 fe e k d t σ2 := by
  unfold tlPW
  rw [ConLecheX86.Prove.F7.RM.bind_ok h]
  cases pw with
  | none =>
    simp only [M3c.notPWO, M3c.isPWO]
    exact ConLecheX86.Prove.F7.RM.bind_ok hi
  | some p =>
    cases hp : p.isProp <;> simp [pwCode, hp] at hc

theorem pwCode_le (pw : Option PropWhen) : pwCode pw ≤ 2 := by
  cases pw with
  | none => simp [pwCode]
  | some p => cases hp : p.isProp <;> simp [pwCode, hp]

end Model

/-! ## Small facts of the machine side -/

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; lia

theorem sub24_toNat {r : BitVec 64} (h : 24 ≤ r.toNat) : (r - 24#64).toNat = r.toNat - 24 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A load the proof states itself, given to the stepper as an assumption (the memory assertion as in the goal). -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

theorem t_of_s {s t : BitVec 64} (h : s = t - 24#64) : t = s + 24#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## Reading a CREC's words -/

/-- A narrow read inside a word: the field `fld`. -/
theorem sw_fld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, fld, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

theorem fld_lt (v : BitVec 64) (k n : Nat) : fld v k n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem rd_fld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w (BitVec.ofNat w.bits (fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [sw_fld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

theorem rd_fld0 {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length) (hw : w.bytes ≤ 8) :
    MemRd (Satisfies P) r w (BitVec.ofNat w.bits (fld (ws.getD o 0#64) 0 w.bits)) := by
  have hm := rd_fld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by lia) (by lia)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

/-- The access check of such a load. -/
theorem rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  lia

theorem rdok_fld0 [XHost] {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := rdok_fld (c := 0) hw hr (by omega) hN
  simpa using this

theorem ofNat_eq_lit {n v c : Nat} (h : BitVec.ofNat n v = BitVec.ofNat n c) (hv : v < 2 ^ n) (hc : c < 2 ^ n) :
    v = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc] at this
  exact this

theorem ofNat_ne_lit {n v c : Nat} (h : (BitVec.ofNat n v == BitVec.ofNat n c) = false) (hv : v < 2 ^ n)
    (hc : c < 2 ^ n) : v ≠ c := by
  intro he
  subst he
  simp at h

theorem any_here {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

theorem any_skip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact any_here

theorem any_last {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

theorem any_chain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact any_here

theorem crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ (0 < base.toNat ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64) ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, ⟨hr.eb_geom.1, by have := hr.eb_geom.2; lia⟩, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, ⟨hr.rb_geom.1, by have := hr.rb_geom.2; lia⟩, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)

/-- The environment's cells inside the knot's cells. -/
theorem kcells_env [XHost] (W : KView) {S B : BitVec 64} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {P F A : SepProp}
    (hP : P ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ∗ F) (hE : EnvCells S x.env ⊢ A ∗ anyHeap) :
    P ⊢ A ∗ anyHeap := by
  have h0 : KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ⊢ EnvCells S x.env ∗ anyHeap := by
    show StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ EnvCells S x.env ∗ _ ∗ _ ⊢ _
    exact any_skip (any_skip any_here)
  exact any_chain (any_chain (SepProp.entails_trans hP any_here) h0) hE

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

abbrev majorIsProofCN (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) := majorIsProofC W K n

/-- Its outcomes are those of `rmC` (`rmCX.outcome_eq`). -/
abbrev mipR (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := MIP.regs, res := resB } (fun x fe e => majorIsProofHF2 fe e (K fe n e) x.d x.rules x.m) n

theorem out_eq (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) (R : SepProp) (ra : Int64) (t : MachineData) :
    (majorIsProofCN W K n).Outcome 0 x R ra t = (mipR W K n).Outcome 0 x R ra t := rfl

inductive Cut where
  | entry
  /-- the fast tests' head: `S_FUEL` after the two lookups -/
  | fast (φc : Nat)

/-- The return cell, the two pushed words and the pad below them (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8

/-- The same frame relative to the stack pointer `b` (`b = t.rsp - 24`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion b 8

omit [XHost] in
theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 24#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 24#64 - 8#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 24#64 - 24#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCells, FrameS, hb, e1, e2, e3]

/-- What holds at `major_is_proof__fast` besides the memory: the frame pushed, `rbx = m`, `rbp = d`, the state
and the image those of the call, `S_FUEL = φc` not risen, and `rulesNeverZeroH` answered `false`. -/
def FastPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) (t : MachineData) (φc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = x.a.m ∧ s.regs.rbp.toBitVec.toNat = x.a.d ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ ∧ LiveE x.σ.store x.a.m ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧
  φc ≤ x.φ ∧ nzOf x.fe x.σ.store x.a.rules = false

/-- The part of `FastPre` that is about the entry `t` alone. -/
def Com (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ ∧ LiveE x.σ.store x.a.m ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x

theorem fast_pre {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP} {t s : MachineData} {φc : Nat}
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64) (hdf : s.df = false) (hkept : Kept t s)
    (h12 : s.regs.r12 = t.regs.r12) (h13 : s.regs.r13 = t.regs.r13) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hbx : s.regs.rbx.toBitVec.toNat = x.a.m)
    (hbp : s.regs.rbp.toBitVec.toNat = x.a.d) (hc : Com W n x t) (hφ : φc ≤ x.φ)
    (hnz : nzOf x.fe x.σ.store x.a.rules = false) : FastPre W n x t φc s := by
  obtain ⟨c12, c22, c23, c24, c25, c26, c27, c28, c29, c10, c11⟩ := hc
  exact ⟨hrsp, hdf, hkept, h12, h13, h14, h15, hbx, hbp, c12, c22, c23, c24, c25, c26, c27, c28, c29, c10, c11, hφ, hnz⟩

def cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "major_is_proof" | .fast _ => "major_is_proof__fast"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (majorIsProofCN W K n).args x s ∧
        (majorIsProofCN W K n).acc x s
    | .fast φc => FastPre W n x t φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .fast φc => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 1
    | .fast _ => fun _ => 0

omit [XHost] in
theorem ret_mem {m : DataMem} {b lo ra v1 v2 : BitVec 64} {A B C R : SepProp}
    (h24 : lo.toNat + 24 ≤ (b + 24#64).toNat)
    (hm : m ⊨ ((b + 24#64) ↦₆₄ ra) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗ memRegion b 8 ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 24#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 24#64).toNat - lo.toNat)) ∗ R) := by
  rw [ConLecheX86.Prove.F7.frame3 h24]
  have e1 : b + 24#64 - 24#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 24#64 - 8#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- **A return of `major_is_proof`** (`major_is_proof__out`): the two saved words, the pad and the return cell
given back to the stack area (`b` the function's stack pointer, `t.rsp = b + 24`). -/
theorem mip_ret {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b : BitVec 64} (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 24#64) (hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : majorIsProofHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.rules x.a.m x.σ = .ok (v, σ') ∧ resB v σ' st.noMem ∧
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion b 8 ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (majorIsProofCN W K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  rw [out_eq]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres ?_
  rw [hb]
  exact ret_mem (by rw [← hb]; unfold cStackSlack at hlo1; lia) (SepProp.Satisfies.mono hP hm)

end Region

end ConLecheX86.F2.Prove.F7.MajorIsProof
