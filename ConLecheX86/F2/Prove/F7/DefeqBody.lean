import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.Prove.F7.ProofIrrel
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.Infer.Darg

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.DefeqBody
open_if_ns ConLecheX86.Prove

/-! ## The model's tails (`defeqBodyGHF2` cut at the text's blocks) and their runs -/

section Model

variable (e : Bool) (k : KnotH) (fe : EnvV) (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH)
  (d : Nat) (a b : Handle)

/-- After a constructor target `c` found on `b`: `whnf a`, then `c` against its head. -/
noncomputable def hitA (c : Handle) : RM Bool := do
  let w ← k.whnf d a
  match ← ctorHeadAgainstH fe c w with
  | some true => M3c.defeqLazyGHF2 e k fe PI LDS d w b
  | some false => pure false
  | none => M3c.defeqLazyGHF2 e k fe PI LDS d a b

/-- After a constructor target `c` found on `a`: `whnf b`, then `c` against its head. -/
noncomputable def hitB (c : Handle) : RM Bool := do
  let w ← k.whnf d b
  match ← ctorHeadAgainstH fe c w with
  | some true => M3c.defeqLazyGHF2 e k fe PI LDS d a w
  | some false => pure false
  | none => M3c.defeqLazyGHF2 e k fe PI LDS d a b

/-- The body from the second shortcut on (`defeq_body__second`). -/
noncomputable def secT : RM Bool := do
  match ← ctorTargetForH fe e b a with
  | some c => hitB e k fe PI LDS d a b c
  | none => M3c.defeqLazyGHF2 e k fe PI LDS d a b

noncomputable def t2T : RM Bool := do
  match ← ctorTargetH fe a with
  | some c => hitB e k fe PI LDS d a b c
  | none => M3c.defeqLazyGHF2 e k fe PI LDS d a b

noncomputable def t1T : RM Bool := do
  match ← ctorTargetH fe b with
  | some c => hitA e k fe PI LDS d a b c
  | none => secT e k fe PI LDS d a b

variable {e k fe PI LDS d a b}

theorem RM.bind_congr {α β : Type} {m m' : RM α} {f : α → RM β} {σ : RState} (h : m σ = m' σ) :
    (m >>= f) σ = (m' >>= f) σ := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = (do let p ← m' σ; f p.1 p.2)
  rw [h]

theorem ctf_run (σ : RState) (o x : Handle) :
    ctorTargetForH fe e o x σ = (if e || !σ.store.hasFV o then ctorTargetH fe x else pure none) σ := rfl

theorem body_ne (hab : a ≠ b) : M3c.defeqBodyGHF2 e k fe PI LDS d a b = (do
    match ← ctorTargetForH fe e a b with
    | some c => hitA e k fe PI LDS d a b c
    | none => secT e k fe PI LDS d a b) := by
  have h : (a == b) = false := by simpa using hab
  simp only [M3c.defeqBodyGHF2, h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem body_refl (hab : a = b) (σ : RState) : M3c.defeqBodyGHF2 e k fe PI LDS d a b σ = .ok (true, σ) := by
  subst hab
  simp only [M3c.defeqBodyGHF2, beq_self_eq_true, ↓reduceIte]
  rfl

theorem body_t1 {σ : RState} (hab : a ≠ b) (hc : (e || !σ.store.hasFV a) = true) :
    M3c.defeqBodyGHF2 e k fe PI LDS d a b σ = t1T e k fe PI LDS d a b σ := by
  rw [body_ne hab]
  have h1 : ctorTargetForH fe e a b σ = ctorTargetH fe b σ := by
    rw [ctf_run, hc]; rfl
  rw [RM.bind_congr h1]
  rfl

theorem body_sec {σ : RState} (hab : a ≠ b) (he : e = false) (hf : σ.store.hasFV a = true) :
    M3c.defeqBodyGHF2 e k fe PI LDS d a b σ = secT e k fe PI LDS d a b σ := by
  rw [body_ne hab]
  have h1 : ctorTargetForH fe e a b σ = .ok (none, σ) := by
    rw [ctf_run, he, hf]; rfl
  rw [RM.bind_ok h1]

theorem t1_none {σ σ1 : RState} (h : ctorTargetH fe b σ = .ok (none, σ1)) :
    t1T e k fe PI LDS d a b σ = secT e k fe PI LDS d a b σ1 := by
  unfold t1T; rw [RM.bind_ok h]

theorem t1_some {σ σ1 : RState} {c : Handle} (h : ctorTargetH fe b σ = .ok (some c, σ1)) :
    t1T e k fe PI LDS d a b σ = hitA e k fe PI LDS d a b c σ1 := by
  unfold t1T; rw [RM.bind_ok h]

theorem t2_none {σ σ1 : RState} (h : ctorTargetH fe a σ = .ok (none, σ1)) :
    t2T e k fe PI LDS d a b σ = M3c.defeqLazyGHF2 e k fe PI LDS d a b σ1 := by
  unfold t2T; rw [RM.bind_ok h]

theorem t2_some {σ σ1 : RState} {c : Handle} (h : ctorTargetH fe a σ = .ok (some c, σ1)) :
    t2T e k fe PI LDS d a b σ = hitB e k fe PI LDS d a b c σ1 := by
  unfold t2T; rw [RM.bind_ok h]

theorem sec_t2 {σ : RState} (hc : (e || !σ.store.hasFV b) = true) :
    secT e k fe PI LDS d a b σ = t2T e k fe PI LDS d a b σ := by
  unfold secT
  have h1 : ctorTargetForH fe e b a σ = ctorTargetH fe a σ := by
    rw [ctf_run, hc]; rfl
  rw [RM.bind_congr h1]
  rfl

theorem sec_lazy {σ : RState} (he : e = false) (hf : σ.store.hasFV b = true) :
    secT e k fe PI LDS d a b σ = M3c.defeqLazyGHF2 e k fe PI LDS d a b σ := by
  unfold secT
  have h1 : ctorTargetForH fe e b a σ = .ok (none, σ) := by
    rw [ctf_run, he, hf]; rfl
  rw [RM.bind_ok h1]

section Hit
variable {σ σ1 σ2 : RState} {c w : Handle}

theorem hitA_true (h1 : k.whnf d a σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some true, σ2)) :
    hitA e k fe PI LDS d a b c σ = M3c.defeqLazyGHF2 e k fe PI LDS d w b σ2 := by
  unfold hitA; rw [RM.bind_ok h1, RM.bind_ok h2]

theorem hitA_false (h1 : k.whnf d a σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some false, σ2)) :
    hitA e k fe PI LDS d a b c σ = .ok (false, σ2) := by
  unfold hitA; rw [RM.bind_ok h1, RM.bind_ok h2]; rfl

theorem hitA_none (h1 : k.whnf d a σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (none, σ2)) :
    hitA e k fe PI LDS d a b c σ = M3c.defeqLazyGHF2 e k fe PI LDS d a b σ2 := by
  unfold hitA; rw [RM.bind_ok h1, RM.bind_ok h2]

theorem hitB_true (h1 : k.whnf d b σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some true, σ2)) :
    hitB e k fe PI LDS d a b c σ = M3c.defeqLazyGHF2 e k fe PI LDS d a w σ2 := by
  unfold hitB; rw [RM.bind_ok h1, RM.bind_ok h2]

theorem hitB_false (h1 : k.whnf d b σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some false, σ2)) :
    hitB e k fe PI LDS d a b c σ = .ok (false, σ2) := by
  unfold hitB; rw [RM.bind_ok h1, RM.bind_ok h2]; rfl

theorem hitB_none (h1 : k.whnf d b σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (none, σ2)) :
    hitB e k fe PI LDS d a b c σ = M3c.defeqLazyGHF2 e k fe PI LDS d a b σ2 := by
  unfold hitB; rw [RM.bind_ok h1, RM.bind_ok h2]

end Hit

end Model

/-! ## Facts of the machine side -/

theorem hasFV_bit2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st.hasFV h = (us.getD h 0#32).toNat.testBit 8 := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have h1 : (fld (hdrAt us h) 8 1 = 1) = (ent.hdr.fv = true) := (har.node h ent he).1.fv
  have h2 : st.hasFV h = ent.hdr.fv := by
    show ((st.nodes[h]?.map Entry.hdr).getD {}).fv = _
    rw [he]; rfl
  have e : fld (hdrAt us h) 8 1 = (us.getD h 0#32).toNat / 2 ^ 8 % 2 := by
    have hl := (us.getD h 0#32).isLt
    show (BitVec.setWidth 64 (us.getD h 0#32)).toNat / 2 ^ 8 % 2 ^ 1 = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (us.getD h 0#32).toNat < 2 ^ 64 by omega)]
  rw [e] at h1
  rw [h2, Nat.testBit_eq_decide_div_mod_eq]
  cases hb : ent.hdr.fv
  · rw [hb] at h1
    have : ¬ ((us.getD h 0#32).toNat / 2 ^ 8 % 2 = 1) := by rw [h1]; simp
    exact (decide_eq_false this).symm
  · rw [hb] at h1
    have : (us.getD h 0#32).toNat / 2 ^ 8 % 2 = 1 := by rw [h1]
    exact (decide_eq_true this).symm

/-- The text's F_FVAR test on one header unit (`testl $256, 0(%r15,%rbx,4)`). -/
theorem fv_test2 (w : BitVec 32) : ((w &&& 256#32) == 0#32) = !w.toNat.testBit 8 := by
  have h256 : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  rw [h256, BitVec.and_twoPow, ← BitVec.testBit_toNat]
  cases w.toNat.testBit 8 <;> decide

theorem tower_ne {e : Bool} (h : (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) == 0#8) = false) : e = true := by
  cases e
  · exact absurd h (by decide)
  · rfl

theorem tower_eq {e : Bool} (h : BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) = 0#8) : e = false := by
  cases e
  · rfl
  · exact absurd h (by decide)

/-- `defeq_ctor_target`'s answer 0: none. -/
theorem on_none {v : Option Handle} {σ : RState} {s : MachineData} (h : resON v σ s)
    (h0 : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32) : v = none := by
  cases v with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨hc, hc0, hc32⟩ := h
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_setWidth, hc] at this
    simp only [handle_eq] at hc0 hc32 this
    rw [Nat.mod_eq_of_lt hc32] at this
    simp at this; omega

/-- `defeq_ctor_target`'s answer not 0: a constructor name `c`, below `2^32`. -/
theorem on_some {v : Option Handle} {σ : RState} {s : MachineData} (h : resON v σ s)
    (h0 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false) :
    ∃ c, v = some c ∧ s.regs.rax.toBitVec.toNat = c ∧ c < 2 ^ 32 := by
  cases v with
  | none =>
    exfalso
    have e : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa [resON] using h)
    rw [e] at h0; simp at h0
  | some c => exact ⟨c, rfl, h.1, h.2.2⟩

/-- `defeq_ctor_against`'s answer 2 (`cmpl $2, %eax`): none. -/
theorem ob_none {v : Option Bool} {r : BitVec 64} (h : r.toNat = obCode v) (h2 : BitVec.setWidth 32 r = 2#32) :
    v = none := by
  cases v with
  | none => rfl
  | some b =>
    exfalso
    have := congrArg BitVec.toNat h2
    rw [BitVec.toNat_setWidth, h] at this
    cases b <;> simp [obCode] at this

/-- The 32-bit identity test on two handles below `2^32`: equal. -/
theorem eq32 {r1 r2 : BitVec 64} {a b : Nat} (h1 : r1.toNat = a) (h2 : r2.toNat = b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (h : BitVec.setWidth 32 r1 = BitVec.setWidth 32 r2) : a = b := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1, h2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

/-- The 32-bit identity test on two handles: not equal. -/
theorem ne32 {r1 r2 : BitVec 64} {a b : Nat} (h1 : r1.toNat = a) (h2 : r2.toNat = b)
    (h : (BitVec.setWidth 32 r1 == BitVec.setWidth 32 r2) = false) : a ≠ b := by
  rintro rfl
  have e : BitVec.setWidth 32 r1 = BitVec.setWidth 32 r2 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1, h2]
  simp [e] at h

/-- The F_FVAR test found the bit set: `hasFV`. -/
theorem fv_true2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v)
    (ht : ((us.getD h 0#32 &&& 256#32) == 0#32) = false) : st.hasFV h = true := by
  rw [fv_test2] at ht
  rw [hasFV_bit2 har hv]
  simpa using ht

/-- The F_FVAR test found the bit clear: not `hasFV`. -/
theorem fv_false2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v)
    (ht : (us.getD h 0#32 &&& 256#32) = 0#32) : st.hasFV h = false := by
  have ht' : ((us.getD h 0#32 &&& 256#32) == 0#32) = true := by rw [ht]; rfl
  rw [fv_test2] at ht'
  rw [hasFV_bit2 har hv]
  simpa using ht'

theorem sub40_add (r : BitVec 64) : r - 40#64 + 40#64 = r ∧ r - 40#64 + 32#64 = r - 8#64 ∧
    r - 40#64 + 24#64 = r - 16#64 ∧ r - 40#64 + 16#64 = r - 24#64 ∧ r - 40#64 + 8#64 = r - 32#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem add40_lits (c : BitVec 64) : c + 40#64 - 8#64 = c + 32#64 ∧ c + 40#64 - 16#64 = c + 24#64 ∧
    c + 40#64 - 24#64 = c + 16#64 ∧ c + 40#64 - 32#64 = c + 8#64 ∧ c + 40#64 - 40#64 = c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
  (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)

/-! ## The cuts -/

/-- The cuts: the entry, and the four blocks of the frame that two paths reach. -/
inductive Cut (V : KView) where
  | entry
  /-- `defeq_body__full`: `a ≠ b`, before the stack guard and the frame -/
  | full
  | t1
  | second (x' : KImg V) (σ' : RState) (φ' : Nat)
  | t2 (x' : KImg V) (σ' : RState) (φ' : Nat)
  | lazy (x' : KImg V) (σ' : RState) (φ' : Nat) (a' b' : Handle)

/-- What holds at a cut inside the frame (`rsp` = `c`, 40 below the entry's): the registers (`rbx`, `rbp` the pair
`a'`, `b'`, `r12` the depth), the image `x'` standing for the model state `σ'` reached, the fuel `φ'`, the body's run
from the call's state equal to the tail `T` from `σ'`, the stack facts. -/
def MidPre (n : Nat) (x : KArgs V HHD) (t : MachineData) (x' : KImg V) (σ' : RState) (φ' : Nat) (a' b' : Handle)
    (T : RM Bool) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  s.regs.rbx.toBitVec.toNat = a' ∧ s.regs.rbp.toBitVec.toNat = b' ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧
  KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  LiveE σ'.store a' ∧ LiveE σ'.store b' ∧
  M3c.defeqBodyGHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a
    x.a.b x.σ = T σ' ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧
  RdOK s.regs.rsp.toBitVec 48 ∧ WrOK s.regs.rsp.toBitVec 48

/-- The memory at a cut inside the frame (`rsp` = `c`): the return cell, the four saved words, the pad, the reduction
state's cells at `x'` with the fuel `φ'`, the stack area below `c`, the caller's frame. -/
def MidMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (φ' : Nat)
    (c : BitVec 64) : SepProp :=
  ((c + 40#64) ↦₆₄ ra.toBitVec) ∗ ((c + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((c + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((c + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((c + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion c 8 ∗
    (KCells V x.S x.B x' ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ') ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat))) ∗ memRegion x.lo (c.toNat - x.lo.toNat) ∗ R

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "defeq_body"
    | .full => "defeq_body__full"
    | .t1 => "defeq_body__t1"
    | .second .. => "defeq_body__second"
    | .t2 .. => "defeq_body__t2"
    | .lazy .. => "defeq_body__lazy"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        (armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).args x s ∧
        (armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).acc x s
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        (armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).args x s ∧
        (armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).acc x s ∧
        x.a.a ≠ x.a.b
    | .t1 => MidPre V K PI LDS n x t x.x x.σ x.φ x.a.a x.a.b
        (t1T x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b)
    | .second x' σ' φ' => MidPre V K PI LDS n x t x' σ' φ' x.a.a x.a.b
        (secT x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b)
    | .t2 x' σ' φ' => MidPre V K PI LDS n x t x' σ' φ' x.a.a x.a.b
        (t2T x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b)
    | .lazy x' σ' φ' a' b' => MidPre V K PI LDS n x t x' σ' φ' a' b'
        (M3c.defeqLazyGHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d a' b')
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .full => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .t1 => fun s => SepProp.Satisfies (MidMem V x R ra t x.x x.φ s.regs.rsp.toBitVec)
    | .second x' _ φ' => fun s => SepProp.Satisfies (MidMem V x R ra t x' φ' s.regs.rsp.toBitVec)
    | .t2 x' _ φ' => fun s => SepProp.Satisfies (MidMem V x R ra t x' φ' s.regs.rsp.toBitVec)
    | .lazy x' _ φ' _ _ => fun s => SepProp.Satisfies (MidMem V x R ra t x' φ' s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 5
    | .full => fun _ => 4
    | .t1 => fun _ => 3
    | .second .. => fun _ => 2
    | .t2 .. => fun _ => 1
    | .lazy .. => fun _ => 0

/-- **The return through the frame** from a cut inside it (`rsp` = `c`): the four saved words and the pad given
back to the stack area. -/
theorem mid_ret {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {c : BitVec 64}
    (v : Bool) (σ'' : RState) (x'' : KImg V) (φ'' : Nat)
    (hc : c + 40#64 = t.regs.rsp.toBitVec) (hcn : c.toNat + 40 = t.regs.rsp.toBitVec.toNat)
    (h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = c + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : M3c.defeqBodyGHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d
      x.a.a x.a.b x.σ = .ok (v, σ''))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x'' σ'') (hgeo : KGeom V x.x x'') (hext : x.σ.store.Ext σ''.store) (hφ : φ'' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ''.store x.x.img x''.img)
    (hm : st.dmem ⊨ MidMem V x R ra t x'' φ'' c) :
    (armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ'' x'' φ'' (by rw [hrsp, ← hc]; bv_omega) hdf hsaved hkept
    ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hc, ProofIrrel.frame5 (by rw [hc]; exact h40)]
  obtain ⟨e8, e16, e24, e32, e40⟩ := add40_lits c
  rw [e8, e16, e24, e32, e40]
  simp only [MidMem] at hm
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  xsep hm'

set_option maxHeartbeats 4000000 in
theorem r_lazy {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hlz : (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (σ' : RState) (φ' : Nat)
    (a' b' : Handle) :
    (cuts V K PI LDS n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t)
      (.lazy x' σ' φ' a' b') := by
  xenter hk
  obtain ⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb, hM,
    hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩ := hpre
  simp only [MidMem]
  have ha32 : a' < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b' < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  xrun hk
  xcallK hlz with (ConLecheX86.F2.Prove.F7.KArgs.next V x x' σ' φ' (⟨a', b', x.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, zx32 hbp hb32, h12, hla, hlb⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφn
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk; omega
  case hacc => exact hacc'
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hr1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
  xrun hk
  xend
  refine mid_ret V K PI LDS v1 σ1 x1 φ1 hrsp hcn (by unfold cStackSlack at hslk; omega) (by first | rfl | bv_omega)
    (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept (hM.trans hm1) hr1 hrep1 (hG.trans hgeo1)
    (hX.trans hext1) (Nat.le_trans hφ1 hΦ) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk) ?_
  simp only [MidMem]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_second {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (σ' : RState) (φ' : Nat) :
    (cuts V K PI LDS n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t)
      (.second x' σ' φ') := by
  xenter hk
  obtain ⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb, hM,
    hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩ := hpre
  have hacc' := hacc.of_geom hG
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc'.1.2.1
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨nvb, hnvb⟩ := Option.isSome_iff_exists.mp hlb
  have hwb := viewE_span hrep.1 hnvb
  simp only [handle_eq] at hwb hb32
  simp only [MidMem, KCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i htw
    have he := tower_ne htw
    xcut (.t2 x' σ' φ')
    · exact ⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb,
        hM.trans (sec_t2 (by rw [he]; rfl)), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem, KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i htw _ htf
    have he := tower_eq htw
    rw [hbp] at htf
    have hf := fv_true2 hrep.1.arena hnvb htf
    xcut (.lazy x' σ' φ' x.a.a x.a.b)
    · exact ⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb,
        hM.trans (sec_lazy he hf), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem, KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i htw _ htf
    have he := tower_eq htw
    rw [hbp] at htf
    have hf := fv_false2 hrep.1.arena hnvb htf
    xcut (.t2 x' σ' φ')
    · exact ⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb,
        hM.trans (sec_t2 (by rw [he, hf]; rfl)), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem, KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_t1 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    {nt na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (ctorTargetK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K PI LDS n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) .t1 := by
  xenter hk
  obtain ⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, -, -, -, -, hφn, hφt, hla, hlb, hM,
    hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩ := hpre
  simp only [MidMem]
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  xrun hk
  xcallK hct with (ConLecheX86.F2.Prove.F7.KArgs.next V x x.x x.σ x.φ (x.a.b : Handle)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbp hb32, hlb⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + nt + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk hnt; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s1 oc σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hct1 : ctorTargetH x.fe x.a.b x.σ = .ok (oc, σ1) := hm1
  have hG1 : KGeom V x.x x1 := hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hext1
  have hX1_pk := hext1_pk
  have hΦ1 : φ1 ≤ x.φ := hφ1
  xrun hk
  ·
    rename_i hz
    have hv1 := on_none (σ := σ1) hres1 hz
    subst hv1
    xcut (.second x1 σ1 φ1)
    · exact ⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, h12, hrep1, hG1, hX1, hΦ1, hX1_pk,
        hφn, hφt, hla.ext hX1, hlb.ext hX1, hM.trans (t1_none hct1), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem]
      xsep hm
  rename_i hz
  obtain ⟨c, rfl, hc1, hc32⟩ := on_some (σ := σ1) hres1 hz
  xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨x.a.a, x.a.d⟩ : HD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, h12, hla.ext hX1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΦ1 hφn
  case htop => exact Nat.le_trans hΦ1 hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk; omega
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hw2 : (K x.fe n x.e).whnf x.a.d x.a.a σ1 = .ok (w, σ2) := hm2
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  have hrw : s2.regs.rax.toBitVec.toNat = w := hres2.1
  have hlw : LiveE σ2.store w := hres2.2
  have hw32 : w < 2 ^ 32 := hlw.lt32 hrep2.1.wf
  xrun hk
  xcallK hca with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨c, w⟩ : CW)) (frame := F3)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    first
      | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw, hc32⟩
      | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hΦ2 hφt
  case htop => exact Nat.le_trans hΦ2 hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk hna; omega
  case hacc => exact hacc.of_geom hG2
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s3 ob σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hca3 : ctorHeadAgainstH x.fe c w σ2 = .ok (ob, σ3) := hm3
  have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
  have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
  have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
  have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
  have hr3 : s3.regs.rax.toBitVec.toNat = obCode ob := hres3
  xrun hk
  ·
    rename_i h2
    have hv := ob_none hr3 h2
    subst hv
    xcut (.lazy x3 σ3 φ3 x.a.a x.a.b)
    · exact ⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, h12, hrep3, hG3, hX3, hΦ3, hX3_pk,
        hφn, hφt, hla.ext hX3, hlb.ext hX3, hM.trans ((t1_some hct1).trans (hitA_none hw2 hca3)), hlim, hcn, hslk,
        hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem]
      xsep hm
  ·
    rename_i h2 _ h0
    obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
    have hbb := resB_true hrb h0
    subst hbb
    xcut (.lazy x3 σ3 φ3 w x.a.b)
    · exact ⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, zx32 hrw hw32, hbp, h12, hrep3, hG3,
        hX3, hΦ3, hX3_pk, hφn, hφt, hlw.ext hext3, hlb.ext hX3, hM.trans ((t1_some hct1).trans (hitA_true hw2 hca3)), hlim,
        hcn, hslk, hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem]
      xsep hm
  ·
    rename_i h2 _ h0
    obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
    have hbb := resB_false hrb h0
    subst hbb
    xend
    refine mid_ret V K PI LDS false σ3 x3 φ3 hrsp hcn (by unfold cStackSlack at hslk; omega) (by first | rfl | bv_omega)
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept
      (hM.trans ((t1_some hct1).trans (hitA_false hw2 hca3))) hrb hrep3 hG3 hX3 hΦ3 hX3_pk ?_
    simp only [MidMem]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_t2 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    {nt na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (ctorTargetK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (σ' : RState) (φ' : Nat) :
    (cuts V K PI LDS n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t)
      (.t2 x' σ' φ') := by
  xenter hk
  obtain ⟨hrsp, hs14, hs15, hdf, hkept, h14, h15, hbx, hbp, h12, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb, hM,
    hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩ := hpre
  simp only [MidMem]
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  xrun hk
  xcallK hct with (ConLecheX86.F2.Prove.F7.KArgs.next V x x' σ' φ' (x.a.a : Handle)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, hla⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφt
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + nt + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk hnt; omega
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s1 oc σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hct1 : ctorTargetH x.fe x.a.a σ' = .ok (oc, σ1) := hm1
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk)
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hΦ
  xrun hk
  ·
    rename_i hz
    have hv1 := on_none (σ := σ1) hres1 hz
    subst hv1
    xcut (.lazy x1 σ1 φ1 x.a.a x.a.b)
    · exact ⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, h12, hrep1, hG1, hX1, hΦ1, hX1_pk,
        hφn, hφt, hla.ext hext1, hlb.ext hext1, hM.trans (t2_none hct1), hlim, hcn, hslk, hal, hacc, harea, hsr,
        hsw⟩
    · simp only [MidMem]
      xsep hm
  rename_i hz
  obtain ⟨c, rfl, hc1, hc32⟩ := on_some (σ := σ1) hres1 hz
  xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨x.a.b, x.a.d⟩ : HD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbp hb32, h12, hlb.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΦ1 hφn
  case htop => exact Nat.le_trans hΦ1 hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk; omega
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hw2 : (K x.fe n x.e).whnf x.a.d x.a.b σ1 = .ok (w, σ2) := hm2
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  have hrw : s2.regs.rax.toBitVec.toNat = w := hres2.1
  have hlw : LiveE σ2.store w := hres2.2
  have hw32 : w < 2 ^ 32 := hlw.lt32 hrep2.1.wf
  xrun hk
  xcallK hca with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨c, w⟩ : CW)) (frame := F3)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    first
      | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw, hc32⟩
      | exact ⟨zx32 hc1 hc32, zx32 hrw hw32, hlw⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hΦ2 hφt
  case htop => exact Nat.le_trans hΦ2 hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslk hna; omega
  case hacc => exact hacc.of_geom hG2
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a'' s'' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hs14 hs15 hkept (by xanyR hm')))
  case hret =>
  intro s3 ob σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hca3 : ctorHeadAgainstH x.fe c w σ2 = .ok (ob, σ3) := hm3
  have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
  have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
  have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
  have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
  have hr3 : s3.regs.rax.toBitVec.toNat = obCode ob := hres3
  have hX3' : σ1.store.Ext σ3.store := Store.Ext.trans hext2 hext3
  have hX3'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)
  xrun hk
  ·
    rename_i h2
    have hv := ob_none hr3 h2
    subst hv
    xcut (.lazy x3 σ3 φ3 x.a.a x.a.b)
    · exact ⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, h12, hrep3, hG3, hX3, hΦ3, hX3_pk,
        hφn, hφt, (hla.ext hext1).ext hX3', (hlb.ext hext1).ext hX3', hM.trans ((t2_some hct1).trans
          (hitB_none hw2 hca3)), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem]
      xsep hm
  ·
    rename_i h2 _ h0
    obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
    have hbb := resB_true hrb h0
    subst hbb
    xcut (.lazy x3 σ3 φ3 x.a.a w)
    · exact ⟨hrsp, hs14, hs15, by first | rfl | exact hdf, hkept, h14, h15, hbx, zx32 hrw hw32, h12, hrep3, hG3,
        hX3, hΦ3, hX3_pk, hφn, hφt, (hla.ext hext1).ext hX3', hlw.ext hext3, hM.trans ((t2_some hct1).trans
          (hitB_true hw2 hca3)), hlim, hcn, hslk, hal, hacc, harea, hsr, hsw⟩
    · simp only [MidMem]
      xsep hm
  ·
    rename_i h2 _ h0
    obtain ⟨bb, rfl, hrb⟩ := ProofIrrel.rax_ob hr3 h2
    have hbb := resB_false hrb h0
    subst hbb
    xend
    refine mid_ret V K PI LDS false σ3 x3 φ3 hrsp hcn (by unfold cStackSlack at hslk; omega) (by first | rfl | bv_omega)
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept
      (hM.trans ((t2_some hct1).trans (hitB_false hw2 hca3))) hrb hrep3 hG3 hX3 hΦ3 hX3_pk ?_
    simp only [MidMem]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_body`**: the identity, then the three tests before the guard and the frame (`S_EAGER`, the
`hasFvar` bit of `a`'s and of `b`'s header unit). When the tower is plain and both sides have a free variable the
code jumps to `defeq_lazy` at the body's own entry state, and `defeq_lazy`'s contract gives the body's outcome
(`body_sec`, `sec_lazy`); every other case goes to `defeq_body__full`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hlz : (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K PI LDS n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t)
      .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0⟩ := hpre
  have hargs0 := hargs
  have hacc1 := hacc0
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc0
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hB : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := RdOK.of_wr hB
  obtain ⟨nva, hnva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨nvb, hnvb⟩ := Option.isSome_iff_exists.mp hlb
  have hwa := viewE_span hrep.1 hnva
  have hwb := viewE_span hrep.1 hnvb
  simp only [handle_eq] at hwa hwb ha32 hb32
  simp only [KCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hne htw
    have hab : x.a.a ≠ x.a.b := ne32 hdi hsi hne
    xcut .full
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs0, hacc1, hab⟩
    · simp only [KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i hne htw _ hta
    have hab : x.a.a ≠ x.a.b := ne32 hdi hsi hne
    xcut .full
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs0, hacc1, hab⟩
    · simp only [KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i hne htw _ hta _ htb
    have hab : x.a.a ≠ x.a.b := ne32 hdi hsi hne
    have he := tower_eq htw
    rw [hdi] at hta
    rw [hsi] at htb
    have hfa := fv_true2 hrep.1.arena hnva hta
    have hfb := fv_true2 hrep.1.arena hnvb htb
    refine ConLecheX86.F2.Prove.F7.Infer.Darg.tail_exit V hlz x x.a (fun st h => Or.inl h) ?_ hsp hsaved hkept
      hdf hal hargs0 hacc1 ?_ rfl rfl rfl
    · intro mm hmm
      simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15]
      xsep hmm
    · show M3c.defeqLazyGHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d
          x.a.a x.a.b x.σ = M3c.defeqBodyGHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe)
          (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b x.σ
      rw [body_sec hab he hfa, sec_lazy he hfb]
  ·
    rename_i hne htw _ hta _ htb
    have hab : x.a.a ≠ x.a.b := ne32 hdi hsi hne
    xcut .full
    · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs0, hacc1, hab⟩
    · simp only [KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i heq
    have hab : x.a.a = x.a.b := eq32 hdi hsi ha32 hb32 heq
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true x.σ x.x x.φ (by rw [hsp]) (by first | rfl | exact hdf) hsaved hkept
      ⟨body_refl hab x.σ, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    rw [h14, h15] at hm
    rw [← hsp]
    show m ⊨ _
    simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
    have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
    xsep hm'
  · show RdOK s.regs.rsp.toBitVec 8
    simpa using (harea.guard (slack := 0) (by have := harea.1; omega)).1

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V K PI LDS n x R ra t).Region
      ((armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t)
      .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩, hab⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  ·
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
    have hB : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
    obtain ⟨nva, hnva⟩ := Option.isSome_iff_exists.mp hla
    have hwa := viewE_span hrep.1 hnva
    have hza : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.a := zx32 hdi ha32
    simp only [handle_eq] at hwa ha32 hb32
    simp only [KCells, StoreCells2]
    rw [← h15]
    have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := RdOK.of_wr hB
    have hza' := hza
    have hzb : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.b := zx32 hsi hb32
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) h48
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
    have hrsp40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by rw [← hsp]; bv_omega
    have hn40 : (s.regs.rsp.toBitVec - 40#64).toNat + 40 = t.regs.rsp.toBitVec.toNat := by
      rw [hr40, ← hsp]; omega
    have hslk : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; omega
    have hal40 : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by rw [hr40]; omega
    obtain ⟨hbx, hbp, h12, h13, hs14, hs15⟩ := hsaved
    xrun hk
    ·
      rename_i htw
      have he := tower_ne htw
      xcut (.t1)
      · exact ⟨hrsp40, hs14, hs15, hdf, hkept, h14, h15, hza, hzb, hdx, hrep,
          ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hφn, hφt, hla, hlb, body_t1 hab (by rw [he]; rfl), hlim,
          hn40, hslk, hal40, hacc, harea', hsr, hsw⟩
      · simp only [MidMem, KCells, StoreCells2]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15, hr40]
        obtain ⟨e40, e32, e24, e16, e8⟩ := sub40_add s.regs.rsp.toBitVec
        rw [e40, e32, e24, e16, e8]
        xsep hm
    ·
      rename_i htw _ htf
      have he := tower_eq htw
      rw [hza] at htf
      have hf := fv_true2 hrep.1.arena hnva htf
      xcut (.second x.x x.σ x.φ)
      · exact ⟨hrsp40, hs14, hs15, hdf, hkept, h14, h15, hza, hzb, hdx, hrep,
          ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hφn, hφt, hla, hlb, body_sec hab he hf, hlim,
          hn40, hslk, hal40, hacc, harea', hsr, hsw⟩
      · simp only [MidMem, KCells, StoreCells2]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15, hr40]
        obtain ⟨e40, e32, e24, e16, e8⟩ := sub40_add s.regs.rsp.toBitVec
        rw [e40, e32, e24, e16, e8]
        xsep hm
    ·
      rename_i htw _ htf
      have he := tower_eq htw
      rw [hza] at htf
      have hf := fv_false2 hrep.1.arena hnva htf
      xcut (.t1)
      · exact ⟨hrsp40, hs14, hs15, hdf, hkept, h14, h15, hza, hzb, hdx, hrep,
          ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hφn, hφt, hla, hlb,
          body_t1 hab (by rw [he, hf]; rfl), hlim, hn40, hslk, hal40, hacc, harea', hsr, hsw⟩
      · simp only [MidMem, KCells, StoreCells2]
        rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15, hr40]
        obtain ⟨e40, e32, e24, e16, e8⟩ := sub40_add s.regs.rsp.toBitVec
        rw [e40, e32, e24, e16, e8]
        xsep hm

/-- **`defeq_body` meets its contract** on every host that holds its code, at every placement `k`, for every
proof-irrelevance test `PI` and lazy-delta step `LDS`, when the knot's entries meet theirs at rank `n` (`whnf` is
called), the two leaves meet their forms at `fuelTop` with a `need` that fits the slack, and `defeq_lazy` meets its
arm form over the same generic chain at rank `n`. -/
theorem defeqBody_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    {nt na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (ctorTargetK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (hlz : (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy")) :
    (armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_body") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [armC, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K PI LDS n x R ra t).runs_label
    (fun
      | .entry => r_entry V K PI LDS hk n hlz x R ra t
      | .full => r_full V K PI LDS hk n x R ra t
      | .t1 => r_t1 V K PI LDS hk n hK hnt hna hct hca x R ra t
      | .second x' σ' φ' => r_second V K PI LDS hk n x R ra t x' σ' φ'
      | .t2 x' σ' φ' => r_t2 V K PI LDS hk n hK hnt hna hct hca x R ra t x' σ' φ'
      | .lazy x' σ' φ' a' b' => r_lazy V K PI LDS hk n hlz x R ra t x' σ' φ' a' b')
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem defeq_body_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (n : Nat)
    (hK : KnotMeets V K n)
    {nt na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (ctorTargetK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (hlz : (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy")) :
    (armC V K (fun e k fe => M3c.defeqBodyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_body") := by
  obtain ⟨k', hk'⟩ := ConLecheX86.F2.Prove.F7.DefeqTie.at_defeqBody hk
  exact defeqBody_meets_code V K PI LDS hk' n hK hnt hna hct hca hlz

theorem defeq_body_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (n : Nat)
    (hK : KnotMeets V K n)
    {nt na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (ctorTargetK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (hlz : (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (M3c.propIrrelSHF2 k fe)
      (M3c.lazyDeltaStepFHF2 e k fe)) n).Meets 0 (Kraken.Labels.label! "defeq_lazy")) :
    (armC V K (fun e k fe => M3c.defeqBodyBGF2 (fun _ k => M3c.propIrrelSHF2 k fe)
      (fun e k => M3c.lazyDeltaStepFHF2 e k fe) fe e k) n).Meets 0 (Kraken.Labels.label! "defeq_body") :=
  defeq_body_meets V K (fun k fe => M3c.propIrrelSHF2 k fe) (fun e k fe => M3c.lazyDeltaStepFHF2 e k fe) hk n hK
    hnt hna hct hca hlz

end ConLecheX86.F2.Prove.F7.DefeqBody
