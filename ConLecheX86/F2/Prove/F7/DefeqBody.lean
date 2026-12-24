import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.DefeqC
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
import ConLecheX86.F2.Prove.F7.V13.Code

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.DefeqBody
open_if_ns ConLecheX86.Prove

/-! ## The model's tails (`defeqBodyGHF2` cut at the text's blocks) and their runs -/

section Model

variable (e : Bool) (k : KnotH) (fe : EnvV) (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH) (LR : Nat → H → H → RM LazyResH)
  (d : Nat) (a b : Handle)

/-- After a constructor target `c` found on `b`: `whnf a`, then `c` against its head. -/
noncomputable def hitA (c : Handle) : RM Bool := do
  let w ← k.whnf d a
  match ← ctorHeadAgainstH fe c w with
  | some true => M3c.defeqLazyLHF2 e k fe PI LDS LR d w b
  | some false => pure false
  | none => M3c.defeqLazyLHF2 e k fe PI LDS LR d a b

/-- After a constructor target `c` found on `a`: `whnf b`, then `c` against its head. -/
noncomputable def hitB (c : Handle) : RM Bool := do
  let w ← k.whnf d b
  match ← ctorHeadAgainstH fe c w with
  | some true => M3c.defeqLazyLHF2 e k fe PI LDS LR d a w
  | some false => pure false
  | none => M3c.defeqLazyLHF2 e k fe PI LDS LR d a b

/-- The body from the second shortcut on (`defeq_body__second`). -/
noncomputable def secT : RM Bool := do
  match ← ctorTargetForH fe e b a with
  | some c => hitB e k fe PI LDS LR d a b c
  | none => M3c.defeqLazyLHF2 e k fe PI LDS LR d a b

noncomputable def t2T : RM Bool := do
  match ← ctorTargetH fe a with
  | some c => hitB e k fe PI LDS LR d a b c
  | none => M3c.defeqLazyLHF2 e k fe PI LDS LR d a b

noncomputable def t1T : RM Bool := do
  match ← ctorTargetH fe b with
  | some c => hitA e k fe PI LDS LR d a b c
  | none => secT e k fe PI LDS LR d a b

variable {e k fe PI LDS LR d a b}

theorem RM.bind_congr {α β : Type} {m m' : RM α} {f : α → RM β} {σ : RState} (h : m σ = m' σ) :
    (m >>= f) σ = (m' >>= f) σ := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = (do let p ← m' σ; f p.1 p.2)
  rw [h]

theorem ctf_run (σ : RState) (o x : Handle) :
    ctorTargetForH fe e o x σ = (if e || !σ.store.hasFV o then ctorTargetH fe x else pure none) σ := rfl

theorem body_ne (hab : a ≠ b) : M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe PI LDS LR) d a b = (do
    match ← ctorTargetForH fe e a b with
    | some c => hitA e k fe PI LDS LR d a b c
    | none => secT e k fe PI LDS LR d a b) := by
  have h : (a == b) = false := by simpa using hab
  simp only [M3c.defeqBodyLH, h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem body_t1 {σ : RState} (hab : a ≠ b) (hc : (e || !σ.store.hasFV a) = true) :
    M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe PI LDS LR) d a b σ = t1T e k fe PI LDS LR d a b σ := by
  rw [body_ne hab]
  have h1 : ctorTargetForH fe e a b σ = ctorTargetH fe b σ := by
    rw [ctf_run, hc]; rfl
  rw [RM.bind_congr h1]
  rfl

theorem body_sec {σ : RState} (hab : a ≠ b) (he : e = false) (hf : σ.store.hasFV a = true) :
    M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe PI LDS LR) d a b σ = secT e k fe PI LDS LR d a b σ := by
  rw [body_ne hab]
  have h1 : ctorTargetForH fe e a b σ = .ok (none, σ) := by
    rw [ctf_run, he, hf]; rfl
  rw [RM.bind_ok h1]

theorem t1_none {σ σ1 : RState} (h : ctorTargetH fe b σ = .ok (none, σ1)) :
    t1T e k fe PI LDS LR d a b σ = secT e k fe PI LDS LR d a b σ1 := by
  unfold t1T; rw [RM.bind_ok h]

theorem t1_some {σ σ1 : RState} {c : Handle} (h : ctorTargetH fe b σ = .ok (some c, σ1)) :
    t1T e k fe PI LDS LR d a b σ = hitA e k fe PI LDS LR d a b c σ1 := by
  unfold t1T; rw [RM.bind_ok h]

theorem t2_none {σ σ1 : RState} (h : ctorTargetH fe a σ = .ok (none, σ1)) :
    t2T e k fe PI LDS LR d a b σ = M3c.defeqLazyLHF2 e k fe PI LDS LR d a b σ1 := by
  unfold t2T; rw [RM.bind_ok h]

theorem t2_some {σ σ1 : RState} {c : Handle} (h : ctorTargetH fe a σ = .ok (some c, σ1)) :
    t2T e k fe PI LDS LR d a b σ = hitB e k fe PI LDS LR d a b c σ1 := by
  unfold t2T; rw [RM.bind_ok h]

theorem sec_t2 {σ : RState} (hc : (e || !σ.store.hasFV b) = true) :
    secT e k fe PI LDS LR d a b σ = t2T e k fe PI LDS LR d a b σ := by
  unfold secT
  have h1 : ctorTargetForH fe e b a σ = ctorTargetH fe a σ := by
    rw [ctf_run, hc]; rfl
  rw [RM.bind_congr h1]
  rfl

theorem sec_lazy {σ : RState} (he : e = false) (hf : σ.store.hasFV b = true) :
    secT e k fe PI LDS LR d a b σ = M3c.defeqLazyLHF2 e k fe PI LDS LR d a b σ := by
  unfold secT
  have h1 : ctorTargetForH fe e b a σ = .ok (none, σ) := by
    rw [ctf_run, he, hf]; rfl
  rw [RM.bind_ok h1]

section Hit
variable {σ σ1 σ2 : RState} {c w : Handle}

theorem hitA_true (h1 : k.whnf d a σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some true, σ2)) :
    hitA e k fe PI LDS LR d a b c σ = M3c.defeqLazyLHF2 e k fe PI LDS LR d w b σ2 := by
  unfold hitA; rw [RM.bind_ok h1, RM.bind_ok h2]

theorem hitA_false (h1 : k.whnf d a σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some false, σ2)) :
    hitA e k fe PI LDS LR d a b c σ = .ok (false, σ2) := by
  unfold hitA; rw [RM.bind_ok h1, RM.bind_ok h2]; rfl

theorem hitA_none (h1 : k.whnf d a σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (none, σ2)) :
    hitA e k fe PI LDS LR d a b c σ = M3c.defeqLazyLHF2 e k fe PI LDS LR d a b σ2 := by
  unfold hitA; rw [RM.bind_ok h1, RM.bind_ok h2]

theorem hitB_true (h1 : k.whnf d b σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some true, σ2)) :
    hitB e k fe PI LDS LR d a b c σ = M3c.defeqLazyLHF2 e k fe PI LDS LR d a w σ2 := by
  unfold hitB; rw [RM.bind_ok h1, RM.bind_ok h2]

theorem hitB_false (h1 : k.whnf d b σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (some false, σ2)) :
    hitB e k fe PI LDS LR d a b c σ = .ok (false, σ2) := by
  unfold hitB; rw [RM.bind_ok h1, RM.bind_ok h2]; rfl

theorem hitB_none (h1 : k.whnf d b σ = .ok (w, σ1)) (h2 : ctorHeadAgainstH fe c w σ1 = .ok (none, σ2)) :
    hitB e k fe PI LDS LR d a b c σ = M3c.defeqLazyLHF2 e k fe PI LDS LR d a b σ2 := by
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
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (us.getD h 0#32).toNat < 2 ^ 64 by lia)]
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
    simp at this; lia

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem add40_lits (c : BitVec 64) : c + 40#64 - 8#64 = c + 32#64 ∧ c + 40#64 - 16#64 = c + 24#64 ∧
    c + 40#64 - 24#64 = c + 16#64 ∧ c + 40#64 - 32#64 = c + 8#64 ∧ c + 40#64 - 40#64 = c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
  (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-! ## The cuts -/

/-- What holds at a cut inside the frame (`rsp` = `c`, 40 below the entry's): the registers (`rbx`, `rbp` the pair
`a'`, `b'`, `r12` the depth), the image `x'` standing for the model state `σ'` reached, the fuel `φ'`, the body's run
from the call's state equal to the tail `T` from `σ'`, the stack facts. -/
def MidPre (n : Nat) (x : KArgs V HHD) (t : MachineData) (x' : KImg V) (σ' : RState) (φ' : Nat) (a' b' : Handle)
    (T : RM Bool) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  s.regs.rbx.toBitVec.toNat = a' ∧ s.regs.rbp.toBitVec.toNat = b' ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧
  KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img ∧ x.φ ≤ min n (ConLecheX86.Prove.F7.fuelTop - 1) ∧ x.φ ≤ fuelTop ∧
  LiveE σ'.store a' ∧ LiveE σ'.store b' ∧
  M3c.defeqBodyLH x.e (K x.fe n x.e) x.fe (M3c.defeqLazyLHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe)) x.a.d x.a.a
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

/-- **The return through the frame** from a cut inside it (`rsp` = `c`): the four saved words and the pad given
back to the stack area. -/
theorem mid_ret {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {c : BitVec 64}
    (v : Bool) (σ'' : RState) (x'' : KImg V) (φ'' : Nat)
    (hc : c + 40#64 = t.regs.rsp.toBitVec) (hcn : c.toNat + 40 = t.regs.rsp.toBitVec.toNat)
    (h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = c + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : M3c.defeqBodyLH x.e (K x.fe n x.e) x.fe (M3c.defeqLazyLHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe)) x.a.d
      x.a.a x.a.b x.σ = .ok (v, σ''))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x'' σ'') (hgeo : KGeom V x.x x'') (hext : x.σ.store.Ext σ''.store) (hφ : φ'' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ''.store x.x.img x''.img)
    (hm : st.dmem ⊨ MidMem V x R ra t x'' φ'' c) :
    (armC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ'' x'' φ'' (by rw [hrsp, ← hc]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept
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

end ConLecheX86.F2.Prove.F7.DefeqBody
