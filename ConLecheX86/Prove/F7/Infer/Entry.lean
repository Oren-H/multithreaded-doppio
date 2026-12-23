import ConLecheX86.Prove.F7.Infer.EntryModel
import ConLecheX86.Prove.F7.Infer.Sig
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Prove.F7.Infer.Entry

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem fuel_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

theorem low32_eq0 {v : BitVec 64} {r : Nat} (h : v.toNat = r) (hr : r < 2 ^ 32)
    (h0 : BitVec.setWidth 32 v = 0#32) : r = 0 := by
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

theorem low32_ne0 {v : BitVec 64} (h : v.toNat = 0) (h0 : (BitVec.setWidth 32 v == 0#32) = false) : False := by
  have hv : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  subst hv
  simp at h0

/-! ## The callees' forms -/

/-- `kr_x_get(rdi h, rsi f)`: the key and the memo number (R0 `KX_*`: 0 whnf, 1 inferIO, 2 whnfCore). -/
structure HF where
  h : Handle
  f : Nat

def HF.regs (σ : RState) (x : HF) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.h ∧ t.regs.rsi.toBitVec.toNat = x.f ∧ LiveE σ.store x.h

/-- `kr_x_put(rdi h, rsi f, rdx v)`: the key, the memo number, the value. -/
structure HFV where
  h : Handle
  f : Nat
  v : Handle

def HFV.regs (σ : RState) (x : HFV) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.h ∧ t.regs.rsi.toBitVec.toNat = x.f ∧ t.regs.rdx.toBitVec.toNat = x.v ∧
    LiveE σ.store x.h ∧ LiveE σ.store x.v

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `kr_type_get(rdi h)` in the knot form at `fuelTop`: T1's probe `probeT fe e h`. -/
def typeGetK (probeT : EnvV → Bool → Handle → RM (Option Handle)) (ng : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := E1.regs, res := resOH, need := ng } (fun h fe e => probeT fe e h) fuelTop

/-- `kr_type_put(rdi h, rsi v)` in the knot form at `fuelTop`: T1's put `putT fe e h v`. -/
def typePutK (putT : EnvV → Bool → Handle → Handle → RM Unit) (np : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resU, need := np } (fun x fe e => putT fe e x.a x.b) fuelTop

def xGetK (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle)) (ng : Nat) : Contract (KArgs V HF) :=
  rmC V { regs := HF.regs, res := resOH, need := ng } (fun x fe e => probeX fe e x.f x.h) fuelTop

/-- The model of `infer` at rank `n` (`inferC`'s). -/
def inferM (n : Nat) (x : HFD) (fe : EnvV) (e : Bool) : RM Handle :=
  if x.f then (K fe n e).inferIO x.d x.i else (K fe n e).infer x.d x.i

omit [XHost] in
theorem inferM_false {n : Nat} {x : HFD} (h : x.f = false) (fe : EnvV) (e : Bool) :
    inferM K n x fe e = (K fe n e).infer x.d x.i := by
  simp [inferM, h]

omit [XHost] in
theorem inferM_true {n : Nat} {x : HFD} (h : x.f = true) (fe : EnvV) (e : Bool) :
    inferM K n x fe e = (K fe n e).inferIO x.d x.i := by
  simp [inferM, h]

theorem rmC.pull {α β γ : Type} {sig : KSig α γ} {sig' : KSig β γ} {m : α → EnvV → Bool → RM γ}
    {m' : β → EnvV → Bool → RM γ} {n : Nat} {l : Int64} (g : β → α)
    (hregs : ∀ σ b t, sig'.regs σ b t → sig.regs σ (g b) t) (hm : ∀ b fe e, m' b fe e = m (g b) fe e)
    (hres : ∀ v σ s, sig.res v σ s → sig'.res v σ s) (hx : ∀ b, sig'.xcells b = sig.xcells (g b))
    (hxa : ∀ b, sig'.xacc b → sig.xacc (g b)) (hneed : sig.need ≤ sig'.need)
    (h : (rmC V sig m n).Meets 0 l) : (rmC V sig' m' n).Meets 0 l := by
  refine Contract.Meets.refine h ?_
  intro y t mm R hargs hacc _
  refine ⟨{ y with a := g y.a }, emp, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  · show _ ⊢ (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells (g y.a) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ emp
    rw [sepConj_emp, ← hx]
    exact SepProp.entails_refl _
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hargs
    exact ⟨h1, h2, hregs _ _ _ h3, h4, h5, h6, h7, Nat.le_trans (Nat.add_le_add_left hneed _) h8⟩
  · obtain ⟨a1, a2, a3⟩ := hacc
    exact ⟨a1, hxa _ a2, a3⟩
  · intro s
    rw [sepConj_emp]
    show (∃∗ v : γ, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
      ⌜m (g y.a) y.fe y.e y.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V y.fe x' σ' ∧ KGeom V y.x x' ∧
        y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ⌝ ∗
      (KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ sig.xcells (g y.a) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ⊢ _
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' =>
      Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ'
      (Entails.sepExists_right x' (Entails.sepExists_right φ' ?_)))
    refine Entails.pure_left fun ⟨q1, q2, q3⟩ => Entails.pure_right ⟨?_, hres _ _ _ q2, q3⟩ ?_
    · rw [hm]; exact q1
    · rw [hx]; exact SepProp.entails_refl _

def xGetAt (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle)) (f0 ng : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := fun σ h t => t.regs.rdi.toBitVec.toNat = h ∧ t.regs.rsi.toBitVec.toNat = f0 ∧ LiveE σ.store h,
          res := resOH, need := ng } (fun h fe e => probeX fe e f0 h) fuelTop

theorem xGetK.at {probeX : EnvV → Bool → Nat → Handle → RM (Option Handle)} {ng : Nat} (f0 : Nat) {l : Int64}
    (h : (xGetK V probeX ng).Meets 0 l) : (xGetAt V probeX f0 ng).Meets 0 l :=
  rmC.pull V (fun h => (⟨h, f0⟩ : HF)) (fun _ _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ h => h) (fun _ => rfl)
    (fun _ h => h) (Nat.le_refl _) h

/-! ## The cut table -/

/-- The three saved words and the return cell above them (`t` the entry). -/
def FrameCells3 (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The same cells relative to `b = t.rsp - 24` (the stack pointer inside the frame). -/
def FrameS3 (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (b ↦₆₄ t.regs.r12.toBitVec)

omit [XHost] in
theorem frame_rel3 {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 24#64) :
    FrameCells3 ra t = FrameS3 ra t b := by
  have e1 : b + 24#64 - 8#64 = b + 16#64 := by bv_omega
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by bv_omega
  have e3 : b + 24#64 - 24#64 = b := by bv_omega
  simp only [FrameCells3, FrameS3, hb, e1, e2, e3]

omit [XHost] in
/-- **The memory at `infer`'s return**: the return cell and the three saved words given back to the stack area,
the post's parts `A B C`, the caller's frame. -/
theorem ret_mem3 {m : DataMem} {b lo ra v1 v2 v3 : BitVec 64} {A B C R : SepProp}
    (h24 : lo.toNat + 24 ≤ (b + 24#64).toNat)
    (hm : m ⊨ ((b + 24#64) ↦₆₄ ra) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗ (b ↦₆₄ v3) ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 24#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 24#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame3 h24]
  have e1 : b + 24#64 - 24#64 = b := by bv_omega
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by bv_omega
  have e3 : b + 24#64 - 8#64 = b + 16#64 := by bv_omega
  rw [e1, e2, e3]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

/-! ## At the view with the environment's image (`KView.withEnv W`: infer.s reads it through `infer_body`) -/

/-! ## On the reader's reading of the pinned text -/

end ConLecheX86.Prove.F7.Infer.Entry
