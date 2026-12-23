import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.ProjLit
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Env.Base
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.M2c.CtorView

open ConLecheX86.Prove.F7

/-! ## The model's runs (`ctorViewH` reads only: the state is unchanged) -/

section Model

theorem appFn_run {σ : RState} {e h : Handle} (hfn : Red.appFnS σ.store e = some h) :
    Red.appFn e σ = .ok (h, σ) := by
  simp [Red.appFn, Red.readS, hfn, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem findC_run (fe : EnvV) (σ : RState) (n : Handle) :
    Red.findC fe n σ = .ok (fe.findV σ.store n, σ) := by
  simp [Red.findC, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind]

/-- The head is not a constant: `.stuck e`. -/
theorem run_head {fe : EnvV} {σ : RState} {e h : Handle} {v : NodeE} (hfn : Red.appFnS σ.store e = some h)
    (hv : σ.store.viewE? h = some v) (hn : ∀ c u, v ≠ .const c u) :
    ctorViewH fe e σ = .ok (.stuck e, σ) := by
  unfold ctorViewH
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (ProjLit.view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

/-- The head is a constant whose record is not a constructor's: `.stuck e`. -/
theorem run_find {fe : EnvV} {σ : RState} {e h cj usj : Handle} (hfn : Red.appFnS σ.store e = some h)
    (hv : σ.store.viewE? h = some (.const cj usj))
    (hn : ∀ cvj nP nF ind, fe.findV σ.store cj ≠ some (.ctorInfo cvj nP nF ind)) :
    ctorViewH fe e σ = .ok (.stuck e, σ) := by
  unfold ctorViewH
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (ProjLit.view_run hv)]
  dsimp only
  rw [RM.bind_ok (findC_run fe σ cj)]
  cases hf : fe.findV σ.store cj with
  | none => rfl
  | some c =>
    cases c with
    | ctorInfo cvj nP nF ind => exact absurd hf (hn cvj nP nF ind)
    | _ => rfl

/-- The head is a constructor's constant: `.ctor`. -/
theorem run_ctor {fe : EnvV} {σ : RState} {e h cj usj : Handle} {cvj : CValH} {nP nF : Nat} {ind : Handle}
    (hfn : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const cj usj))
    (hf : fe.findV σ.store cj = some (.ctorInfo cvj nP nF ind)) :
    ctorViewH fe e σ = .ok (.ctor e cj usj cvj nP nF ind, σ) := by
  unfold ctorViewH
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (ProjLit.view_run hv)]
  dsimp only
  rw [RM.bind_ok (findC_run fe σ cj), hf]
  rfl

end Model

/-! ## Reads of words -/

section Reads

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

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
  have hm := rd_fld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by omega) (by omega)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

theorem rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  omega

theorem rdok_fld0 [XHost] {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := rdok_fld (c := 0) hw hr (by omega) hN
  simpa using this

theorem zx_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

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

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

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

end Reads

/-! ## Facts of the store -/

section Store

end Store

section Region

variable [XHost] (W : KView)

end Region

/-! ## The function meets its contract -/

section Meets

variable [XHost] (W : KView)

end Meets

end ConLecheX86.Prove.F7.M2c.CtorView
