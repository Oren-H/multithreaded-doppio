import ConLecheX86.F2.Prove.F7.M2c.FactsA
import X86WP.Heap.Store
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c.RdA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

theorem sw_fld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (Store.fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Store.fld, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

theorem fld_lt (v : BitVec 64) (k n : Nat) : Store.fld v k n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem rd_fld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w (BitVec.ofNat w.bits (Store.fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [sw_fld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

theorem rd_fld0 {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length) (hw : w.bytes ≤ 8) :
    MemRd (Satisfies P) r w (BitVec.ofNat w.bits (Store.fld (ws.getD o 0#64) 0 w.bits)) := by
  have hm := rd_fld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by lia) (by lia)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

theorem rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N < 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

theorem rdok_fld0 [XHost] {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + n ≤ N) (hN : N < 2 ^ 64) : RdOK r n := by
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

/-- Where a CREC lies: in ENV or in the overlay's record area, one word list `ws` at `base` either way. -/
theorem crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ 0 < base.toNat ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, hr.rb_geom.1, Nat.le_of_lt hr.rb_geom.2,
      fun S => ?_⟩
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

theorem crec_split2 [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ 0 < base.toNat ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      (∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap) ∧
      ConLecheX86.F2.Prove.F7.M2c.LpsAt e R base (Store.fld (ws.getD (o + 1) 0) 32 32) c.cv.lps := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.1, hr.eb_geom.2, fun S => ?_, o,
      Or.inl ⟨hR, rfl, rfl, hok.2.2.1⟩⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, hr.rb_geom.1, Nat.le_of_lt hr.rb_geom.2,
      fun S => ?_, o,
      Or.inr ⟨hR, rfl, rfl, hok.2.2.1⟩⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)

/-- ENV's words (where the projection tables are). -/
theorem env_eb [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    (ha : EnvAcc e) : WrOK e.eb (8 * e.ews.length) ∧ 0 < e.eb.toNat ∧
      e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64 ∧
      e.et ≤ e.ews.length ∧ ∀ S, EnvCells S e ⊢ (e.eb ↦₆₄* e.ews) ∗ anyHeap := by
  refine ⟨ha.1, hr.eb_geom.1, hr.eb_geom.2, hr.et_le, fun S => ?_⟩
  unfold EnvCells
  repeat (first | exact any_here | exact any_last | apply any_skip)

/-- `testl $256, 0(%rax)`: bit 8 of the word. -/
theorem and256 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32).toNat = Store.fld w 8 1 * 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [land_shifted_mask _ 1 8 (by decide)]
  simp only [X86WP.Heap.fld, Store.fld]
  lia

theorem and65536 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 65536#32).toNat = Store.fld w 16 1 * 65536 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [land_shifted_mask _ 1 16 (by decide)]
  simp only [X86WP.Heap.fld, Store.fld]
  lia

theorem bit8_ne0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = false) : v = true := by
  unfold BitIs at hv
  have e := and256 w
  cases v
  · exfalso
    have : BitVec.setWidth 32 w &&& 256#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [e, hv]; rfl
    rw [this] at h; simp at h
  · rfl

theorem bit8_eq0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : v = false := by
  unfold BitIs at hv
  have e := and256 w
  rw [h, hv] at e
  cases v
  · rfl
  · simp at e

theorem bit16_ne0 {w : BitVec 64} {v : Bool} (hv : BitIs w 16 v)
    (h : (BitVec.setWidth 32 w &&& 65536#32 == 0#32) = false) : v = true := by
  unfold BitIs at hv
  have e := and65536 w
  cases v
  · exfalso
    have : BitVec.setWidth 32 w &&& 65536#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [e, hv]; rfl
    rw [this] at h; simp at h
  · rfl

theorem bit16_eq0 {w : BitVec 64} {v : Bool} (hv : BitIs w 16 v)
    (h : BitVec.setWidth 32 w &&& 65536#32 = 0#32) : v = false := by
  unfold BitIs at hv
  have e := and65536 w
  rw [h, hv] at e
  cases v
  · rfl
  · simp at e

theorem ofNat_fld0 (w : BitVec 64) : BitVec.ofNat 32 (Store.fld w 0 32) = BitVec.setWidth 32 w := by
  rw [← sw_fld w 0 32, BitVec.ushiftRight_zero]

end ConLecheX86.F2.Prove.F7.M2c.RdA
