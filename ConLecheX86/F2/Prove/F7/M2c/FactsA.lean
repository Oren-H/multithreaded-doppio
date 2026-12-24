import ConLecheX86.F2.Prove.F7.M2c.ModelA
import ConLecheX86.Prove.Store.WordsAt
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The frame -/

/-- The seventeen frame words are some words. -/
theorem region136_loc (b : BitVec 64) : memRegion b 136 ⊢ ∃∗ l : Loc, LocCells b l := by
  rw [show (136 : Nat) = 8 * 17 from rfl, memRegion_cells b 17 (by decide)]
  simp only [cells_succ, cells_zero, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp,
    BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.sepExists_elim fun v0 => Entails.sepExists_elim fun v1 => Entails.sepExists_elim fun v2 =>
    Entails.sepExists_elim fun v3 => Entails.sepExists_elim fun v4 => Entails.sepExists_elim fun v5 =>
    Entails.sepExists_elim fun v6 => Entails.sepExists_elim fun v7 => Entails.sepExists_elim fun v8 =>
    Entails.sepExists_elim fun v9 => Entails.sepExists_elim fun v10 => Entails.sepExists_elim fun v11 =>
    Entails.sepExists_elim fun v12 => Entails.sepExists_elim fun v13 => Entails.sepExists_elim fun v14 =>
    Entails.sepExists_elim fun v15 => Entails.sepExists_elim fun v16 => ?_
  refine Entails.sepExists_right ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16⟩ ?_
  simp only [LocCells]
  exact fun _ h => h

/-- The stack area below the entry's `rsp` (`r`): the four pushed words, the frame words, the area below. -/
theorem frame_split {lo r : BitVec 64} (h : lo.toNat + 168 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 32#64) 32 ∗ memRegion (r - 168#64) 136 ∗ memRegion lo ((r - 168#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 32) (by lia)]
  have e1 : r.toNat - 32 - lo.toNat = (r - 32#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h2 : lo.toNat + 136 ≤ (r - 32#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, memRegion_split_below (n := 136) h2]
  have e2 : r - 32#64 - BitVec.ofNat 64 136 = r - 168#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : (r - 32#64).toNat - 136 - lo.toNat = (r - 168#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e2, e3]

/-! ## The environment's records -/

/-! ## The model -/

theorem readS_ok {α : Type} {f : Store → Option α} {σ σ' : RState} {a : α} (h : Red.readS f σ = .ok (a, σ')) :
    f σ.store = some a ∧ σ' = σ := by
  cases hf : f σ.store with
  | none =>
    have e : Red.readS f σ = .error .exhausted := by
      simp [Red.readS, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
        StateT.pure, Except.pure, Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift]
    rw [e] at h; cases h
  | some v =>
    have e : Red.readS f σ = .ok (v, σ) := by
      simp [Red.readS, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
        StateT.pure, Except.pure, Except.bind]
    rw [e] at h; cases h; exact ⟨rfl, rfl⟩

/-- `ctor_view`'s model reads only. -/
theorem ctorView_pure {fe : EnvV} {e : Handle} {σ σ' : RState} {v : MajorViewH}
    (h : ctorViewH fe e σ = .ok (v, σ')) : σ' = σ := by
  unfold ctorViewH at h
  cases h1 : Red.appFn e σ with
  | error er => rw [RM.bind_err h1] at h; cases h
  | ok p =>
    obtain ⟨hd, σ1⟩ := p
    obtain ⟨-, e1⟩ := readS_ok h1
    rw [RM.bind_ok h1] at h
    cases h2 : Red.view hd σ1 with
    | error er => rw [RM.bind_err h2] at h; cases h
    | ok q =>
      obtain ⟨nd, σ2⟩ := q
      obtain ⟨-, e2⟩ := readS_ok h2
      rw [RM.bind_ok h2] at h
      rw [← e1, ← e2]
      cases nd with
      | const cj usj =>
        simp only at h
        rw [RM.bind_ok (findC_run fe cj σ2)] at h
        revert h
        cases fe.findV σ2.store cj with
        | none => intro h; cases h; rfl
        | some ciF2 => cases ciF2 <;> intro h <;> cases h <;> rfl
      | _ => cases h; rfl

/-! ## Region helpers -/

open X86WP.Loop in
theorem end_anyA {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The seventeen frame words are a region of 136 bytes. -/
theorem loc_region136 (b : BitVec 64) (l : Loc) : LocCells b l ⊢ memRegion b 136 := by
  rw [show (136 : Nat) = 8 * 17 from rfl, memRegion_cells b 17 (by decide)]
  simp only [cells_succ, cells_zero, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp,
    BitVec.add_assoc, BitVec.reduceAdd, LocCells]
  iterate 17 apply Entails.sepExists_right
  exact fun _ h => h

theorem region136_eq (b : BitVec 64) : memRegion b 136 = ∃∗ l : Loc, LocCells b l :=
  SepProp.ext (funext fun h => propext ⟨region136_loc b h, fun ⟨l, hl⟩ => loc_region136 b l h hl⟩)

/-- Opening an existential of the `wpS`'s memory assertion. -/
theorem wpS_sepExists [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (SepProp.Satisfies (P a))) : wpS p Q E s (SepProp.Satisfies (∃∗ a, P a)) :=
  fun m ⟨hh, ⟨a, ha⟩, hk⟩ => h a m ⟨hh, ha, hk⟩

theorem zext32A {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; lia

/-- The arguments of a callee: the caller's with the image `x`, the state `σ`, the fuel `φ` and the callee's `a`. -/
abbrev nx {α β : Type} {V : KView} (y : KArgs V α) (x : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := y.S, B := y.B, fe := y.fe, x := x, σ := σ, φ := φ, e := y.e, lo := y.lo, lim := y.lim, a := a }

section Outs

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- A give-up of `major_to_ctor`. -/
theorem mtc_out_end {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {R : SepProp} {ra : Int64} {t st : MachineData}
    {pc : Int64} (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (majorToCtorC W K n).Outcome 0 y R ra t ⟨st, pc⟩ := by
  unfold majorToCtorC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]; exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ha h14 h15 hdf hkept hm

/-- A callee's give-up is `major_to_ctor`'s. -/
theorem mtc_out_end_of {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {R : SepProp} {ra : Int64}
    {t t' st : MachineData} {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t')
    (hm : st.dmem ⊨ anyHeap ∗ R) : (majorToCtorC W K n).Outcome 0 y R ra t ⟨st, pc⟩ := by
  unfold majorToCtorC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]; exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ h h14 h15 hk hm

end Outs

end ConLecheX86.F2.Prove.F7.M2c
