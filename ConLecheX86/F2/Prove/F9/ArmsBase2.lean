import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

/-! ## The model side -/

theorem liftC_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α}
    (h : liftC C m σ = .ok (a, σ')) : m σ.core = .ok (a, σ'.core) ∧ σ' = { σ with core := σ'.core } := by
  unfold liftC at h
  split at h
  · rename_i a' c' he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨he, rfl⟩
  · exact absurd h (by simp)

theorem pureChk_ok {σ : Type} {o : Option Bool} {s s' : σ} {b : Bool} (h : pureChk o s = .ok (b, s')) :
    o = some b ∧ s' = s := by
  unfold pureChk at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

/-! ## The stack area -/

/-- The stack area `[lo, r)` split at `r - n`: the part below, and the `n` bytes below `r`. -/
theorem stack_split (lo r : BitVec 64) (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : lo + BitVec.ofNat 64 ((r - BitVec.ofNat 64 n).toNat - lo.toNat) = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [e1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hk : r.toNat - lo.toNat = ((r - BitVec.ofNat 64 n).toNat - lo.toNat) + n := by rw [e1]; lia
  rw [hk, memRegion_split _ _ _ (by lia), e2]

/-- Two 8-byte cells below `r` as one 16-byte region. -/
theorem region16 (r : BitVec 64) :
    memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  congr 2; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## Opening a callee's post -/

theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement: the stepping goes on with the two ghost values and their fact. -/
theorem wpS_open2 [XHost] {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

/-! ## The ends of an `amC` contract -/

variable [XHost] (A : ArmsI)

end ConLecheX86.F2.Prove.F9.Arms
