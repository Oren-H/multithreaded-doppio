import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

section EntryD

variable [XHost]

omit [XHost] in
/-- A give-up's memory: the frame `R` beside anything. -/
theorem e_any {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A call's answer with a witness and a pure fact, taken out of the memory. -/
theorem e_takeEx {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B D : SepProp} {C : α → SepProp} {φ : α → Prop}
    (h : ∀ v, φ v → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C v ∗ D)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ v, ⌜φ v⌝ ∗ C v) ∗ D))) := by
  intro m ⟨hh, hp, hk⟩
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hp
  obtain ⟨v, hv⟩ := hp
  dsimp only at hv
  have e : (A ∗ B ∗ ((⌜φ v⌝ ∗ C v) ∗ D)) = ⌜φ v⌝ ∗ (A ∗ B ∗ (C v ∗ D)) := by
    rw [sepConj_assoc (⌜φ v⌝), sepConj_pure_left_comm, sepConj_pure_left_comm]
  rw [e, pure_sepConj] at hv
  exact h v hv.1 m ⟨hh, hv.2, hk⟩

/-- Owned bytes made into a W_IB list of u32 cells inside a `wpS` memory. -/
theorem e_ibl {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {X F : SepProp} {a : BitVec 64} {n : Nat} (hb : 4 * n ≤ 2 ^ 64)
    (hX : X ⊢ memRegion a (4 * n) ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.length = n → wpS p Q E s (SepProp.Satisfies (IbList a vs ∗ F))) :
    wpS p Q E s (SepProp.Satisfies X) := by
  intro m hm
  have h1 := SepProp.Satisfies.mono (SepProp.entails_trans hX (sepConj_mono_left
    (IbTargetMajorOf.region_ibl a n hb))) hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, ⟨vs, hv⟩, hk⟩ := h1
  dsimp only at hv
  rw [sepConj_assoc, pure_sepConj] at hv
  exact h vs hv.1 m ⟨hh, hv.2, hk⟩

omit [XHost] in
/-- The room after an allocation of `n ≤ lim - top` bytes. -/
theorem e_room {base top lim : BitVec 64} {n : Nat} (h : IbRoomOK base top lim)
    (hn : n ≤ lim.toNat - top.toNat) :
    IbRoomOK base (top + BitVec.ofNat 64 (round8 n)) lim ∧
      (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := lim.isLt
  have hr : top.toNat + round8 n ≤ lim.toNat := by unfold round8; omega
  have e : (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : round8 n < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by rw [e]; omega, by rw [e]; omega, ?_, h4⟩, e⟩
  rw [e]; unfold round8; omega

omit [XHost] in
/-- The `round8 (4 n)` bytes of an allocation: the list's `4 n` bytes and the pad. -/
theorem e_split (a : BitVec 64) (n : Nat) (h : round8 (4 * n) ≤ 2 ^ 64) :
    memRegion a (round8 (4 * n)) = memRegion a (4 * n) ∗
      memRegion (a + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) := by
  have := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * n)
  rw [← memRegion_split _ _ _ (by omega)]; congr 1; omega

variable (T : TierI)

set_option hygiene false in
local notation "kQ" => (fun s' : MachineData => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0)) s'
  ((cuts T nd x R ra t).Tgt ((k53C T nd).Outcome 0 x R ra t) (2 ^ 64)))

set_option hygiene false in
local notation "kE" => (fun (a : Int64) (s' : MachineData) => Runs a s'
  ((cuts T nd x R ra t).Tgt ((k53C T nd).Outcome 0 x R ra t) (2 ^ 64)))

end EntryD

end ConLecheX86.F2.Prove.F11.G4T.K53
