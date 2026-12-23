import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.ExtKeep.NestLiveC
import ConLecheX86.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.Prove.F11.Drv.LendSplit
import ConLecheX86.Prove.F11.Drv.MotPosLen
import ConLecheX86.Prove.F11.Drv.SeedsLend
import ConLecheX86.Prove.F11.Drv.NctxLend
import ConLecheX86.Prove.F11.Drv.CbcFold
import ConLecheX86.Prove.F11.RoomLendE

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)
variable {L : Leaf.EnvLink T.V}

theorem wpS_ex6 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pure6 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem keyMade_noRO (k : BitVec 64) (sd : NestKey × Nat) (dA : BitVec 64) :
    SepProp.NoRO (G4.P3.ClassSeeds.KeyMade k sd dA) := by
  unfold G4.P3.ClassSeeds.KeyMade
  exact SepProp.NoRO.sepExists fun kw => (SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.pointsToWords64 _ _).sepConj
    (SepProp.NoRO.sepExists fun vs => (SepProp.NoRO.pure _).sepConj (words32_noRO _ _)))

theorem seedsMade_noRO : ∀ (k : BitVec 64) (v : List (NestKey × Nat)) (ds : List (BitVec 64)),
    SepProp.NoRO (G4.P3.ClassSeeds.SeedsMade k v ds)
  | k, sd :: v, dA :: ds => by
    simp only [G4.P3.ClassSeeds.SeedsMade]; exact (keyMade_noRO _ _ _).sepConj (seedsMade_noRO _ _ _)
  | _, [], [] => by simp only [G4.P3.ClassSeeds.SeedsMade]; exact SepProp.NoRO.emp
  | _, [], _ :: _ => by simp only [G4.P3.ClassSeeds.SeedsMade]; exact SepProp.NoRO.pure _
  | _, _ :: _, [] => by simp only [G4.P3.ClassSeeds.SeedsMade]; exact SepProp.NoRO.pure _

/-- **The class seeds' gaps keep their read-only cells in the room**: every span of
`SeedsGaps e seeds dAs rt'` lies in `[base, base + len)` when the chain starts at or after `base`, each list ends
by `rt'` and `rt'` is inside the room (`SeedsGaps`' own pure parts give each span's lower end). -/
theorem roInside_seedsGaps (base : BitVec 64) (len : Nat) :
    ∀ (e : BitVec 64) (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64)) (rt' : BitVec 64),
      base.toNat ≤ e.toNat → rt'.toNat ≤ base.toNat + len →
      (∀ p ∈ seeds.zip dAs, p.2.toNat + 4 * p.1.1.ds.length ≤ rt'.toNat) →
      ROInside base len (G4.P3.ClassSeeds.SeedsGaps e seeds dAs rt')
  | e, [], [], rt', h1, h2, _ => by
    simp only [G4.P3.ClassSeeds.SeedsGaps]
    exact ROInside.pure_sepConj fun he => PassRoom.roInside_roomBytes h1 (by omega)
  | e, sd :: v, dA :: ds, rt', h1, h2, h3 => by
    simp only [G4.P3.ClassSeeds.SeedsGaps]
    have hd : dA.toNat + 4 * sd.1.ds.length ≤ rt'.toNat := h3 (sd, dA) (List.mem_cons_self ..)
    have hlt := rt'.isLt
    have e' : (dA + BitVec.ofNat 64 (4 * sd.1.ds.length)).toNat = dA.toNat + 4 * sd.1.ds.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ROInside.pure_sepConj fun he => ?_
    exact (PassRoom.roInside_roomBytes h1 (by omega)).sepConj
      (roInside_seedsGaps base len _ v ds rt' (by rw [e']; omega) h2 fun p hp => h3 p (List.mem_cons_of_mem _ hp))
  | _, [], _ :: _, _, _, _, _ => by
    simp only [G4.P3.ClassSeeds.SeedsGaps]; exact ROInside.of_noRO (SepProp.NoRO.pure _)
  | _, _ :: _, [], _, _, _, _ => by
    simp only [G4.P3.ClassSeeds.SeedsGaps]; exact ROInside.of_noRO (SepProp.NoRO.pure _)

/-- A span inside the room's writable span is readable. -/
theorem room_rd {lo a : BitVec 64} {N n : Nat} (h : WrOK lo N) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ lo.toNat + N) : RdOK a n :=
  RdOK.within_wr h (by
    have e : (a - lo).toNat = a.toNat - lo.toNat := by
      have := a.isLt; have := lo.isLt
      simp only [BitVec.toNat_sub]; omega
    rw [e]; omega)

theorem ent_pick2 {P A A' B B' R : SepProp} (hA : A ⊢ A') (hB : B ⊢ B') (h : P ⊢ A ∗ (B ∗ R)) :
    P ⊢ A' ∗ (B' ∗ R) :=
  entails_trans h (sepConj_mono hA (sepConj_mono_left hB))

end ConLecheX86.Prove.F11.Drv.Pass
