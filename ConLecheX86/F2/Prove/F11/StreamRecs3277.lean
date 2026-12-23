import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecs3277
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamRecsCheck
open ConLecheX86.Prove.F11.StreamRecsCheckCode (code code_eq_text)

/-- **An outcome with a larger frame** (the outcome part of `Contract.Meets.refine`'s proof): `c1`'s outcome
with frame `F ∗ R` is `c2`'s with frame `R` when `c1`'s post with `F` gives `c2`'s and the results and ends do. -/
theorem outcome_frame {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {x : α} {y : β}
    {F R : SepProp} {ra : Int64} {t : MachineData}
    (hpo : ∀ s, c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s)
    (hres : ∀ s, c1.res x t.noMem s → c2.res y t.noMem s)
    (hends : ∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)
    (st : MachineState) (ho : c1.Outcome d x (F ∗ R) ra t st) : c2.Outcome d y R ra t st := by
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩,
      hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

theorem entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ fun _ hh => hh

variable [XHost] (T : TierI) (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)

/-- The old argument of a call at the u32 chunks: the same ghost, the old record. -/
def oldArgs (x : IArgs T RecsArgs32) : IArgs T RecsArgs :=
  ⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, x.rt, x.rl, x.a.toRecsArgs⟩

/-- The class predicate at one call's u32 chunks. -/
def FRat (R32 : Dgen.RO32) : Store → RO → BitVec 64 → TargetMajor → Nat → Prop :=
  fun st R m M rP => FR32 st R R32 m M rP

/-- The entry's footprint: the new one is the old one with the u32 cells beside it. -/
theorem pre_eq (nd : Nat) (x : IArgs T RecsArgs32) (t : MachineData) (R : SepProp) :
    (recsCheckIC32 T FR32 nd).pre x t ∗ R =
      (recsCheckIC T (FRat FR32 x.a.R32) nd).pre (oldArgs T x) t ∗ (Dgen.ROCells32 x.a.R32 ∗ R) := by
  simp only [recsCheckIC32, recsCheckIC, ibC, oldArgs]
  ac_rfl

/-- The return's footprint: the old post with the u32 cells is the new post. -/
theorem post_le (nd : Nat) (x : IArgs T RecsArgs32) (t s : MachineData) :
    (recsCheckIC T (FRat FR32 x.a.R32) nd).post (oldArgs T x) t s ∗ Dgen.ROCells32 x.a.R32 ⊢
      (recsCheckIC32 T FR32 nd).post x t s := by
  simp only [recsCheckIC32, recsCheckIC, ibC, oldArgs, sepExists_sepConj]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
    sepExists_elim fun rt' => ?_
  refine Entails.trans ?_ (sepExists_intro v)
  refine Entails.trans ?_ (sepExists_intro σ')
  refine Entails.trans ?_ (sepExists_intro x')
  refine Entails.trans ?_ (sepExists_intro φ')
  refine Entails.trans ?_ (sepExists_intro rt')
  exact entails_of_eq (by ac_rfl)

theorem recs32_meets_of_loop {k : Nat} (hk : XInfixAt code k) (nd nr : Nat) (hnd : 64 ≤ nd ∧ 64 + nr ≤ nd)
    (hR : (rulesCheckIC T nr).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check"))
    (hloop : ∀ (x : IArgs T RecsArgs32) (shw ow : List (BitVec 64)),
      RecsAt x.a.R x.a.sh x.a.o x.a.rcs x.a.gs shw ow → Dgen.ROAcc32 x.a.R32 →
      ∀ (R : SepProp) (ra : Int64) (t : MachineData) (g : G T),
      (cuts T (FRat FR32 x.a.R32) nd shw ow (oldArgs T x) (Dgen.ROCells32 x.a.R32 ∗ R) ra t).Region
        ((recsCheckIC T (FRat FR32 x.a.R32) nd).Outcome 0 (oldArgs T x) (Dgen.ROCells32 x.a.R32 ∗ R) ra t)
        (.loop g)) :
    (recsCheckIC32 T FR32 nd).Meets 0 (Kraken.Labels.label! "ib_stream_recs_check") := by
  intro x R ra t hcall hargs hacc _
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hcall' : Kraken.X64.SysV.Call 0 (SepProp.Satisfies ((recsCheckIC T (FRat FR32 x.a.R32) nd).pre
      (oldArgs T x) t.noMem ∗ (Dgen.ROCells32 x.a.R32 ∗ R))) ra t :=
    ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (entails_of_eq (pre_eq T FR32 nd x t.noMem R)) h) h) hm⟩
  have hmem := sysv_call_heap (by omega) hcall'
  have hargs' : (recsCheckIC T (FRat FR32 x.a.R32) nd).args (oldArgs T x) t.noMem := hargs
  have hacc' : (recsCheckIC T (FRat FR32 x.a.R32) nd).acc (oldArgs T x) t.noMem :=
    ⟨hacc.1, hacc.2.1, hacc.2.2.1.1, hacc.2.2.2⟩
  obtain ⟨-, -, ⟨-, -, hrin, -⟩, -⟩ := id hargs'
  obtain ⟨shw, ow, hrin⟩ := hrin
  have hruns := (cuts T (FRat FR32 x.a.R32) nd shw ow (oldArgs T x) (Dgen.ROCells32 x.a.R32 ∗ R) ra t).runs_label
    (fun
      | .entry => r_entry T (FRat FR32 x.a.R32) hk nd hnd.1 shw ow (oldArgs T x) hrin _ ra t
      | .loop g => hloop x shw ow hrin hacc.2.2.1.2 R ra t g
      | .rules g => r_rules T (FRat FR32 x.a.R32) hk nd nr hnd.2 hR shw ow (oldArgs T x) hrin _ ra t g
      | .len g => r_len T (FRat FR32 x.a.R32) hk nd hnd.1 shw ow (oldArgs T x) hrin _ ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs', hacc'⟩ hmem
  exact eventually_weaken _ _ _ _ (outcome_frame (fun s => post_le T FR32 nd x t.noMem s) (fun _ h => h)
    (fun _ _ h => h)) hruns

end ConLecheX86.F2.Prove.F11.StreamRecs3277
