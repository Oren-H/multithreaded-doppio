import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.NestSt.WalkSt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.NestSt
open ConLecheX86.Prove.F11.NestState.Code (code)

/-! ## Small facts -/

theorem rm_bind_ok {α β : Type} {m : RM α} {f : α → RM β} {σ σ₁ : RState} {v : α} (h : m σ = .ok (v, σ₁)) :
    (m >>= f) σ = f v σ₁ := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = _
  rw [h]; rfl

theorem pure_sep_of {φ : Prop} (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  rw [pure_sepConj]
  cases P
  congr
  funext h
  exact propext ⟨fun x => x.2, fun x => ⟨hφ, x⟩⟩

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem any_drop {m : Mem 64} {F R X : SepProp} (h : F ⊢ R ∗ X) (hm : m ⊨ anyHeap ∗ F) : m ⊨ anyHeap ∗ R :=
  any_absorb (Satisfies.mono (sepConj_mono_right (X86WP.Heap.Entails.trans h
    (X86WP.Heap.Entails.of_eq (sepConj_comm R X)))) hm)

/-- The answer's fact `⌜φ⌝` in front of the room's new bytes, at the return. -/
theorem sat_pure_out {m : Mem 64} {A B C D E F G R : SepProp} {φ : Prop} (hφ : φ)
    (hm : m ⊨ A ∗ ((B ∗ C ∗ D ∗ E ∗ F ∗ G) ∗ R)) : m ⊨ A ∗ ((B ∗ C ∗ D ∗ E ∗ (⌜φ⌝ ∗ F) ∗ G) ∗ R) := by
  rw [pure_sep_of hφ]; exact hm

/-! ## The cut table: the entry only -/

inductive Cut | entry

variable [XHost] (T : TierI)

def cuts (a : IArgs T WSArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_nest_walk_stack"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (walkStackC T).args a s ∧ (walkStackC T).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((walkStackC T).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

end ConLecheX86.F2.Prove.F11.NestSt.WalkSt

namespace ConLecheX86.F2.Prove.F11.NestSt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open ConLecheX86.F2.Prove.F11.NestSt.WalkSt

variable [XHost]

end ConLecheX86.F2.Prove.F11.NestSt
