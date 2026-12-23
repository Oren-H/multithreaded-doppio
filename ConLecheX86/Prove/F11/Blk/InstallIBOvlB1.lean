import ConLecheX86.Prove.F11.Blk.IndAsmIface
import ConLecheX86.Prove.F11.Blk.CapsLive

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

set_option linter.unusedSectionVars false

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk
open ConLecheX86.Prove.F11.Blk.IIns.Asm

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

theorem ovlb1_bump_ok {Inst : IndCtx RState} {v : Unit} {σ σ' : RState}
    (h : (@bumpLGen RState Inst) σ = .ok (v, σ')) : σ' = @IndCtx.bumpGen RState Inst σ := by
  change Except.ok ((), @IndCtx.bumpGen RState Inst σ) = Except.ok (v, σ') at h
  cases h; rfl

/-- A pure fact in the fourth factor of the callee's records. -/
theorem ovlb1_sat_pure_r4 {φ : Prop} {A B C D G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ D ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- The same, in front of a `wpS`. -/
theorem ovlb1_wpS_pure_r4 {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B C D G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ D ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := ovlb1_sat_pure_r4 hm; h hφ m hm'

end ConLecheX86.Prove.F11.Blk.IIns
