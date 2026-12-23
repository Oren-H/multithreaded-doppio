import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.M3b.Infer
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F9.ESort

/-! ## The model side -/

/-- **The model's run once `whnf` returned** `w` in the state `σ1`: the view of `w` decides. -/
theorem ensureSortH_run {k : KnotH} {d : Nat} {e w : H} {σ σ1 : RState}
    (hw : k.whnf d e σ = .ok (w, σ1)) :
    ensureSortH k d e σ = (match σ1.store.viewE? w with
      | some (.sort u) => .ok (u, σ1)
      | some _ => .error (Stop.ofError (.invalid "expected a sort"))
      | none => .error .exhausted) := by
  simp only [ensureSortH, bind, StateT.bind, hw, Except.bind]
  cases hv : σ1.store.viewE? w with
  | none => simp [viewE, hv, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
      throwThe, MonadExceptOf.throw, StateT.lift, Except.pure, Pure.pure]
  | some v =>
    cases v <;> simp [viewE, hv, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
      throwThe, MonadExceptOf.throw, StateT.lift, Except.pure, Pure.pure, failE, StateT.pure]

/-- `whnf` gave a sort: the answer is its level handle, in the state `whnf` left. -/
theorem ensureSortH_sort {k : KnotH} {d : Nat} {e w u : H} {σ σ1 : RState}
    (hw : k.whnf d e σ = .ok (w, σ1)) (hv : σ1.store.viewE? w = some (.sort u)) :
    ensureSortH k d e σ = .ok (u, σ1) := by
  rw [ensureSortH_run hw, hv]

theorem anyFrame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem anyAbsorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact anyFrame hm

/-! ## The contract -/

/-- A live level node. -/
def LiveL (st : Store) (h : Handle) : Prop := (st.viewL? h).isSome

def resL (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveL σ'.store v

/-- The signature of `ensure_sort(rdi e, rsi d) → rax u`. -/
abbrev sigES : KSig HD Handle := { regs := HD.regs, res := resL, need := 16 }

variable (V : KView) (K : EnvV → Nat → Bool → KnotH)

section Machine

variable [XHost]

end Machine

end ConLecheX86.Prove.F9.ESort
