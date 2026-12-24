import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche

namespace ConLecheX86.Prove.F7.Arm

/-- The handle in slot `j` of the H area. -/
abbrev slotH (hs : List (BitVec 32)) (j : Nat) : Nat := (hs.getD j 0#32).toNat

/-- `h` is the const node `const w []` of the well-known name `w` (the node bi_init pins). -/
def PinnedConst (st : Store) (fe : EnvV) (w : WkN) (h : Nat) : Prop :=
  ∃ n0, st.viewE? h = some (.const (fe.wk.get w) n0) ∧ st.viewLs? n0 = some []

/-- An `Option Bool` answer in `rax`: 0 / 1 for `some false` / `some true`, 2 for `none`. -/
def obCode : Option Bool → Nat
  | some b => b.toNat
  | none => 2

def resOB (v : Option Bool) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = obCode v

theorem obCode_some (b : Bool) : obCode (some b) = b.toNat := rfl
theorem resOB_iff {v : Option Bool} {σ : RState} {s : MachineData} :
    resOB v σ s ↔ s.regs.rax.toBitVec.toNat = obCode v := Iff.rfl

/-! ## The ends of an `rmC` contract -/

variable {V : KView}

section Ends

variable [XHost]

end Ends

/-! ## Model facts -/

/-- The node of a handle whose `viewE?` is some. -/
theorem node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
  unfold Store.viewE? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    refine ⟨ent, rfl, ?_⟩
    simp only [hn, Option.map_some] at hv
    split at hv
    · rename_i w hw; cases hv; simpa using hw
    · cases hv

end ConLecheX86.Prove.F7.Arm
