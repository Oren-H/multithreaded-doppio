import ConLecheX86.Prove.F9.PinsC.ReducePinCuts
import ConLecheX86.Prove.F9.PinsC.ReducePinModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt)

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

variable [XHost] (A : ArmsI)

/-! ## Two small facts about the store -/

/-- A handle whose node is a term node holds an entry. -/
theorem rpid_node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent := by
  unfold Store.viewE? at hv
  split at hv
  · rename_i hn
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
    exact ⟨ent, hent⟩
  all_goals exact absurd hv (by simp)

/-- A handle a term decodes at holds a node. -/
theorem rpid_node_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ ent, st.nodes[h]? = some ent := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE, hv] at hd; simp at hd
  | some v => exact rpid_node_of_viewE hv

theorem rpid_liftC {C : CoreI} {α : Type} {m : WM C.CS α} (σ : DS C) {a : α} {c' : C.CS}
    (h : m σ.core = .ok (a, c')) : liftC C m σ = .ok (a, { σ with core := c' }) := by
  unfold liftC; rw [h]

/-- Two steps that keep everything but the core, composed. -/
theorem rpid_core_trans {C : CoreI} {σ0 σ σ' : DS C} (h1 : σ = { σ0 with core := σ.core })
    (h2 : σ' = { σ with core := σ'.core }) : σ' = { σ0 with core := σ'.core } := by
  rw [h2, h1]

theorem rpid_ne_of_beq_false {a b : BitVec 32} (h : (a == b) = false) : a ≠ b := by
  intro e; subst e; simp at h

/-- **The stack area below the entry's `rsp`** as the callee's area, the call's return cell and the three pushes
(`r` is the region's `rsp`, the entry's less 24). -/
theorem rpid_area (lo r : BitVec 64) (h : lo.toNat + 32 ≤ (r + 24#64).toNat) :
    memRegion lo ((r + 24#64).toNat - lo.toNat) =
      memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ (memRegion (r - 8#64) 8 ∗ (memRegion r 8 ∗
        (memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8))) := by
  have e0 : r + 24#64 - BitVec.ofNat 64 32 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [stack_split lo (r + 24#64) 32 h, e0]
  rw [show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have a1 : r - 8#64 + BitVec.ofNat 64 8 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1, a3]

/-! ## The region -/

section Regions

variable {A} {k : Nat} (hk : XInfixAt code k) {T : Tables} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

end Regions

end ConLecheX86.Prove.F9.PinsC.ReducePin
