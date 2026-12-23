import ConLecheX86.Prove.F11.G0.FvarGoC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0.FvarRangeCode ConLecheX86.Prove.F11.G0.Fvar

variable [XHost]

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

omit [XHost] in
theorem bit8_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 256#32).toNat = fld w 8 1 * 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (256#32).toNat = (2 ^ 1 - 1) <<< 8 by decide, and_mask]
  unfold fld
  omega

omit [XHost] in
/-- `testl $256` not zero: the bit F_FVAR is set. -/
theorem bit8_set {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = false) : fld w 8 1 = 1 := by
  have e := bit8_toNat w
  have h' : BitVec.setWidth 32 w &&& 256#32 ≠ 0#32 := by simpa using h
  have : (BitVec.setWidth 32 w &&& 256#32).toNat ≠ 0 := fun h0 => h' (BitVec.eq_of_toNat_eq h0)
  have hlt : fld w 8 1 < 2 := by unfold fld; omega
  omega

omit [XHost] in
/-- `testl $256` zero: the bit F_FVAR is clear. -/
theorem bit8_clr {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : fld w 8 1 ≠ 1 := by
  have e := bit8_toNat w
  rw [h] at e
  simp at e
  omega

omit [XHost] in
/-- The tag tests all failed (not 2, 5, 6, 7, 8, 11): a leaf other than `fvar`, range 0. -/
theorem leaf_zero {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) {c : Nat}
    (htag : tagOf (.e v) = c) (h2 : c ≠ 2) (h5 : c ≠ 5) (h6 : c ≠ 6) (h7 : c ≠ 7) (h8 : c ≠ 8) (h11 : c ≠ 11) :
    fvP st h = 0 := by
  subst htag
  apply fvP_leaf hv <;> intros <;> rintro rfl <;> simp [tagOf] at *

/-- `xn h`: a fact of a stepped state (a record literal) from the same fact of the cut's state. -/
macro "fxn " h:term : tactic => `(tactic| first | (xnormt; exact $h) | exact $h)

macro "fcutm " j:term : tactic =>
  `(tactic| refine X86WP.Loop.exit_cut $j rfl (fun $(Lean.mkIdent `m) $(Lean.mkIdent `hm) => ⟨?_, ?_, ?_⟩))

open Lean Elab Tactic Meta in
/-- `fexact h`: close the goal with `h` only when its type IS the goal. -/
elab "fexact " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Term.elabTerm h none
  let ty ← instantiateMVars (← inferType e)
  let tgt ← instantiateMVars (← g.getType)
  if ty.consumeMData == tgt.consumeMData then
    g.assign e; replaceMainGoal []
  else throwError "fexact: the types differ:{indentExpr ty}\nand the goal{indentExpr tgt}"

/-- `fxs h`: `xnormt`, then `h` must be the goal syntactically. -/
macro "fxs " h:term : tactic => `(tactic| (xnormt; fexact $h))

end ConLecheX86.Prove.F11.G0.FvarGo

namespace ConLecheX86.Prove.F11.G0.FvarGo
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0.FvarRangeCode ConLecheX86.Prove.F11.G0.Fvar
variable [XHost]

omit [XHost] in
/-- The slot address of kind 7 as one offset from the area's base (`addq %rbx, %rcx`, `rbx = wbase + 7·2^20`). -/
theorem slot7 (wbase key : BitVec 64) :
    wbase + 7340032#64 + BitVec.ofNat 64 (16 * slotOf key) = wbase + BitVec.ofNat 64 (16 * slotOf key + 7340032) := by
  rw [BitVec.add_assoc, show (7340032#64 : BitVec 64) = BitVec.ofNat 64 7340032 from rfl, BitVec.ofNat_add_ofNat,
    Nat.add_comm 7340032]

omit [XHost] in
theorem off_eq (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) : (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

end ConLecheX86.Prove.F11.G0.FvarGo
