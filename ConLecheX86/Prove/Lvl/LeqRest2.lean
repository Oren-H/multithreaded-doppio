import ConLecheX86.Prove.Lvl.LeqFacts
import ConLecheX86Text.Lvl1
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.Lvl.LeqSplit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC ConLecheX86.Prove.Lvl.LeqModel

namespace ConLecheX86.Prove.Lvl.Leq

/-! ## Facts of the arms -/

/-- The children of a decoding `max` node decode. -/
theorem rest2_dec_max {st : Store} {h a b : Handle} (hv : st.viewL? h = some (.max a b))
    (hd : (st.decodeL h).isSome) :
    @LT.lt Nat instLTNat a h ∧ @LT.lt Nat instLTNat b h ∧ (st.decodeL a).isSome ∧ (st.decodeL b).isSome := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 hd
  have hi := decodeL_inv hL
  cases L with
  | zero => rw [hv] at hi; cases hi
  | succ u => obtain ⟨_, hv', _⟩ := hi; rw [hv] at hv'; cases hv'
  | max l1 l2 =>
    obtain ⟨a', b', hv', ha, hb, hda, hdb⟩ := hi
    rw [hv] at hv'
    simp only [Option.some.injEq, NodeL.max.injEq] at hv'
    obtain ⟨rfl, rfl⟩ := hv'
    exact ⟨ha, hb, by rw [hda]; rfl, by rw [hdb]; rfl⟩
  | imax l1 l2 => obtain ⟨_, _, hv', _⟩ := hi; rw [hv] at hv'; cases hv'
  | param p => obtain ⟨_, hv', _⟩ := hi; rw [hv] at hv'; cases hv'

/-- An `LArg` of a state stays one in a state whose store extends it. -/
theorem rest2_larg_ext {σ σ' : RState} {r : BitVec 64} (hx : σ.store.Ext σ'.store) (h : LArg σ r) : LArg σ' r := by
  obtain ⟨h32, hd⟩ := h
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 hd
  exact ⟨h32, by rw [decodeL_ext hx hL]; rfl⟩

/-- The code of an answer is `1` exactly for `some true`. -/
theorem rest2_ocode_one {o : Option Bool} (h : ocode o = 1) : o = some true := by
  rcases o with _ | _ | _ <;> simp_all [ocode]

/-- The code of an answer is `0` exactly for `some false`. -/
theorem rest2_ocode_zero {o : Option Bool} (h : ocode o = 0) : o = some false := by
  rcases o with _ | _ | _ <;> simp_all [ocode]

theorem rest2_ocode_lt (o : Option Bool) : ocode o < 3 := by
  rcases o with _ | _ | _ <;> simp [ocode]

theorem rest2_zx (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = w.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]; omega

/-- The 32-bit view of `rax` when `rax` holds an answer's code. -/
theorem rest2_eax {w : BitVec 64} {o : Option Bool} (h : w.toNat = ocode o) :
    (BitVec.setWidth 32 w).toNat = ocode o := by
  have := rest2_ocode_lt o
  simp only [BitVec.toNat_setWidth]; omega

variable [XHost]

/-! ## `.rest .ml`: the left level a `max` -/

/-! ## `.rest .rm`: the right level a `max`, the left a parameter or zero -/

end ConLecheX86.Prove.Lvl.Leq
