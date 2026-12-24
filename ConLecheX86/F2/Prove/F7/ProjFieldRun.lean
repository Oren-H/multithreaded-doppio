import ConLecheX86.F2.Prove.F7.ProjFieldCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

section
variable [XHost] {V : KView} {n : Nat} {x : KArgs V PA} {t s : MachineData} {q : Pf} {g : St V}

omit [XHost] in
theorem zx {r : BitVec 64} {v : Nat} (h : r.toNat = v) (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]; omega

omit [XHost] in
theorem zx32 (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  have := w.isLt
  rw [BitVec.toNat_setWidth]; omega

omit [XHost] in
/-- An argument of the list is live. -/
theorem live_getD {st st' : Store} {L : List Handle} (h : ∀ v ∈ L, LiveE st v) (hX : st.Ext st') {m i : Nat} (hi : i < (L.drop m).length) :
    LiveE st' ((L.drop m).getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact (h _ (List.mem_of_mem_drop (List.getElem_mem hi))).ext hX

end

section
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle)
  (R : SepProp) (ra : Int64) (t : MachineData)
include hk

end

end ConLecheX86.F2.Prove.F7.ProjField
