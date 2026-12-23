import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsGoModel
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.Prove.Walk

variable [XHost]

omit [XHost] in
/-- A viewed free variable's index fits in 32 bits (the store's `fits`). -/
theorem rFvar_idx_lt {st : Store} (hwf : st.WF) {h : Handle} {i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have := hwf.fits h ent hent
  rw [hev] at this
  simp only [Node.fits, decide_eq_true_eq] at this
  exact this

omit [XHost] in
/-- `movl %r13d, %edx`: the low half of `r13 = d | k << 32` is `d`. -/
theorem rFvar_d {r13 : BitVec 64} {d k : Nat} (h : r13.toNat = d + k * 2 ^ 32) (hd : d < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r13)).toNat = d := by
  simp only [BitVec.toNat_setWidth, h]
  omega

omit [XHost] in
/-- `shrq $32`: the high half of `r13 = d | k << 32` is `k`. -/
theorem rFvar_k {r13 : BitVec 64} {d k : Nat} (h : r13.toNat = d + k * 2 ^ 32) (hd : d < 2 ^ 32) :
    (r13 >>> 32).toNat = k := by
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]
  omega

omit [XHost] in
/-- The text's range test `cmpq k, idx - d; jae keep` (64-bit, `idx - d` wraps below `d`) is `d ≤ idx < d + k`. -/
theorem rFvar_ult {I D K : BitVec 64} {i d k : Nat} (hI : I.toNat = i) (hD : D.toNat = d) (hK : K.toNat = k)
    (hi : i < 2 ^ 32) (hd : d < 2 ^ 32) (hk : k < 2 ^ 32) : (I - D).ult K = true ↔ (d ≤ i ∧ i < d + k) := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, hI, hD, hK]
  omega

omit [XHost] in
/-- The argument `leaq -1(%rsi,%rdx), %rdi` with `rdx = k - (idx - d)`: `c + (d + k - 1 - idx)`. -/
theorem rFvar_arg {C I D K : BitVec 64} {i d k : Nat} (hI : I.toNat = i) (hD : D.toNat = d) (hK : K.toNat = k)
    (hk : k < 2 ^ 32) (hc : C.toNat < 2 ^ 32) (hin : d ≤ i ∧ i < d + k) :
    (C + (K - (I - D)) - 1#64).toNat = C.toNat + (d + k - 1 - i) := by
  have := I.isLt
  have := D.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hI, hD, hK]
  omega

/-! ## The entry `abs_go` -/

omit [XHost] in
theorem rEntry_tag2 (v : NodeE) : tagOf (.e v) = 2 ↔ ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [tagOf]

end ConLecheX86.Prove.Walk.AbsGo
