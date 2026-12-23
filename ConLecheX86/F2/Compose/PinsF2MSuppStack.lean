import ConLecheX86.F2.Walk.Support
import ConLecheX86.F2.Entries.Bridge
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DeclIface

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp supp_memRegion toNat_eq_add_sub)

namespace ConLecheX86.F2.Compose.PinsM.SuppStack

/-- **The arithmetic, over plain atoms**: with the work block `[w, w + wlen)` inside `2 ^ 64`, the pad `P` below
`2 ^ 21` and `P + 2 MiB ≤ wlen`, and the stack area `[w + P + c, w + P + hi - 8)` with `c + 8 ≤ hi < wlen - P`,
every address of the area lies in the work block. -/
theorem stack_in_block (w P x : BitVec 64) (wlen c hi : Nat)
    (hp : P.toNat < 2 ^ 21) (hB : P.toNat + 2097152 ≤ wlen) (hS : w.toNat + wlen ≤ 2 ^ 64)
    (hc : c + 8 ≤ hi) (hlt : hi < wlen - P.toNat)
    (hx : (x - (w + P + BitVec.ofNat 64 c)).toNat <
      ((w + P + BitVec.ofNat 64 hi) - 8#64).toNat - (w + P + BitVec.ofNat 64 c).toNat) :
    InBlock w wlen x.toNat := by
  have hw := w.isLt
  have hwP : (w + P).toNat = w.toNat + P.toNat := by
    rw [BitVec.toNat_add]; omega
  have hlo : (w + P + BitVec.ofNat 64 c).toNat = w.toNat + P.toNat + c := by
    rw [BitVec.toNat_add, hwP, BitVec.toNat_ofNat]
    have hc64 : c < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hc64]; omega
  have hhi : (w + P + BitVec.ofNat 64 hi).toNat = w.toNat + P.toNat + hi := by
    rw [BitVec.toNat_add, hwP, BitVec.toNat_ofNat]
    have hh64 : hi < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hh64]; omega
  have htop : ((w + P + BitVec.ofNat 64 hi) - 8#64).toNat = w.toNat + P.toNat + hi - 8 := by
    rw [BitVec.toNat_sub, hhi]
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h8]; omega
  have hx2 := toNat_eq_add_sub x (w + P + BitVec.ofNat 64 c)
  rw [htop, hlo] at hx
  rw [hlo] at hx2
  exact ⟨P.toNat + c + (x - (w + P + BitVec.ofNat 64 c)).toNat, by omega, by omega⟩

/-- **A word below the stack area**: under the hypotheses of `stack_in_block`, a word at `w + P + off` with
`off + 8 ≤ c` lies wholly below the area, so every address of the area is at least eight bytes past it (no wrap). -/
theorem stack_off (w P x : BitVec 64) (wlen c hi off : Nat)
    (hp : P.toNat < 2 ^ 21) (hB : P.toNat + 2097152 ≤ wlen) (hS : w.toNat + wlen ≤ 2 ^ 64)
    (hc : c + 8 ≤ hi) (hlt : hi < wlen - P.toNat) (hoff : off + 8 ≤ c)
    (hx : (x - (w + P + BitVec.ofNat 64 c)).toNat <
      ((w + P + BitVec.ofNat 64 hi) - 8#64).toNat - (w + P + BitVec.ofNat 64 c).toNat) :
    8 ≤ (x - (w + P + BitVec.ofNat 64 off)).toNat := by
  have hw := w.isLt
  have hwP : (w + P).toNat = w.toNat + P.toNat := by
    rw [BitVec.toNat_add]; omega
  have hlo : (w + P + BitVec.ofNat 64 c).toNat = w.toNat + P.toNat + c := by
    rw [BitVec.toNat_add, hwP, BitVec.toNat_ofNat]
    have hc64 : c < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hc64]; omega
  have hof : (w + P + BitVec.ofNat 64 off).toNat = w.toNat + P.toNat + off := by
    rw [BitVec.toNat_add, hwP, BitVec.toNat_ofNat]
    have ho64 : off < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt ho64]; omega
  have hhi : (w + P + BitVec.ofNat 64 hi).toNat = w.toNat + P.toNat + hi := by
    rw [BitVec.toNat_add, hwP, BitVec.toNat_ofNat]
    have hh64 : hi < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hh64]; omega
  have htop : ((w + P + BitVec.ofNat 64 hi) - 8#64).toNat = w.toNat + P.toNat + hi - 8 := by
    rw [BitVec.toNat_sub, hhi]
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h8]; omega
  have hx2 := toNat_eq_add_sub x (w + P + BitVec.ofNat 64 c)
  rw [htop, hlo] at hx
  rw [hlo] at hx2
  have hxv : x.toNat = w.toNat + P.toNat + c + (x - (w + P + BitVec.ofNat 64 c)).toNat := by
    rw [hx2]; apply Nat.mod_eq_of_lt; omega
  rw [BitVec.toNat_sub, hof, hxv]
  omega

end ConLecheX86.F2.Compose.PinsM.SuppStack

/-! ## The axioms of what this file adds -/
