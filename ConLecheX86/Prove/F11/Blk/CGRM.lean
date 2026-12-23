import ConLecheX86.Prove.F11.Blk.CGLem
import ConLecheX86.Prove.F11.Blk.CGRSt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

omit [XHost] in
/-- The room after the member array: `top + round8 (4 nC)` still satisfies the room's invariant (both ends
8-aligned, so `4 nC ≤ lim - top` gives `round8 (4 nC) ≤ lim - top`). -/
theorem cg_room2 {base top lim : BitVec 64} {n : Nat} (h : IbRoomOK base top lim)
    (hn : 4 * n ≤ lim.toNat - top.toNat) : IbRoomOK base (top + BitVec.ofNat 64 (round8 (4 * n))) lim := by
  have h1 := h.le1
  have h2 := h.le2
  have h3 := h.al_top
  have h4 := h.al_lim
  have hl := lim.isLt
  have hr : round8 (4 * n) ≤ lim.toNat - top.toNat := by simp only [round8]; omega
  have hr8 : round8 (4 * n) % 8 = 0 := by simp only [round8]; omega
  have ht : (top + BitVec.ofNat 64 (round8 (4 * n))).toNat = top.toNat + round8 (4 * n) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * n)) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [ht]; omega, by rw [ht]; omega, by rw [ht]; omega, h4⟩

end ConLecheX86.Prove.F11.Blk
