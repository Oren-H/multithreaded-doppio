import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Env.BlockFold
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Store (fld)
open ConLecheX86.Prove.Env ConLecheX86.Prove.Env.LitRes ConLecheX86.Prove.Env.Block

namespace ConLecheX86.Prove.Env.InstallBlock

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The contract -/

/-- The ghost values of a call: the arena words, the H cells, the word at `S + 704`, ENV's base and words, the
first CREC's word offset and the number of CRECs. -/
structure Args where
  ws : List (BitVec 64)
  hs : List (BitVec 32)
  lr : BitVec 64
  eb : BitVec 64
  ews : List (BitVec 64)
  j0 : Nat
  n : Nat

/-- The CREC offsets of the block. -/
def Args.offs (x : Args) : List Nat := chainOffs x.ews x.j0 x.n

variable [XHost]

/-! ## Cuts -/

inductive Cut | entry | loop

/-- The grant of `dg + 16` bytes below the entry `rsp` `r`: the pad word, the call's return slot, the callee's
grant. -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

end ConLecheX86.Prove.Env.InstallBlock
