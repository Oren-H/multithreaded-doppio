import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockStandsExt2
import ConLecheX86.F2.Prove.F11.Blk.TailFlags2
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.F1.ApplyLN
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE FuelCell LimitCell TowerCell)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo mSort mElim mRecs ipOf
  parts_len)

namespace SmallAux

theorem putW_halves (x : BitVec 64) (n : Nat) (_hn : n < 2 ^ 32) :
    putW x 0 Width.W32 (BitVec.ofNat 32 n) = halves n (BitVec.setWidth 32 (x >>> 32)).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW x 0 Width.W32 _ (by decide)]
  simp only [halves, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show Width.bytes Width.W32 = 4 from rfl,
    show Width.bits Width.W32 = 32 from rfl, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one,
    Nat.zero_add, Nat.reduceMul]
  have hx := x.isLt
  omega

/-- The low half of `halves lo hi` is `lo`. -/
theorem lo_halves (lo hi : Nat) (h : lo < 2 ^ 32) :
    (BitVec.setWidth 32 (halves lo hi)).toNat = lo := by
  simp only [halves, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The high half of `halves lo hi` is `hi`. -/
theorem hi_halves (lo hi : Nat) (h : hi < 2 ^ 32) :
    (BitVec.setWidth 32 (halves lo hi >>> 32)).toNat = hi := by
  simp only [halves, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The one cut of this block: the state at its label. -/
inductive SCut | here

section Region

variable [XHost] (T : TierI) (nd : Nat)

/-- The one-cut table of the block at `ib_read_block__small`. -/
def scuts (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (cv : CValH)
    (sv lvls : Handle) (eq : Option Bool) (groups : List (List (CValH × Nat))) (recsL : List RecShape)
    (cw : List (BitVec 64)) : Cuts SCut where
  lab | .here => "ib_read_block__small"
  pre | .here => fun s => Psmall T nd a t s g cv sv lvls eq groups recsL cw
  mem | .here => fun s => SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq) false)) g)
  meas | .here => fun _ => 0

end Region

end SmallAux

end ConLecheX86.F2.Prove.F11.Blk.RbTail
