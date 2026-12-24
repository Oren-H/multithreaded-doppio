import ConLecheX86.F2.Prove.F11.Blk.TailSmall2
import ConLecheX86.F2.Prove.F11.Blk.TailFlags2
import ConLecheX86.F2.Prove.F11.Blk.TailLpsBridge2
import ConLecheX86.F2.Prove.F11.Blk.TailLpsLive2
import ConLecheX86.F2.Prove.F11.Blk.TailRoHalves2
import ConLecheX86.F2.Prove.F11.Blk.TailRoShare2
import ConLecheX86.F2.Prove.F11.Blk.TailZLps2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Blk.TailZRun2
import ConLecheX86.F2.Prove.F11.Blk.TailZCg2
import ConLecheX86.Prove.F11.Leaf.FieldSortsModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Env.Halves (length_halves)
open ConLecheX86.Prove.Env.Halves renaming halves → halvesE
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo ipOf mSort mElim mRecs)

theorem zPutWHalves (x : BitVec 64) (n : Nat) (_hn : n < 2 ^ 32) :
    putW x 0 Width.W32 (BitVec.ofNat 32 n) = halves n (BitVec.setWidth 32 (x >>> 32)).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW x 0 Width.W32 _ (by decide)]
  simp only [halves, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show Width.bytes Width.W32 = 4 from rfl,
    show Width.bits Width.W32 = 32 from rfl, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one,
    Nat.zero_add, Nat.reduceMul]
  have hx := x.isLt
  omega

theorem zSatMono {P Q : SepProp} {m : Mem 64} (hE : P ⊢ Q) : m ⊨ P → m ⊨ Q
  | ⟨hp, hP, hk⟩ => ⟨hp, hE _ hP, hk⟩

theorem zOrLarge (ip : Bool) :
    (BitVec.ofNat 64 (bitsOf false ip false) ||| 1#64) = BitVec.ofNat 64 (bitsOf true ip false) := by
  cases ip <;> (simp only [bitsOf, if_pos, if_neg, Bool.false_eq_true]; decide)

end ConLecheX86.F2.Prove.F11.Blk.RbTail
