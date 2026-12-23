import ConLecheX86.Prove.F11.TierLendXW
import ConLecheX86.Prove.F11.Blk.IndDeclSmall
import ConLecheX86.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.Blk.Install
import ConLecheX86.Prove.F11.Blk.InstallOvl
import ConLecheX86.Prove.F11.RoomArm

open Kraken.X64

namespace ConLecheX86.Prove.F11.Blk

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

/-- **A written word record as the room span its words cover.** The owned lift (`region_of_words64_span`)
followed by `memRegion_span`; `RoomBytes` is the weaker of the two, so this direction is free and the caller
never has to say whether the bytes were frozen. -/
theorem words64_room_span (a b : BitVec 64) (ws : List (BitVec 64))
    (hb : b.toNat - a.toNat = 8 * ws.length) (hw : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ RoomBytes a (b.toNat - a.toNat) :=
  entails_trans (region_of_words64_span a b ws hb hw) (memRegion_span a b)

theorem pay_q_span (q r2 : BitVec 64) (qws : List (BitVec 64))
    (hb : r2.toNat - q.toNat = 8 * qws.length) (hw : 8 * qws.length ≤ 2 ^ 64) :
    (q ↦₆₄* qws) ⊢ RoomBytes q (r2.toNat - q.toNat) :=
  words64_room_span q r2 qws hb hw

theorem pay_install_span {dl top : BitVec 64} {dws rws : List (BitVec 64)} {W' : WR}
    (hlay : WRLay (dl + BitVec.ofNat 64 (8 * dws.length)) W' rws)
    (htot : dl.toNat + 8 * dws.length + 8 * rws.length = top.toNat) :
    (dl ↦₆₄* dws) ∗ WRCells W' ⊢ RoomBytes dl (top.toNat - dl.toNat) := by
  have htoplt := top.isLt
  have hmid : (dl + BitVec.ofNat 64 (8 * dws.length)).toNat = dl.toNat + 8 * dws.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 8 * dws.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [← wrLay_cells W' _ rws hlay]
  refine entails_trans
    (sepConj_mono
      (words64_room_span dl (dl + BitVec.ofNat 64 (8 * dws.length)) dws (by omega) (by omega))
      (words64_room_span (dl + BitVec.ofNat 64 (8 * dws.length)) top rws (by omega) (by omega)))
    (roomBytes_seq (by omega) (by omega))

end ConLecheX86.Prove.F11.Blk
