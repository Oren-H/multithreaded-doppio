import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 RO InRO)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The cells and the access fact -/

/-- BLOCK as one chunk: the chunks' cells ARE `Blk.cells`. -/
theorem zROCells_blk (b : Blk) : ROCells [(b.bb, b.bw)] = b.cells := by
  simp [ROCells, Blk.cells]

/-- BLOCK as one chunk: readable. -/
theorem zROAcc_blk [XHost] (b : Blk) (h : b.acc) : ROAcc [(b.bb, b.bw)] := ⟨h, trivial⟩

/-! ## A run of words read back from the one chunk -/

theorem zlen_dt (ws : List (BitVec 64)) (l k : Nat) (h : l + k ≤ ws.length) :
    ((ws.drop l).take k).length = k := by
  simp only [List.length_take, List.length_drop]
  omega

theorem zgetD_dt (ws : List (BitVec 64)) (l k i : Nat) (hi : i < k) :
    ((ws.drop l).take k).getD i 0#64 = ws.getD (l + i) 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD,
    getD_drop']

theorem zu32_dt (ws : List (BitVec 64)) (l k i : Nat) (hi : i / 2 < k) :
    (u32At ((ws.drop l).take k) i).toNat = ConLecheX86.Prove.F1.Decl.u32At ws l i := by
  have hg := zgetD_dt ws l k (i / 2) hi
  unfold u32At ConLecheX86.Prove.F1.Decl.u32At
  split
  · rename_i h
    simp only [lo32, hg, BitVec.toNat_setWidth, h, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · rename_i h
    have h1 : i % 2 = 1 := by omega
    simp only [hi32, hg, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, h1, Nat.mul_one]

/-! ## The level-parameter list -/

/-- **The bridge**: a level-parameter list of BLOCK at `L` is a counted u32 list at
`L` in the one-chunk read-only view of BLOCK. The only premise beyond `Blk.LpsL` is
`b.top ≤ b.bw.length` (`RbA.regs`). -/
theorem zLpsIn_of_LpsL (b : Blk) (L : BitVec 64) (lps : List Handle)
    (htop : b.top ≤ b.bw.length) (h : b.LpsL L lps) : LpsIn [(b.bb, b.bw)] L lps := by
  unfold Blk.LpsL ConLecheX86.Prove.F1.Decl.LpsAt ConLecheX86.Prove.F1.Decl.lpsWords at h
  obtain ⟨l, hL, hbt, hcnt, hel⟩ := h
  have hk : l + (lps.length + 2) / 2 ≤ b.bw.length := by omega
  have hlw : ((b.bw.drop l).take ((lps.length + 2) / 2)).length = (lps.length + 2) / 2 :=
    zlen_dt b.bw l ((lps.length + 2) / 2) hk
  have hin : InRO [(b.bb, b.bw)] L ((b.bw.drop l).take ((lps.length + 2) / 2)) := by
    unfold InRO
    refine ⟨(b.bb, b.bw), by simp, l, hL, ?_, ?_⟩
    · show l + ((b.bw.drop l).take ((lps.length + 2) / 2)).length ≤ b.bw.length
      rw [hlw]; exact hk
    · show (b.bw.drop l).take ((lps.length + 2) / 2)
        = (b.bw.drop l).take (((b.bw.drop l).take ((lps.length + 2) / 2)).length)
      rw [hlw]
  unfold LpsIn LpsAt
  refine ⟨(b.bw.drop l).take ((lps.length + 2) / 2), hin, hlw, ?_, fun j hj => ?_⟩
  · exact (zu32_dt b.bw l ((lps.length + 2) / 2) 0 (by omega)).trans hcnt
  · exact (zu32_dt b.bw l ((lps.length + 2) / 2) (j + 1) (by omega)).trans (hel j hj)

end ConLecheX86.F2.Prove.F11.Blk.RbTail
