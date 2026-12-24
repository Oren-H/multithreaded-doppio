import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16

namespace ConLecheX86.F2.Prove.F1.FrParseC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.FrParseC16
variable {V : Tables2} {W : RestView} [XHost]

/-! ## The frame -/

omit [XHost] in
/-- The 8 bytes of padding, the call's return slot and the callee's grant `dc`, below the four pushed words. -/
theorem grant_fh (r : BitVec 64) (dc : Nat) (hd : dc + 16 < 2 ^ 64) :
    memRegion (r + 8#64 - BitVec.ofNat 64 (dc + 16)) (dc + 16) =
      memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc) := by
  rw [region_top_split (n := 8) (by lia) hd, show dc + 16 - 8 = dc + 8 by lia,
    show r + 8#64 - BitVec.ofNat 64 8 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r) (n := 8) (by lia) (by lia), show dc + 8 - 8 = dc by lia]

omit [XHost] in
/-- The frame's grant of `dc + 48` bytes below the entry `rsp` `r + 40`, as the cuts hold it. -/
theorem grant_frame_fh (r : BitVec 64) (dc : Nat) (hd : dc + 48 < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 (dc + 48)) (dc + 48) =
      memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗
        (memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc))))) := by
  rw [region_top_split (n := 8) (by lia) hd, show dc + 48 - 8 = dc + 40 by lia,
    show r + 40#64 - BitVec.ofNat 64 8 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r + 32#64) (n := 8) (by lia) (by lia), show dc + 40 - 8 = dc + 32 by lia,
    show r + 32#64 - BitVec.ofNat 64 8 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r + 24#64) (n := 8) (by lia) (by lia), show dc + 32 - 8 = dc + 24 by lia,
    show r + 24#64 - BitVec.ofNat 64 8 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r + 16#64) (n := 8) (by lia) (by lia), show dc + 24 - 8 = dc + 16 by lia,
    show r + 16#64 - BitVec.ofNat 64 8 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    grant_fh r dc (by lia)]

omit [XHost] in
/-- The byte the scan compares, as the stream's byte at `a`. -/
theorem byte_lf_fh {B : List (BitVec 8)} {a : Nat} (ha : a < B.length)
    (h : wordOfBytes Width.W8 (List.take 1 (List.drop a B)) = 10#8) : B[a]? = some 0x0A#8 := by
  rw [List.getElem?_eq_getElem ha]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [← wob8_at ha, h]

/-! ## The regions -/

end ConLecheX86.F2.Prove.F1.FrParseC16
