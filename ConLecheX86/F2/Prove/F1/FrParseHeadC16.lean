import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.FrParseCutsC16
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
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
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
  rw [region_top_split (n := 8) (by omega) hd, show dc + 16 - 8 = dc + 8 by omega,
    show r + 8#64 - BitVec.ofNat 64 8 = r by bv_omega,
    region_top_split (r := r) (n := 8) (by omega) (by omega), show dc + 8 - 8 = dc by omega]

/-- The memory after the prologue's pushes and `subq $8, %rsp` (entry `rsp` `r`), as the cuts hold it. -/
theorem mem_entry_fh {room : Room} {dc : Nat} (hdc : dc + 56 < 2 ^ 64) {x : FrArgs V W} {R : SepProp}
    {ra : Int64} {t : MachineData} {r : BitVec 64} {m : Mem 64}
    (hm : m ⊨ (r - 32#64) ↦₆₄ t.regs.r13.toBitVec ∗
      memRegion (r - 32#64 - BitVec.ofNat 64 (dc + 16)) (dc + 16) ∗
        (r - 24#64) ↦₆₄ t.regs.r12.toBitVec ∗ (r - 16#64) ↦₆₄ t.regs.rbp.toBitVec ∗
          (r - 8#64) ↦₆₄ t.regs.rbx.toBitVec ∗ r ↦₆₄ ra.toBitVec ∗ (frParseC V W room).pre x t.noMem ∗ R) :
    m ⊨ FrMem dc x R ra t (memRegion x.tb x.pb) x.q (r - 40#64) := by
  have e : r - 32#64 = (r - 40#64) + 8#64 := by bv_omega
  have e1 : r - 24#64 = (r - 40#64) + 16#64 := by bv_omega
  have e2 : r - 16#64 = (r - 40#64) + 24#64 := by bv_omega
  have e3 : r - 8#64 = (r - 40#64) + 32#64 := by bv_omega
  have e4 : r - 40#64 + 40#64 = r := by bv_omega
  rw [e, grant_fh _ _ (by omega), e1, e2, e3] at hm
  simp only [frParseC, MachineData.noMem] at hm
  simp only [FrMem]
  rw [e4]
  xsep hm

omit [XHost] in
/-- The frame's grant of `dc + 48` bytes below the entry `rsp` `r + 40`, as the cuts hold it. -/
theorem grant_frame_fh (r : BitVec 64) (dc : Nat) (hd : dc + 48 < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 (dc + 48)) (dc + 48) =
      memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗
        (memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc))))) := by
  rw [region_top_split (n := 8) (by omega) hd, show dc + 48 - 8 = dc + 40 by omega,
    show r + 40#64 - BitVec.ofNat 64 8 = r + 32#64 by bv_omega,
    region_top_split (r := r + 32#64) (n := 8) (by omega) (by omega), show dc + 40 - 8 = dc + 32 by omega,
    show r + 32#64 - BitVec.ofNat 64 8 = r + 24#64 by bv_omega,
    region_top_split (r := r + 24#64) (n := 8) (by omega) (by omega), show dc + 32 - 8 = dc + 24 by omega,
    show r + 24#64 - BitVec.ofNat 64 8 = r + 16#64 by bv_omega,
    region_top_split (r := r + 16#64) (n := 8) (by omega) (by omega), show dc + 24 - 8 = dc + 16 by omega,
    show r + 16#64 - BitVec.ofNat 64 8 = r + 8#64 by bv_omega,
    grant_fh r dc (by omega)]

theorem frmem_tl_fh (dc : Nat) (x : FrArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp)
    (q : PImg V W) (r : BitVec 64) :
    FrMem dc x R ra t TL q r = TL ∗ FrMem dc x R ra t emp q r := by
  simp only [FrMem, emp_sepConj]
  simp only [sepConj_assoc, sepConj_left_comm _ TL]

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
