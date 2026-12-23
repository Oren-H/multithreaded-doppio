import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.Mk0

/-- The ghost values of a call: the abstract store, its arena image, the T_GEN image. -/
structure Args where
  st : Store
  img : StoreImg
  g : GenImg

variable [XHost]

def mk0C (v : Node) : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x _ := GenImgsOK x.st x.img x.g
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost (x.st.intern v) x.img x.g (freshW v) t s
  ends _ t a s := MakerEnds t a s

/-- The contract of `st_mk_nanon`. -/
abbrev mkNAnonC : Contract Args := mk0C (.n .anonymous)
/-- The contract of `st_mk_lzero`. -/
abbrev mkLZeroC : Contract Args := mk0C (.l .zero)

/-! ## `st_mk_nanon` -/

omit [XHost] in
/-- A tail jump's entry state is a call state of the callee with no grant: the return cell at `rsp`
beside the callee's memory. -/
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

theorem hdr_nanon (st : Store) :
    HdrOK (BitVec.ofNat 64 1048) (.n .anonymous) (hdrOf st (.n .anonymous)) (st.resOf (.n .anonymous)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fld, hdrOf, Store.resOf, tagOf]

/-! ## `st_mk_lzero` -/

theorem hdr_lzero (st : Store) :
    HdrOK (BitVec.ofNat 64 1040) (.l .zero) (hdrOf st (.l .zero)) (st.resOf (.l .zero)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fld, hdrOf, Store.resOf, tagOf]

end ConLecheX86.Prove.F10.Mk0
