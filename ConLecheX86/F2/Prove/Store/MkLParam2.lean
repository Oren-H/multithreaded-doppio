import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86Text.F2
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.MakerTail
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Store.MakerTail

namespace ConLecheX86.F2.Prove.Store.MkLParam

/-- `st_mk_lparam:` (6 instructions). -/
def code : Program := ⸨prog|
st_mk_lparam:
  movq %rdi, %rsi
  movl $1556, %edi
  xorl %edx, %edx
  movl $6, %r8d
  xorl %r9d, %r9d
  jmp st_gen_fix⸩

variable [XHost]

/-- `genFixC`'s ghost value: the node `param n`. -/
abbrev Args.fix (x : Args) : GenFix.Args := ⟨x.st, x.img, x.g, .l (.param x.n)⟩

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts mkLParamC "st_mk_lparam" x R ra t).Region (mkLParamC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hdu, hdi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩,
    hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeN hdu
  obtain ⟨-, hu32⟩ := kid_lt2 hok hn
  have hdi' : s.regs.rdi.toBitVec.toNat = x.n := hdi
  simp only [mkLParamC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hfix (x := x.fix) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine call0_of_sat hal hdf ?_
    simp only [GenFix.genFixC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
    exact hm
  · refine ⟨hok, hg, hp, hdu, rfl, rfl, (by dsimp only; decide),
      hdrOK_lvl (tag := 20) true (by dsimp only; decide) (by decide) rfl rfl rfl rfl rfl,
      trivial, trivial, pack0 hdi' hu32, rfl, rfl, rfl⟩
  · exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  · exact hstk
  · intro st hst
    exact Eventually.done _ (Or.inl (tail_out2 (c := mkLParamC) (cf := GenFix.genFixC) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ => rfl) hsp hsaved hkept hst))

theorem mkLParam_meets_code {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") :=
  meets_of_region (fun x R ra t => r_entry hk hfix x R ra t)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.st_mk_lparam := by rfl

theorem st_mk_lparam_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_lparam k)
    (hfix : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") :=
  mkLParam_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkLParam
