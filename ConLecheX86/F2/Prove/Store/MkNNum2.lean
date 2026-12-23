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

namespace ConLecheX86.F2.Prove.Store.MkNNum

/-- `st_mk_nnum:` (6 instructions). -/
def code : Program := ⸨prog|
st_mk_nnum:
  movq %rsi, %rdx
  movq %rdi, %rsi
  movl $1050, %edi
  movl $8, %r8d
  movq $-1, %r9
  jmp st_gen_fix⸩

variable [XHost]

/-- `genFixC`'s ghost value: the node `num p k`. -/
abbrev Args.fix (x : Args) : GenFix.Args := ⟨x.st, x.img, x.g, .n (.num x.p x.k)⟩

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts mkNNumC "st_mk_nnum" x R ra t).Region (mkNNumC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hdu, hdi, hsi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩,
    hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeN hdu
  obtain ⟨-, hu32⟩ := kid_lt2 hok hn
  have hdi' : s.regs.rdi.toBitVec.toNat = x.p := hdi
  have hsi' : s.regs.rsi.toBitVec.toNat = x.k := hsi
  have hk64 : x.k < 2 ^ 64 := hsi' ▸ s.regs.rsi.toBitVec.isLt
  have hrdx : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.k :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hsi', Nat.mod_eq_of_lt hk64])
  simp only [mkNNumC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hfix (x := x.fix) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine call0_of_sat hal hdf ?_
    simp only [GenFix.genFixC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
    exact hm
  · refine ⟨hok, hg, hp, hdu, rfl, decide_eq_true hk64, (by dsimp only; decide),
      hdrOK_lvl (tag := 26) false (by dsimp only; decide) (by decide) rfl rfl rfl rfl rfl,
      trivial, trivial, pack0 hdi' hu32, hrdx, rfl,
      (by show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64; decide)⟩
  · exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  · exact hstk
  · intro st hst
    exact Eventually.done _ (Or.inl (tail_out2 (c := mkNNumC) (cf := GenFix.genFixC) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ => rfl) hsp hsaved hkept hst))

theorem mkNNum_meets_code {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkNNumC.Meets 0 (Kraken.Labels.label! "st_mk_nnum") :=
  meets_of_region (fun x R ra t => r_entry hk hfix x R ra t)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.st_mk_nnum := by rfl

theorem st_mk_nnum_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nnum k)
    (hfix : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkNNumC.Meets 0 (Kraken.Labels.label! "st_mk_nnum") :=
  mkNNum_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkNNum
