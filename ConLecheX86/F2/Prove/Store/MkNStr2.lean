import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86Text.F2
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.GenFix0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.MakerTail
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Store.MakerTail

namespace ConLecheX86.F2.Prove.Store.MkNStr

/-- `st_mk_nstr:` (5 instructions). -/
def code : Program := ⸨prog|
st_mk_nstr:
  shlq $32, %rsi
  orq %rdi, %rsi
  movl $1049, %edi
  movl $6, %r8d
  jmp st_gen_fix0⸩

variable [XHost]

/-- `genFixC`'s ghost value: the node `str p s`. -/
abbrev Args.fix (x : Args) : GenFix.Args := ⟨x.st, x.img, x.g, .n (.str x.p x.s)⟩

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts mkNStrC "st_mk_nstr" x R ra t).Region (mkNStrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hdp, hds, hdi, hsi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩,
    hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨-, hp32⟩ := kid_lt2 hok (ConLecheX86.Link.isSome_nodes_of_decodeN hdp)
  obtain ⟨-, hs32⟩ := kid_lt2 hok (ConLecheX86.Link.isSome_nodes_of_decodeS hds)
  have hdi' : s.regs.rdi.toBitVec.toNat = x.p := hdi
  have hsi' : s.regs.rsi.toBitVec.toNat = x.s := hsi
  simp only [mkNStrC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hfix (x := x.fix) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine call0_of_sat hal hdf ?_
    simp only [GenFix0.genFix0C, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
    exact hm
  · refine ⟨hok, hg, hp, ⟨hdp, hds⟩, rfl, rfl, (by dsimp only; decide),
      hdrOK_lvl (tag := 25) false (by dsimp only; decide) (by decide) rfl rfl rfl rfl rfl,
      trivial, trivial, key_regs hdi' hsi' hp32 hs32, rfl, rfl, rfl⟩
  · exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  · exact hstk
  · intro st hst
    exact Eventually.done _ (Or.inl (tail_out2 (c := mkNStrC) (cf := GenFix0.genFix0C) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ => rfl) hsp hsaved hkept hst))

theorem mkNStr_meets_code {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") :=
  meets_of_region (fun x R ra t => r_entry hk hfix x R ra t)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.st_mk_nstr := by rfl

theorem st_mk_nstr_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_nstr k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") :=
  mkNStr_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkNStr
