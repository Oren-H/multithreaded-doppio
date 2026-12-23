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

namespace ConLecheX86.F2.Prove.Store.MkLIMax

def code : Program := ⸨prog|
st_mk_limax:
  movl 0(%r15,%rdi,4), %eax
  orl 0(%r15,%rsi,4), %eax
  andl $512, %eax
  orl $1043, %eax
  shlq $32, %rsi
  orq %rdi, %rsi
  movl %eax, %edi
  movl $6, %r8d
  jmp st_gen_fix0⸩

variable [XHost]

/-- `genFixC`'s ghost value: the node `imax u v`. -/
abbrev Args.fix (x : Args) : GenFix.Args := ⟨x.st, x.img, x.g, .l (.imax x.u x.v)⟩

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts mkLIMaxC "st_mk_limax" x R ra t).Region (mkLIMaxC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hdu, hdv, hdi, hsi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩,
    hstk⟩ := hpre
  have hB' : X86WP.WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdu
  have hnv := ConLecheX86.Link.isSome_nodes_of_decodeL hdv
  obtain ⟨hul, hu32⟩ := kid_lt2 hok hn
  obtain ⟨hvl, hv32⟩ := kid_lt2 hok hnv
  have hdi' : s.regs.rdi.toBitVec.toNat = x.u := hdi
  have hsi' : s.regs.rsi.toBitVec.toNat = x.v := hsi
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hsil : s.regs.rsi.toBitVec.toNat < x.img.us.length := by omega
  simp only [mkLIMaxC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hfix (x := x.fix) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine call0_of_sat hal hdf ?_
    simp only [GenFix0.genFix0C, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
    exact hm
  · have hw : (BitVec.setWidth 64 ((x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 |||
        x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) &&& 512#32 ||| 1043#32)).toNat =
        19 + 1024 + 512 * (if ((x.st.hdrD x.u).lp || (x.st.hdrD x.v).lp) then 1 else 0) := by
      rw [or512_toNat _ (by decide) (by decide), bit9_or32, hdi', hsi', kidHdr2 hok hn, kidHdr2 hok hnv]
    refine ⟨hok, hg, hp, ⟨hdu, hdv⟩, rfl, rfl, ?_, ?_, trivial, trivial, ?_, rfl, rfl, rfl⟩
    · show (BitVec.setWidth 64 ((x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 |||
        x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) &&& 512#32 ||| 1043#32)).toNat < 2 ^ 32
      rw [hw]; split <;> omega
    · exact hdrOK_lvl _ hw (by decide) rfl rfl rfl rfl rfl
    · exact key_regs hdi' hsi' hu32 hv32
  · exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  · exact hstk
  · intro st hst
    exact Eventually.done _ (Or.inl (tail_out2 (c := mkLIMaxC) (cf := GenFix0.genFix0C) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ => rfl) hsp hsaved hkept hst))

theorem mkLIMax_meets_code {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") :=
  meets_of_region (fun x R ra t => r_entry hk hfix x R ra t)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.st_mk_limax := by rfl

theorem st_mk_limax_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_limax k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") :=
  mkLIMax_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkLIMax
