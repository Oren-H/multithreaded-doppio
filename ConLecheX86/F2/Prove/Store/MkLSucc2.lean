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

namespace ConLecheX86.F2.Prove.Store.MkLSucc

def code : Program := ⸨prog|
st_mk_lsucc:
  movq %rdi, %rsi
  movl 0(%r15,%rdi,4), %edi
  andl $512, %edi
  orl $1041, %edi
  movl $6, %r8d
  jmp st_gen_fix0⸩

variable [XHost]

/-- `genFixC`'s ghost value: the node `succ u`. -/
abbrev Args.fix (x : Args) : GenFix.Args := ⟨x.st, x.img, x.g, .l (.succ x.u)⟩

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts mkLSuccC "st_mk_lsucc" x R ra t).Region (mkLSuccC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hdu, hdi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩, hstk⟩ := hpre
  have hB' : X86WP.WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdu
  obtain ⟨hul, hu32⟩ := kid_lt2 hok hn
  have hdi' : s.regs.rdi.toBitVec.toNat = x.u := hdi
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  simp only [mkLSuccC, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hfix (x := x.fix) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine call0_of_sat hal hdf ?_
    simp only [GenFix0.genFix0C, StoreCells2, HotCellsApp2, HotCells, GenCells, MachineData.noMem]
    exact hm
  · have hw : (BitVec.setWidth 64 (x.img.us.getD
        s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 ||| 1041#32)).toNat =
        17 + 1024 + 512 * (if (x.st.hdrD x.u).lp then 1 else 0) := by
      rw [or512_toNat _ (by decide) (by decide), hdi', kidHdr2 hok hn]
    refine ⟨hok, hg, hp, hdu, rfl, rfl, ?_, ?_, trivial, trivial, ?_, rfl, rfl, rfl⟩
    · show (BitVec.setWidth 64 (x.img.us.getD
        s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 ||| 1041#32)).toNat < 2 ^ 32
      rw [hw]; split <;> omega
    · exact hdrOK_lvl _ hw (by decide) rfl rfl rfl rfl rfl
    · exact pack0 hdi' hu32
  · exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  · exact hstk
  · intro st hst
    exact Eventually.done _ (Or.inl (tail_out2 (c := mkLSuccC) (cf := GenFix0.genFix0C) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ => rfl) hsp hsaved hkept hst))

theorem mkLSucc_meets_code {k : Nat} (hk : XInfixAt code k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") :=
  meets_of_region (fun x R ra t => r_entry hk hfix x R ra t)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.st_mk_lsucc := by rfl

theorem st_mk_lsucc_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lsucc k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") :=
  mkLSucc_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkLSucc
