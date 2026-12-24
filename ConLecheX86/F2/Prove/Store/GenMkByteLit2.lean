import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenMkTail2
import ConLecheX86.Prove.Store.GenMk
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Store.GenMk (flag_set flag_clear hdr_lit sat_lit)

namespace ConLecheX86.F2.Prove.Store.MkByteLit

variable [XHost]

/-- The ghost values of a call of `st_mk_bytelit`: the store and its images, the bytes node `s`, the literal word. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  s : Nat
  lr : BitVec 64

/-- `st_mk_bytelit(s)`: the contract of `st_mk_strlit` (`MkStrLit.mkStrLitC`) with any bytes node in place of a string
node and the model `mkByteLit2`. -/
def mkByteLitC : Contract Args where
  pre x t := (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ (x.st.decodeB x.s).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkByteLit2 x.s) x.img x.g [2] s.regs.rax.toBitVec.toNat t s ∗
    LitCell t.regs.r14.toBitVec x.lr
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.MkByteLit

namespace ConLecheX86.F2.Prove.Store.GenMkByteLit

set_option linter.unusedSectionVars false

/-- A handle with bytes is a live string node or a live bytes node. -/
theorem node?_of_decodeB {st : Store} {h : Handle} (hd : (st.decodeB h).isSome) :
    ∃ v, st.node? h = some v ∧ True := by
  cases hn : st.node? h with
  | none => simp [Store.decodeB, Store.viewB?, hn] at hd
  | some v => exact ⟨v, rfl, trivial⟩

/-- The mask of the literal word that `testb $4` reads. -/
theorem lit_and4 (lr : BitVec 64) : (BitVec.setWidth 8 lr &&& 4#8).toNat = 4 * fld lr 2 1 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (4#8).toNat = (2 ^ 1 - 1) <<< 2 from rfl, and_mask]
  unfold fld; omega

/-- `orq` of a handle and the mark is their sum. -/
theorem word1 {r : BitVec 64} {s : Nat} (hr : r.toNat = s) (hs : s < 2 ^ 32) :
    4294967296#64 ||| r = genW1 (.e (.strLit (s + byteMark))) := by
  show _ = pack (s + byteMark) 0
  apply BitVec.eq_of_toNat_eq
  have e : 2 ^ 32 * 1 + s = 2 ^ 32 * 1 ||| s := Nat.two_pow_add_eq_or_of_lt hs 1
  rw [BitVec.toNat_or, hr, pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show 2 ^ 32 * 1 ||| s = _
  rw [← e]
  unfold byteMark
  omega

variable [XHost]

def code0 : Program := ⸨prog|
st_mk_bytelit:
  movabsq $4294967296, %rsi
  orq %rdi, %rsi
  movl $4106, %edi
  testb $4, 704(%r14)
  jne st_mk_bytelit__res
  orl $1024, %edi⸩

def code1 : Program := ⸨prog|
st_mk_bytelit__res:
  xorl %edx, %edx
  movl $6, %r8d
  xorl %r9d, %r9d
  jmp st_gen_fix⸩

/-- `st_mk_bytelit` in its two blocks. -/
def code : Program := code0 ++ code1

open ConLecheX86.F2.Prove.Store.MkByteLit in
theorem r_bytelit {k : Nat} (hk : XInfixAt code k)
    (hgf : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (GenMk.cuts "st_mk_bytelit" mkByteLitC x R ra t).Region (mkByteLitC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hlr, hs, hdi⟩, hacc, hstk⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc.1
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨vs, hvs, -⟩ := node?_of_decodeB hs
  have hs32 : x.s < 2 ^ 32 := (GenMk.live_facts hok hvs).2
  have hnlt : ¬ (x.s + byteMark < byteMark) := by omega
  have hks : x.st.KidsOK (.e (.strLit (x.s + byteMark))) := by
    show if x.s + byteMark < byteMark then _ else (x.st.decodeB (x.s + byteMark - byteMark)).isSome
    rw [ite_eq_right hnlt, Nat.add_sub_cancel]; exact hs
  have hres : x.st.resOf (.e (.strLit (x.s + byteMark))) = x.st.strRes.2 := ite_eq_right hnlt
  rw [show mkByteLitC.pre x t.noMem = ((StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.img ∗
    GenCells t.noMem.regs.r14.toBitVec x.g) ∗ LitCell t.noMem.regs.r14.toBitVec x.lr) from rfl]
  delta StoreCells2 HotCellsApp2 HotCells LitCell; try dsimp only
  rw [← h14, ← h15]
  xrun hk
  · refine exit_runs (fun m hm => ?_)
    refine GenMk.fix_jump (C := mkByteLitC) (x := x) (xf := ⟨x.st, x.img, x.g, .e (.strLit (x.s + byteMark))⟩)
      (F := LitCell s.regs.r14.toBitVec x.lr) hgf
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · simp only [GenFix.genFixC, StoreCells2, HotCellsApp2, HotCells, LitCell, MachineData.noMem]; exact sat_lit hm
    · refine ⟨hok, hg, hp, hks, rfl, rfl, (by show (4106#64).toNat < 2 ^ 32; decide), ?_, trivial,
        (by show decide (fld (4106#64) 11 1 = 1) = false ∧ fld (4106#64) 12 4 = 1; decide),
        word1 hdi hs32, rfl, rfl, rfl⟩
      rw [hres]
      exact hdr_lit (b10 := 0) (by decide) rfl (by show 10 < 256; decide) rfl
        (flag_set (c := 4) (lit_and4 x.lr) (by decide) ‹_› hlr.2.2)
    · exact hacc
    · exact hstk
    · intro u
      simp only [GenFix.genFixC, mkByteLitC, MachineData.noMem, GenMadePost2, LitCell, h14, h15]
      exact entails_refl _
  · refine exit_runs (fun m hm => ?_)
    refine GenMk.fix_jump (C := mkByteLitC) (x := x) (xf := ⟨x.st, x.img, x.g, .e (.strLit (x.s + byteMark))⟩)
      (F := LitCell s.regs.r14.toBitVec x.lr) hgf
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · simp only [GenFix.genFixC, StoreCells2, HotCellsApp2, HotCells, LitCell, MachineData.noMem]; exact sat_lit hm
    · refine ⟨hok, hg, hp, hks, rfl, rfl, (by show (5130#64).toNat < 2 ^ 32; decide), ?_, trivial,
        (by show decide (fld (5130#64) 11 1 = 1) = false ∧ fld (5130#64) 12 4 = 1; decide),
        word1 hdi hs32, rfl, rfl, rfl⟩
      rw [hres]
      exact hdr_lit (b10 := 1) (by decide) rfl (by show 10 < 256; decide) rfl
        (flag_clear (c := 4) (lit_and4 x.lr) (by decide) ‹_› hlr.2.2)
    · exact hacc
    · exact hstk
    · intro u
      simp only [GenFix.genFixC, mkByteLitC, MachineData.noMem, GenMadePost2, LitCell, h14, h15]
      exact entails_refl _

open ConLecheX86.F2.Prove.Store.MkByteLit in
theorem byteLit_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgf : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkByteLitC.Meets 0 (Kraken.Labels.label! "st_mk_bytelit") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (GenMk.cuts "st_mk_bytelit" mkByteLitC x R ra t).runs_label (fun | .entry => r_bytelit hk hgf x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.Store.GenMkByteLit
