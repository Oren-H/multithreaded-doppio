import ConLecheX86Text.Version14
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenMkTail2
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.GenFix0
import ConLecheX86.F2.Prove.Store.GenMkTail0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Store.GenMk (lit_and1 lit_and2 flag_set flag_clear hdr_lit limbs_le_one freshW_natLit
  sat_lit live_of_decodeS pack0_of)

namespace ConLecheX86.F2.Prove.Store.GenMkLit

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## `st_mk_natlit` -/

def natlit0 : Program := ⸨prog|
st_mk_natlit:
  movq %rdi, %rsi
  movl $4105, %edi
  testb $1, 704(%r14)
  jne st_mk_natlit__res
  orl $1024, %edi⸩

def natlit1 : Program := ⸨prog|
st_mk_natlit__res:
  movl $6, %r8d
  jmp st_gen_fix0⸩

def natlitCode : Program := natlit0 ++ natlit1

omit [XHost] in
/-- A literal's footprint in units: `6` (not a 12-byte node). -/
theorem units_natLit {v : Nat} (hv : v < 2 ^ 64) : (6#64).toNat = (Node.e (.natLit v)).units := by
  show 6 = if Node.small (.e (.natLit v)) then 3 else 2 * (if v < 2 ^ 64 then 3 else 5 + limbs v)
  simp [Node.small, hv]

omit [XHost] in
theorem units_strLit (s : Nat) : (6#64).toNat = (Node.e (.strLit s)).units := rfl

open ConLecheX86.F2.Prove.Store.MkNatLit in
theorem r_natlit {k : Nat} (hk : XInfixAt natlitCode k)
    (hgf : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (GenMk.cuts "st_mk_natlit" mkNatLitC x R ra t).Region (mkNatLitC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hlr, hdi⟩, hacc, hstk⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc.1
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hv : x.v < 2 ^ 64 := by rw [← hdi]; exact BitVec.isLt _
  have hw1 : s.regs.rdi.toBitVec = genW1 (.e (.natLit x.v)) := by
    show _ = BitVec.ofNat 64 x.v
    apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have hfits : (Node.e (.natLit x.v)).fits = true := by
    show decide (limbs x.v < 2 ^ 32) = true
    exact decide_eq_true (by have := limbs_le_one hv; omega)
  have hfix : genFixed (.e (.natLit x.v)) = true := decide_eq_true hv
  have hwd := units_natLit hv
  have hnb : ∀ c : Nat, c < 2 ^ 64 → c / 2 ^ 11 % 2 = 0 → NatBitOK (BitVec.ofNat 64 c) (.e (.natLit x.v)) :=
      fun c hc hc11 => by
    show (fld _ 11 1 = 1) = _
    have : fld (BitVec.ofNat 64 c) 11 1 = 0 := by unfold fld; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; omega
    rw [this]; apply propext; omega
  have hmc : x.st.mkNatLitC2 x.v = x.st.intern2 (.e (.natLit x.v)) := by
    rw [Store.mkNatLitC2_small hv]; rfl
  rw [show mkNatLitC.pre x t.noMem = ((StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.img ∗
    GenCells t.noMem.regs.r14.toBitVec x.g) ∗ LitCell t.noMem.regs.r14.toBitVec x.lr) from rfl]
  delta StoreCells2 HotCellsApp2 HotCells LitCell; try dsimp only
  rw [← h14, ← h15]
  xrun hk
  · refine exit_runs (fun m hm => ?_)
    refine GenMk.fix_jump0 (C := mkNatLitC) (x := x) (xf := ⟨x.st, x.img, x.g, .e (.natLit x.v)⟩)
      (F := LitCell s.regs.r14.toBitVec x.lr) hgf
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · simp only [GenFix0.genFix0C, StoreCells2, HotCellsApp2, HotCells, LitCell, MachineData.noMem]; exact sat_lit hm
    · refine ⟨hok, hg, hp, trivial, hfix, hfits, (by show (4105#64).toNat < 2 ^ 32; decide), ?_,
      hnb 4105 (by decide) (by decide), FvrW.of_natBit (hnb 4105 (by decide) (by decide)), hw1, rfl, hwd, rfl⟩
      exact hdr_lit (b10 := 0) (by decide) rfl (by show 9 < 256; decide) rfl
        (flag_set (c := 1) (by rw [lit_and1, Nat.one_mul]) (by decide) ‹_› hlr.1)
    · exact hacc
    · exact hstk
    · intro u
      simp only [GenFix0.genFix0C, mkNatLitC, MachineData.noMem, GenMadePost2, LitCell, h14, h15,
        freshW_natLit hv, hmc]
      exact entails_refl _
  · refine exit_runs (fun m hm => ?_)
    refine GenMk.fix_jump0 (C := mkNatLitC) (x := x) (xf := ⟨x.st, x.img, x.g, .e (.natLit x.v)⟩)
      (F := LitCell s.regs.r14.toBitVec x.lr) hgf
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · simp only [GenFix0.genFix0C, StoreCells2, HotCellsApp2, HotCells, LitCell, MachineData.noMem]; exact sat_lit hm
    · refine ⟨hok, hg, hp, trivial, hfix, hfits, (by show (5129#64).toNat < 2 ^ 32; decide), ?_,
      hnb 5129 (by decide) (by decide), FvrW.of_natBit (hnb 5129 (by decide) (by decide)), hw1, rfl, hwd, rfl⟩
      exact hdr_lit (b10 := 1) (by decide) rfl (by show 9 < 256; decide) rfl
        (flag_clear (c := 1) (by rw [lit_and1, Nat.one_mul]) (by decide) ‹_› hlr.1)
    · exact hacc
    · exact hstk
    · intro u
      simp only [GenFix0.genFix0C, mkNatLitC, MachineData.noMem, GenMadePost2, LitCell, h14, h15,
        freshW_natLit hv, hmc]
      exact entails_refl _

open ConLecheX86.F2.Prove.Store.MkNatLit in
theorem natlit_meets_code {k : Nat} (hk : XInfixAt natlitCode k)
    (hgf : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (GenMk.cuts "st_mk_natlit" mkNatLitC x R ra t).runs_label (fun | .entry => r_natlit hk hgf x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

omit [XHost] in
theorem natlit_eq_text : natlitCode = ConLecheX86.Text.Version14.fn.st_mk_natlit := by rfl

/-! ## `st_mk_strlit` -/

def strlit0 : Program := ⸨prog|
st_mk_strlit:
  movq %rdi, %rsi
  movl $4106, %edi
  testb $2, 704(%r14)
  jne st_mk_strlit__res
  orl $1024, %edi⸩

def strlit1 : Program := ⸨prog|
st_mk_strlit__res:
  xorl %edx, %edx
  movl $6, %r8d
  xorl %r9d, %r9d
  jmp st_gen_fix⸩

def strlitCode : Program := strlit0 ++ strlit1

open ConLecheX86.F2.Prove.Store.MkStrLit in
theorem r_strlit {k : Nat} (hk : XInfixAt strlitCode k)
    (hgf : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (GenMk.cuts "st_mk_strlit" mkStrLitC x R ra t).Region (mkStrLitC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hlr, hs, hdi⟩, hacc, hstk⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc.1
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨vs, hvs⟩ := live_of_decodeS hs
  have hs32 : x.s < 2 ^ 32 := (GenMk.live_facts hok hvs).2
  have hks : x.st.KidsOK (.e (.strLit x.s)) := by
    show if x.s < byteMark then (x.st.decodeS x.s).isSome else (x.st.decodeB (x.s - byteMark)).isSome
    rw [ite_eq_left (show x.s < byteMark from hs32)]; exact hs
  have hres : x.st.resOf (.e (.strLit x.s)) = x.st.strRes.1 := ite_eq_left (show x.s < byteMark from hs32)
  rw [show mkStrLitC.pre x t.noMem = ((StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.img ∗
    GenCells t.noMem.regs.r14.toBitVec x.g) ∗ LitCell t.noMem.regs.r14.toBitVec x.lr) from rfl]
  delta StoreCells2 HotCellsApp2 HotCells LitCell; try dsimp only
  rw [← h14, ← h15]
  xrun hk
  · refine exit_runs (fun m hm => ?_)
    refine GenMk.fix_jump (C := mkStrLitC) (x := x) (xf := ⟨x.st, x.img, x.g, .e (.strLit x.s)⟩)
      (F := LitCell s.regs.r14.toBitVec x.lr) hgf
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · simp only [GenFix.genFixC, StoreCells2, HotCellsApp2, HotCells, LitCell, MachineData.noMem]; exact sat_lit hm
    · refine ⟨hok, hg, hp, hks, rfl, rfl, (by show (4106#64).toNat < 2 ^ 32; decide), ?_, trivial,
        (by show decide (fld (4106#64) 11 1 = 1) = false; decide),
        pack0_of hdi hs32, rfl, units_strLit x.s, rfl⟩
      rw [hres]
      exact hdr_lit (b10 := 0) (by decide) rfl (by show 10 < 256; decide) rfl
        (flag_set (c := 2) (lit_and2 x.lr) (by decide) ‹_› hlr.2.1)
    · exact hacc
    · exact hstk
    · intro u
      simp only [GenFix.genFixC, mkStrLitC, MachineData.noMem, GenMadePost2, LitCell, h14, h15]
      exact entails_refl _
  · refine exit_runs (fun m hm => ?_)
    refine GenMk.fix_jump (C := mkStrLitC) (x := x) (xf := ⟨x.st, x.img, x.g, .e (.strLit x.s)⟩)
      (F := LitCell s.regs.r14.toBitVec x.lr) hgf
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · simp only [GenFix.genFixC, StoreCells2, HotCellsApp2, HotCells, LitCell, MachineData.noMem]; exact sat_lit hm
    · refine ⟨hok, hg, hp, hks, rfl, rfl, (by show (5130#64).toNat < 2 ^ 32; decide), ?_, trivial,
        (by show decide (fld (5130#64) 11 1 = 1) = false; decide),
        pack0_of hdi hs32, rfl, units_strLit x.s, rfl⟩
      rw [hres]
      exact hdr_lit (b10 := 1) (by decide) rfl (by show 10 < 256; decide) rfl
        (flag_clear (c := 2) (lit_and2 x.lr) (by decide) ‹_› hlr.2.1)
    · exact hacc
    · exact hstk
    · intro u
      simp only [GenFix.genFixC, mkStrLitC, MachineData.noMem, GenMadePost2, LitCell, h14, h15]
      exact entails_refl _

open ConLecheX86.F2.Prove.Store.MkStrLit in
theorem strlit_meets_code {k : Nat} (hk : XInfixAt strlitCode k)
    (hgf : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (GenMk.cuts "st_mk_strlit" mkStrLitC x R ra t).runs_label (fun | .entry => r_strlit hk hgf x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

omit [XHost] in
theorem strlit_eq_text : strlitCode = ConLecheX86.Text.F2.fn.st_mk_strlit := by rfl

theorem st_mk_natlit_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_natlit k)
    (hgf : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit") :=
  natlit_meets_code (natlit_eq_text ▸ hk) hgf

theorem st_mk_strlit_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_strlit k)
    (hgf : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit") :=
  strlit_meets_code (strlit_eq_text ▸ hk) hgf

end ConLecheX86.F2.Prove.Store.GenMkLit
