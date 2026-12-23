import ConLecheX86.F2.Prove.Store.GenChunkMkStrLemmas2
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.MakerTailAny
import X86WP.Heap.Store
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk
open_if_ns ConLecheX86.Prove.Store.GenChunkMk ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

namespace Str
open_if_ns ConLecheX86.Prove.Store.GenChunkMk.Str

/-- `st_intern_str:` (23 instructions). -/
def b0 : Program := ⸨prog|
st_intern_str:
  movq %rsi, %rax
  shrq $32, %rax
  jne cl_exhausted
  leaq 7(%rsi), %rcx
  shrq $3, %rcx
  leaq 2(%rcx), %rdx
  movq 72(%r14), %rcx
  leaq 1(%rcx), %r8
  andq $-2, %r8
  leaq (%r8,%rdx,2), %r9
  cmpq 80(%r14), %r9
  ja cl_exhausted
  movl $0, (%r15,%rcx,4)
  movq %r8, 72(%r14)
  leaq (%r15,%r8,4), %r8
  movq $0, -8(%r8,%rdx,8)
  movq $1052, 0(%r8)
  movq %rsi, 8(%r8)
  movq %rsi, %r9
  shrq $3, %r9
  xorl %eax, %eax
  testq %r9, %r9
  je st_intern_str__tail⸩

/-- `st_intern_str__words:` (5 instructions). -/
def b1 : Program := ⸨prog|
st_intern_str__words:
  movq (%rdi,%rax,8), %r10
  movq %r10, 16(%r8,%rax,8)
  addq $1, %rax
  cmpq %r9, %rax
  jb st_intern_str__words⸩

/-- `st_intern_str__tail:` (3 instructions). -/
def b2 : Program := ⸨prog|
st_intern_str__tail:
  shlq $3, %rax
  cmpq %rsi, %rax
  jae st_intern_str__done⸩

/-- `st_intern_str__bytes:` (5 instructions). -/
def b3 : Program := ⸨prog|
st_intern_str__bytes:
  movzbl (%rdi,%rax), %r10d
  movb %r10b, 16(%r8,%rax)
  addq $1, %rax
  cmpq %rsi, %rax
  jb st_intern_str__bytes⸩

/-- `st_intern_str__done:` (3 instructions). -/
def b4 : Program := ⸨prog|
st_intern_str__done:
  movq %rdx, %rdi
  xorl %esi, %esi
  jmp st_gen_var⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.st_intern_str := by rfl

open ConLecheX86.F2.Prove.Store.InternBytes (Args)

inductive Cut
  | entry
  | words (L : List (BitVec 32)) (i : Nat)
  | tail (L : List (BitVec 32))
  | tbytes (L : List (BitVec 32)) (i : Nat)
  | done (L : List (BitVec 32))

/-- The registers every cut after the entry holds (`r8` the candidate's unit base `B + 4 p`). -/
def CRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StackOK 0 s ∧ s.regs.rdi = t.regs.rdi ∧
    s.regs.rsi.toBitVec.toNat = x.bs.length ∧ s.regs.rdx.toBitVec.toNat = (x.bs.length + 7) / 8 + 2 ∧
    s.regs.r8.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (pl x) * 4#64 ∧ Ghost x ∧
    StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧ RdOK s.regs.rdi.toBitVec x.bs.length

/-- The memory at a cut: the arena units `L`, the top word at the placement, the CALL state's registers. -/
def LoopMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    DataMem → Prop :=
  SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec { x.img with us := L, top := pl x } ∗
        GenCells t.regs.r14.toBitVec x.g) ∗ (t.regs.rdi.toBitVec ↦ᵣ x.bs)) ∗ R))

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_intern_str" | .words _ _ => "st_intern_str__words" | .tail _ => "st_intern_str__tail"
    | .tbytes _ _ => "st_intern_str__bytes" | .done _ => "st_intern_str__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ internBytesRC.args x s ∧ internBytesRC.acc x s ∧ StackOK 0 s ∧
        s.regs.rdi = t.regs.rdi
    | .words L i => fun s => CRegs x t s ∧ s.regs.rax.toBitVec.toNat = i ∧ i < x.bs.length / 8 ∧
        s.regs.r9.toBitVec.toNat = x.bs.length / 8 ∧ WordsP x L i
    | .tail L => fun s => CRegs x t s ∧ s.regs.rax.toBitVec.toNat = x.bs.length / 8 ∧
        WordsP x L (x.bs.length / 8)
    | .tbytes L i => fun s => CRegs x t s ∧ s.regs.rax.toBitVec.toNat = i ∧ 8 * (x.bs.length / 8) ≤ i ∧
        i < x.bs.length ∧ BytesP x L i
    | .done L => fun s => CRegs x t s ∧ DoneP x L
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (internBytesRC.pre x t.noMem ∗ R))
    | .words L _ => fun _ => LoopMem x R ra t L
    | .tail L => fun _ => LoopMem x R ra t L
    | .tbytes L _ => fun _ => LoopMem x R ra t L
    | .done L => fun _ => LoopMem x R ra t L
  meas
    | .entry => fun _ => 2 ^ 42
    | .words _ i => fun _ => 2 ^ 41 + (x.bs.length / 8 - i)
    | .tail _ => fun _ => 2 ^ 40
    | .tbytes _ i => fun _ => 1 + (x.bs.length - i)
    | .done _ => fun _ => 0

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hbs, hsi⟩, ⟨hacc, hgacc, hrd⟩, hstk, hdi⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [show internBytesRC.pre x t.noMem = ((StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.img ∗
    GenCells t.noMem.regs.r14.toBitVec x.g) ∗ (t.noMem.regs.rdi.toBitVec ↦ᵣ x.bs)) from rfl]
  delta StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi]
  xrun hk
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  have h32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := GenMk.lt32_of_shr (by assumption)
  have hn32 : x.bs.length < 2 ^ 32 := by omega
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hplace := place_code (top := x.img.top) (by omega)
  have hroom := room_str2 (by assumption) hsi hn32 htopc hcap
  have htl : x.img.top < x.img.us.length := by omega
  rw [hplace, shr3 hsi hn32]
  xstep 3
  have hD0 : (BitVec.ofNat 64 ((x.bs.length + 7) / 8) + 2#64).toNat = (x.bs.length + 7) / 8 + 2 :=
    rdx_toNat (by omega)
  generalize hR8 : s.regs.r15.toBitVec + BitVec.ofNat 64 (x.img.top + x.img.top % 2) * 4#64 = R8
  generalize hRD : BitVec.ofNat 64 ((x.bs.length + 7) / 8) + 2#64 = D at hD0 ⊢
  have hol := off_last2 hR8 hD0 (by omega)
  have hwl : WrOK (R8 + D * 8#64 - 8#64) 8 := WrOK.within hwB (by rw [hol]; omega)
  have hil : (R8 + D * 8#64 - 8#64 - s.regs.r15.toBitVec).toNat / 4 =
      x.img.top + x.img.top % 2 + 2 * ((x.bs.length + 7) / 8 + 1) := by rw [hol]; omega
  have ho0 := off_r8_0 hR8 (by omega)
  have hw0 : WrOK R8 8 := WrOK.within hwB (by rw [ho0]; omega)
  have hi0 : (R8 - s.regs.r15.toBitVec).toNat / 4 = x.img.top + x.img.top % 2 := by rw [ho0]; omega
  have ho8 := off_r8_8 hR8 (by omega)
  have hw8 : WrOK (R8 + 8#64) 8 := WrOK.within hwB (by rw [ho8]; omega)
  have hi8 : (R8 + 8#64 - s.regs.r15.toBitVec).toNat / 4 = x.img.top + x.img.top % 2 + 2 := by rw [ho8]; omega
  xrun hk
  all_goals have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  · have hq0 := q0_of_shr hsi (by assumption)
    xcut (.tail (L0 x))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hD0, hR8.symm, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ?_, ?_⟩
      · rw [hq0]
      · rw [hq0]; exact wordsP_L0 x (by unfold pl; omega) htl
    · rw [hil, hi0, hi8, hT, ofNat_toNat_eq hsi, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells L0 set64 pl; try dsimp only
      rw [lo_1052, hi_1052, lo_0, hi_0]
      xsep hm
  · have hq := qpos_of_shr hsi (by assumption)
    xcut (.words (L0 x) 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hD0, hR8.symm, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ?_, hq, ?_, wordsP_L0 x (by unfold pl; omega) htl⟩
      · first | trivial | rfl
      · show (s.regs.rsi.toBitVec >>> 3).toNat = x.bs.length / 8
        rw [shr_toNat3, hsi]
    · rw [hil, hi0, hi8, hT, ofNat_toNat_eq hsi, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells L0 set64 pl; try dsimp only
      rw [lo_1052, hi_1052, lo_0, hi_0]
      xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_words {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) (i : Nat) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) (.words L i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hrax, hi, hr9, hW⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hlen : L.length = x.img.us.length := hW.1.1
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hub : (x.b.data.toList).length = x.bs.length := by rw [hbs, List.length_map]
  have hoff : (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat =
      4 * (pl x + 4 + 2 * i) := off_r8_16 hr8 hrax (by omega)
  have hidx : (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4 =
      pl x + 4 + 2 * i := by rw [hoff]; omega
  have hmul := mul8_toNat hrax (by omega)
  have hw := word_chunk hbs (i := i) (by rw [hub]; omega)
  have hstep := wordsP_step hW hi (by omega)
  have hw8 : WrOK (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 16#64) 8 :=
    WrOK.within hwB (by rw [hoff]; omega)
  xrun hk
  ·
    have hlt := ult_true (show (s.regs.rax.toBitVec + 1#64).ult s.regs.r9.toBitVec = true by assumption)
    rw [BitVec.toNat_add, hrax, hr9, show (1#64).toNat = 1 from rfl] at hlt
    xcut (.words (set64 L (pl x + 4 + 2 * i) ((chunk8 (x.b.data.toList)).getD i 0#64)) (i + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ?_, by omega, hr9, hstep⟩
      show (s.regs.rax.toBitVec + 1#64).toNat = i + 1
      rw [BitVec.toNat_add, hrax, show (1#64).toNat = 1 from rfl]
      omega
    · rw [hidx, hmul, hw, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells set64; try dsimp only
      xsep hm
    all_goals omega
  ·
    have hge := ult_false (show (s.regs.rax.toBitVec + 1#64).ult s.regs.r9.toBitVec = false by assumption)
    rw [BitVec.toNat_add, hrax, hr9, show (1#64).toNat = 1 from rfl] at hge
    have hi1 : i + 1 = x.bs.length / 8 := by omega
    xcut (.tail (set64 L (pl x + 4 + 2 * i) ((chunk8 (x.b.data.toList)).getD i 0#64)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ?_, ?_⟩
      · show (s.regs.rax.toBitVec + 1#64).toNat = x.bs.length / 8
        rw [BitVec.toNat_add, hrax, show (1#64).toNat = 1 from rfl]
        omega
      · rw [← hi1]; exact hstep
    · rw [hidx, hmul, hw, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells set64; try dsimp only
      xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_tail {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) (.tail L) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hrax, hB, hfull, hz⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hsh := shl3_toNat hrax (by omega)
  xrun hk
  ·
    have hge := ult_false (show (s.regs.rax.toBitVec <<< 3).ult s.regs.rsi.toBitVec = false by assumption)
    rw [hsh, hsi] at hge
    xcut (.done L)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hB, ?_⟩
      rw [show (x.bs.length + 7) / 8 = x.bs.length / 8 by omega]; exact hfull
    · rw [h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
      xsep hm
    all_goals omega
  ·
    have hlt := ult_true (show (s.regs.rax.toBitVec <<< 3).ult s.regs.rsi.toBitVec = true by assumption)
    rw [hsh, hsi] at hlt
    xcut (.tbytes L (8 * (x.bs.length / 8)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hsh, Nat.le_refl _, hlt, hB, hfull, ?_⟩
      rw [hz (by omega), Nat.sub_self, List.take_zero]
      rfl
    · rw [h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
      xsep hm
    all_goals omega

set_option maxHeartbeats 40000000 in
theorem r_bytes {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) (i : Nat) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) (.tbytes L i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hrax, hi8, hi, hBy⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hlen : L.length = x.img.us.length := hBy.1.1
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hoff : (s.regs.r8.toBitVec + s.regs.rax.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat =
      4 * (pl x + 4) + i := offb_r8_16 hr8 hrax (by omega)
  have hd : (s.regs.r8.toBitVec + s.regs.rax.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat / 4 =
      pl x + 4 + 2 * (x.bs.length / 8) + (i - 8 * (x.bs.length / 8)) / 4 := by rw [hoff]; omega
  have hmd : (s.regs.r8.toBitVec + s.regs.rax.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat % 4 =
      (i - 8 * (x.bs.length / 8)) % 4 := by rw [hoff]; omega
  have hstep := bytesP_step hBy hi8 hi (by omega)
  have hw1 : WrOK (s.regs.r8.toBitVec + s.regs.rax.toBitVec + 16#64) 1 :=
    WrOK.within hwB (by rw [hoff]; omega)
  xrun hk
  ·
    have hlt := ult_true (show (s.regs.rax.toBitVec + 1#64).ult s.regs.rsi.toBitVec = true by assumption)
    rw [BitVec.toNat_add, hrax, hsi, show (1#64).toNat = 1 from rfl] at hlt
    xcut (.tbytes (putB L (pl x + 4 + 2 * (x.bs.length / 8)) (i - 8 * (x.bs.length / 8)) (x.bs.getD i 0#8))
      (i + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ?_, by omega, by omega, hstep⟩
      show (s.regs.rax.toBitVec + 1#64).toNat = i + 1
      rw [BitVec.toNat_add, hrax, show (1#64).toNat = 1 from rfl]
      omega
    · rw [hd, hmd, hrax, wordOfBytes_W8, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells putB; try dsimp only
      xsep hm
    all_goals omega
  ·
    have hge := ult_false (show (s.regs.rax.toBitVec + 1#64).ult s.regs.rsi.toBitVec = false by assumption)
    rw [BitVec.toNat_add, hrax, hsi, show (1#64).toNat = 1 from rfl] at hge
    have hi1 : i + 1 = x.bs.length := by omega
    xcut (.done (putB L (pl x + 4 + 2 * (x.bs.length / 8)) (i - 8 * (x.bs.length / 8)) (x.bs.getD i 0#8)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ?_⟩
      rw [hi1] at hstep
      exact doneP_of_bytes hstep hbs (by omega)
    · rw [hd, hmd, hrax, wordOfBytes_W8, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells putB; try dsimp only
      xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_done {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) (.done L) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ⟨hlen, hag, hpad, hc0, hc1⟩, hfull⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hub : (x.b.data.toList).length = x.bs.length := by rw [hbs, List.length_map]
  have hnu : x.bs.length = x.b.size := by rw [← hub, Array.length_toList]; rfl
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have htp : x.img.top ≤ pl x := by rw [hpl]; omega
  have hc : placeU x.st.top (bytesNode x.b) ≤ x.st.cap := by
    rw [placeU_bytes, ← hok.top, ← hok.limit]; rw [hpl] at hroom; omega
  have hr' : placeU x.st.top (bytesNode x.b) + (bytesNode x.b).units ≤ x.st.cap := by
    rw [placeU_bytes, units_bytes, ← hok.top, ← hok.limit, ← hnu]; rw [hpl] at hroom; omega
  have hI : x.st.internBC2 x.b = x.st.internP2 (bytesNode x.b) :=
    Store.internC2_chunk (chunk2_bytes _) (by
      rw [ConLecheX86.Link.bytesNode_fits]; exact decide_eq_true (by rw [← hnu]; exact hn32)) hr' (isLs_bytes _)
  have hP : placeU x.img.top (bytesNode x.b) = pl x := placeU_bytes _ _
  xrun hk
  refine exit_runs (fun m hm' => ?_)
  refine GenMk.jump_any (C := internBytesRC) (x := x)
    (xf := ⟨x.st.padTop2 (bytesNode x.b), { x.img with us := L, top := pl x }, x.g, bytesNode x.b⟩)
    (F := s.regs.rdi.toBitVec ↦ᵣ x.bs) hgv
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ h => h) ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
  · exact hsp
  · exact hsaved
  · exact hdf
  · exact hkept
  · exact hal
  · delta GenVar.genVarRC withPost GenVar.genVarC StoreCells2 HotCellsApp2 HotCells MachineData.noMem; try dsimp only
    xsep hm'
  · refine ⟨hP ▸ StoreImgOK2.pad _ hok _ hlen hag hc (fun hp => by
        rw [hP] at hp
        exact ⟨hpad hp, by have := hok.arena.len; have := hok.limit; omega⟩), GenOKx.padTop2 hg _,
      PayloadOK2.padTop2 (PayloadOK2.of_agree hok.wf2 hp (fun j hj => hag j (by rw [hok.top]; exact hj))) _,
      ConLecheX86.Link.kidsOK_bytes _ _, genVar_bytes _, ?_, ?_, ?_, cand_str2 hnu hc0 hc1 hfull, ?_, ?_⟩
    · rw [ConLecheX86.Link.bytesNode_fits, ← hnu]; exact decide_eq_true hn32
    · show pl x + (bytesNode x.b).units ≤ x.img.limit
      rw [units_bytes, ← hnu]; omega
    · show pl x % 2 = 0
      rw [hpl]; omega
    · show s.regs.rdx.toBitVec.toNat = (bytesNode x.b).words - genOff (bytesNode x.b)
      rw [hdx, genOff_bytes, ConLecheX86.Link.bytesNode_words, ← hnu]; omega
    · exact (genOff_bytes x.b).symm
  · exact ⟨StoreAcc2.of_us ⟨hwS, hwB, hwA, hwL, hwP⟩ _ (pl x) hlen, hgacc⟩
  · exact hstk
  · intro u
    delta GenVar.genVarRC internBytesRC withPost MachineData.noMem; try dsimp only
    rw [freshW_bytes, hI, hP]
    refine sepConj_mono (genMadeRPost2_cand hlen hag htp hpad ?_ ?_ ?_) ?_
    · intro h st' hi
      rcases Store.internP2_handle hok.wf2 hi with h1 | h1
      · left; rw [hok.top]; exact h1
      · right; rw [h1, ← hok.top, hP]; exact Nat.le_refl _
    · exact h14
    · exact h15
    · rw [hdi]; exact entails_refl _

/-- **`st_intern_str` meets its contract** at every placement `k`, given `st_gen_var`'s contract. -/
theorem intern_str_room_code {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    internBytesRC.Meets 0 (Kraken.Labels.label! "st_intern_str") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk hgv x R ra t
      | .words L i => r_words hk hgv x R ra t L i
      | .tail L => r_tail hk hgv x R ra t L
      | .tbytes L i => r_bytes hk hgv x R ra t L i
      | .done L => r_done hk hgv x R ra t L)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl⟩ hmem

end Str

theorem st_intern_bytes_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.internBytesRC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  Str.intern_str_room_code (Str.code_eq_text ▸ hk) hgv

/-- `internBytesC` from the second contract. -/
theorem st_intern_bytes_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  meets_weaken (st_intern_bytes_room_f2 hk hgv) fun _ _ _ => sepConj_mono_left GenMadeRPost2.weaken

/-- **`st_intern_str` meets `internStrC`** (a string): `internBytesC` at the string's UTF-8 bytes. -/
theorem st_intern_str_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  ConLecheX86.F2.Prove.Store.InternBytes.internStrC_of_bytes (st_intern_bytes_meets_f2 hk hgv)

/-- **`st_intern_str` meets `internStrRC`** (a string): `internStrC` with T_APP's limit and count kept. -/
theorem st_intern_str_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.internStrRC.Meets 0 (Kraken.Labels.label! "st_intern_str") := by
  intro x R ra t hcall hargs hacc hstk
  have hp : ∀ t s, internBytesRC.post ⟨x.st, x.img, x.g, x.x.toUTF8, x.bs⟩ t s = internStrRC.post x t s := by
    intro t s
    show GenMadeRPost2 (x.st.internC2 (bytesNode x.x.toUTF8)) _ _ _ (placeU _ (bytesNode x.x.toUTF8)) _ _ ∗ _ = _
    rw [ConLecheX86.Link.bytesNode_toUTF8]
    rfl
  refine eventually_weaken _ _ _ _ (fun st hs => ?_)
    (st_intern_bytes_room_f2 hk hgv ⟨x.st, x.img, x.g, x.x.toUTF8, x.bs⟩ R ra t hcall hargs hacc hstk)
  unfold Contract.Outcome at hs ⊢
  rw [hp] at hs
  exact hs

end ConLecheX86.F2.Prove.Store.GenChunkMk
