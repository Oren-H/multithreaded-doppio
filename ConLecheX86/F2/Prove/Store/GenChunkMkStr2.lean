import ConLecheX86.F2.Prove.Store.GenChunkMkStrLemmas2
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.MakerTailAny
import X86WP.Heap.Store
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
  je st_intern_str__short⸩

/-- `st_intern_str__words:` (5 instructions). -/
def b1 : Program := ⸨prog|
st_intern_str__words:
  movq (%rdi,%rax,8), %r10
  movq %r10, 16(%r8,%rax,8)
  addq $1, %rax
  cmpq %r9, %rax
  jb st_intern_str__words⸩

/-- `st_intern_str__tail:` (9 instructions): the last bytes of a text of at least one full word. -/
def b2 : Program := ⸨prog|
st_intern_str__tail:
  movl %esi, %ecx
  andl $7, %ecx
  je st_intern_str__done
  movq -8(%rdi,%rsi), %r10
  negl %ecx
  shll $3, %ecx
  shrq %cl, %r10
  movq %r10, 16(%r8,%rax,8)
  jmp st_intern_str__done⸩

/-- `st_intern_str__short:` (7 instructions): a text of 4 to 7 bytes. -/
def b3 : Program := ⸨prog|
st_intern_str__short:
  cmpl $4, %esi
  jb st_intern_str__two
  movl (%rdi), %r10d
  movl -4(%rdi,%rsi), %ecx
  movl %r10d, 16(%r8)
  movl %ecx, 12(%r8,%rsi)
  jmp st_intern_str__done⸩

/-- `st_intern_str__two:` (7 instructions): a text of 2 or 3 bytes. -/
def b4 : Program := ⸨prog|
st_intern_str__two:
  cmpl $2, %esi
  jb st_intern_str__one
  movzwl (%rdi), %r10d
  movzbl -1(%rdi,%rsi), %ecx
  movw %r10w, 16(%r8)
  movb %cl, 15(%r8,%rsi)
  jmp st_intern_str__done⸩

/-- `st_intern_str__one:` (4 instructions): a text of one byte, or the empty one. -/
def b5 : Program := ⸨prog|
st_intern_str__one:
  testl %esi, %esi
  je st_intern_str__done
  movzbl (%rdi), %r10d
  movb %r10b, 16(%r8)⸩

/-- `st_intern_str__done:` (3 instructions). -/
def b6 : Program := ⸨prog|
st_intern_str__done:
  movq %rdx, %rdi
  xorl %esi, %esi
  jmp st_gen_var⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

open ConLecheX86.F2.Prove.Store.InternBytes (Args)

inductive Cut
  | entry
  | words (L : List (BitVec 32)) (i : Nat)
  | tail (L : List (BitVec 32))
  | lt8 (L : List (BitVec 32))
  | lt4 (L : List (BitVec 32))
  | lt2 (L : List (BitVec 32))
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
    | .lt8 _ => "st_intern_str__short"
    | .lt4 _ => "st_intern_str__two" | .lt2 _ => "st_intern_str__one" | .done _ => "st_intern_str__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ internBytesRC.args x s ∧ internBytesRC.acc x s ∧ StackOK 0 s ∧
        s.regs.rdi = t.regs.rdi
    | .words L i => fun s => CRegs x t s ∧ s.regs.rax.toBitVec.toNat = i ∧ i < x.bs.length / 8 ∧
        s.regs.r9.toBitVec.toNat = x.bs.length / 8 ∧ WordsP x L i
    | .tail L => fun s => CRegs x t s ∧ s.regs.rax.toBitVec.toNat = x.bs.length / 8 ∧ 0 < x.bs.length / 8 ∧
        WordsP x L (x.bs.length / 8)
    | .lt8 L => fun s => CRegs x t s ∧ x.bs.length < 8 ∧ WordsP x L 0
    | .lt4 L => fun s => CRegs x t s ∧ x.bs.length < 4 ∧ WordsP x L 0
    | .lt2 L => fun s => CRegs x t s ∧ x.bs.length < 2 ∧ WordsP x L 0
    | .done L => fun s => CRegs x t s ∧ DoneP x L
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (internBytesRC.pre x t.noMem ∗ R))
    | .words L _ => fun _ => LoopMem x R ra t L
    | .tail L => fun _ => LoopMem x R ra t L
    | .lt8 L => fun _ => LoopMem x R ra t L
    | .lt4 L => fun _ => LoopMem x R ra t L
    | .lt2 L => fun _ => LoopMem x R ra t L
    | .done L => fun _ => LoopMem x R ra t L
  meas
    | .entry => fun _ => 2 ^ 42
    | .words _ i => fun _ => 2 ^ 41 + (x.bs.length / 8 - i)
    | .tail _ => fun _ => 2 ^ 40
    | .lt8 _ => fun _ => 2 ^ 40
    | .lt4 _ => fun _ => 2 ^ 39
    | .lt2 _ => fun _ => 2 ^ 38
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
  xstep 13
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
  have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
    have hc := hok.wf2.cap_le
    have hl := hok.arena.len
    exact hwP.2.unit (g := x.img.top) (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) (by omega)
  xstep 3
  have hD0 : (BitVec.ofNat 64 ((x.bs.length + 7) / 8) + 2#64).toNat = (x.bs.length + 7) / 8 + 2 :=
    rdx_toNat (by omega)
  generalize hR8 : s.regs.r15.toBitVec + BitVec.ofNat 64 (x.img.top + x.img.top % 2) * 4#64 = R8
  generalize hRD : BitVec.ofNat 64 ((x.bs.length + 7) / 8) + 2#64 = D at hD0 ⊢
  have hol := off_last2 hR8 hD0 (by omega)
  have hwl : WrOK (R8 + D * 8#64 - 8#64) 8 := hwP.2.off (by have := hok.floor; rw [hol]; first | omega | (unfold pl at *; omega)) (by rw [hol]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hil : (R8 + D * 8#64 - 8#64 - s.regs.r15.toBitVec).toNat / 4 =
      x.img.top + x.img.top % 2 + 2 * ((x.bs.length + 7) / 8 + 1) := by rw [hol]; omega
  have ho0 := off_r8_0 hR8 (by omega)
  have hw0 : WrOK R8 8 := hwP.2.off (by have := hok.floor; rw [ho0]; first | omega | (unfold pl at *; omega)) (by rw [ho0]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hi0 : (R8 - s.regs.r15.toBitVec).toNat / 4 = x.img.top + x.img.top % 2 := by rw [ho0]; omega
  have ho8 := off_r8_8 hR8 (by omega)
  have hw8 : WrOK (R8 + 8#64) 8 := hwP.2.off (by have := hok.floor; rw [ho8]; first | omega | (unfold pl at *; omega)) (by rw [ho8]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hi8 : (R8 + 8#64 - s.regs.r15.toBitVec).toNat / 4 = x.img.top + x.img.top % 2 + 2 := by rw [ho8]; omega
  xrun hk
  all_goals have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  · have hq0 := q0_of_shr hsi (by assumption)
    xcut (.lt8 (L0 x))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hD0, hR8.symm, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, by omega, wordsP_L0 x (by unfold pl; omega) htl⟩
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
    hwP.2.off (by have := hok.floor; rw [hoff]; first | omega | (unfold pl at *; omega)) (by rw [hoff]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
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
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, ?_, by omega, ?_⟩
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
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hrax, hq, hB, hfull, hz⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hlen : L.length = x.img.us.length := hB.1
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hoff : (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat =
      4 * (pl x + 4 + 2 * (x.bs.length / 8)) := off_r8_16 hr8 hrax (by omega)
  have hidx : (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4 =
      pl x + 4 + 2 * (x.bs.length / 8) := by rw [hoff]; omega
  have ha7 := and7 hsi hn32
  by_cases hr : x.bs.length % 8 = 0
  ·
    xstep 8
    · xcut (.done L)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hB, ?_⟩
        rw [show (x.bs.length + 7) / 8 = x.bs.length / 8 by omega]; exact hfull
      · rw [h14, h15, hdi, hsp] at hm
        delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
        xsep hm
      all_goals omega
    · exact absurd (show (BitVec.setWidth 32 s.regs.rsi.toBitVec &&& 7#32 == 0#32) = false by assumption)
        (by rw [ha7, hr]; decide)
  have hro := offr (D := s.regs.rdi.toBitVec) hsi (show (8#64).toNat = 8 from rfl) (by omega)
  have hr3 : (s.regs.rsi.toBitVec - 8#64).toNat = x.bs.length - 8 := by
    rw [BitVec.toNat_sub, hsi, show (8#64).toNat = 8 from rfl]; omega
  have hw8 : WrOK (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 16#64) 8 :=
    hwP.2.off (by have := hok.floor; rw [hoff]; first | omega | (unfold pl at *; omega)) (by rw [hoff]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hr8' : RdOK (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec - 8#64) 8 := RdOK.within hrd (by rw [hro]; omega)
  have hcnt := cnt7 (r := x.bs.length % 8) (by omega) (by omega)
  xrun hk
  · have h := congrArg BitVec.toNat
      (show BitVec.setWidth 32 s.regs.rsi.toBitVec &&& 7#32 = 0#32 by assumption)
    rw [ha7, BitVec.toNat_ofNat] at h
    exact absurd h (by show ¬ _ = 0; omega)
  xcut (.done (set64 L (pl x + 4 + 2 * (x.bs.length / 8))
    (wordOfBytes .W64 ((x.bs.drop (x.bs.length - 8)).take 8) >>> (8 * (8 - x.bs.length % 8)))))
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
      ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, doneP_of_last hB hfull hbs (by omega) (set64_length _ _ _)
        (fun j hj => getD_set64_ne _ _ (by omega) (by omega)) ?_⟩
    rw [u64At_set64_self _ _ _ (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact last_word rfl (by omega)
  · rw [hidx, ha7, hcnt, hr3, h14, h15, hdi, hsp] at hm
    delta LoopMem StoreCells2 HotCellsApp2 HotCells set64; try dsimp only
    xsep hm
  all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_short {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) (.lt8 L) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hn8, hB, hfull, hz⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hlen : L.length = x.img.us.length := hB.1
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hq0 : x.bs.length / 8 = 0 := by omega
  have hd0 : x.bs.drop (8 * (x.bs.length / 8)) = x.bs := by rw [hq0]; rfl
  have ho := offl0 hr8 (by omega)
  have hi : (s.regs.r8.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat / 4 = pl x + 4 := by rw [ho]; omega
  have c4 := cmp_len hsi hn32 4 (by decide)
  by_cases h4 : x.bs.length < 4
  · rw [decide_eq_true h4] at c4
    xstep 3
    rotate_left
    · exact absurd (show (BitVec.setWidth 32 s.regs.rsi.toBitVec).ult 4#32 = false by assumption) (by rw [c4]; decide)
    · skip
      xcut (.lt4 L)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, by omega, hB, hfull, hz⟩
      · rw [h14, h15, hdi, hsp] at hm
        delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
        xsep hm
      all_goals omega
  rw [decide_eq_false h4] at c4
  have hro := offr (D := s.regs.rdi.toBitVec) hsi (show (4#64).toNat = 4 from rfl) (by omega)
  have hr3 : (s.regs.rsi.toBitVec - 4#64).toNat = x.bs.length - 4 := by
    rw [BitVec.toNat_sub, hsi, show (4#64).toNat = 4 from rfl]; omega
  have ho12 := offl hr8 hsi (show (12#64).toNat = 12 from rfl) (by omega)
  have hi12 : (s.regs.r8.toBitVec + s.regs.rsi.toBitVec + 12#64 - s.regs.r15.toBitVec).toNat / 4 = pl x + 4 := by
    rw [ho12]; omega
  have hm12 : (s.regs.r8.toBitVec + s.regs.rsi.toBitVec + 12#64 - s.regs.r15.toBitVec).toNat % 4 =
      x.bs.length - 4 := by rw [ho12]; omega
  have hr0 : RdOK s.regs.rdi.toBitVec 4 := RdOK.within hrd (by rw [BitVec.sub_self]; show 0 + 4 ≤ _; omega)
  have hr4 : RdOK (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec - 4#64) 4 := RdOK.within hrd (by rw [hro]; omega)
  have hwa : WrOK (s.regs.r8.toBitVec + 16#64) 4 := hwP.2.off (by have := hok.floor; rw [ho]; first | omega | (unfold pl at *; omega)) (by rw [ho]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hwb : WrOK (s.regs.r8.toBitVec + s.regs.rsi.toBitVec + 12#64) 4 := hwP.2.off (by have := hok.floor; rw [ho12]; first | omega | (unfold pl at *; omega)) (by rw [ho12]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  by_cases h5 : 5 ≤ x.bs.length
  · xrun hk
    · exact absurd (show (BitVec.setWidth 32 s.regs.rsi.toBitVec).ult 4#32 = true by assumption) (by rw [c4]; decide)
    · skip
      xcut (.done (set64 (L.set (pl x + 4) (wordOfBytes .W32 (x.bs.take 4))) (pl x + 4)
        (putW (u64At (L.set (pl x + 4) (wordOfBytes .W32 (x.bs.take 4))) (pl x + 4)) (x.bs.length - 4) .W32
          (wordOfBytes .W32 ((x.bs.drop (x.bs.length - 4)).take 4)))))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, doneP_of_last hB (by rw [hq0]; exact fun j hj => absurd hj (Nat.not_lt_zero _)) hbs (by omega) (by rw [set64_length, List.length_set])
            (fun j hj => by rw [getD_set64_ne _ _ (by omega) (by omega)]; exact getD_set_ne2 (by omega)) ?_⟩
        rw [hd0, show pl x + 4 + 2 * (x.bs.length / 8) = pl x + 4 by omega]
        exact word_567 rfl h5 hn8 (by omega) (hz (by omega) |> fun h => by rw [hq0] at h; exact h)
      · rw [hi, hi12, hm12, hr3, h14, h15, hdi, hsp] at hm
        delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
        xsep hm
      all_goals omega
  · xrun hk
    · exact absurd (show (BitVec.setWidth 32 s.regs.rsi.toBitVec).ult 4#32 = true by assumption) (by rw [c4]; decide)
    · skip
      xcut (.done (L.set (pl x + 4)
        (wordOfBytes .W32 ((x.bs.drop (x.bs.length - 4)).take 4))))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, doneP_of_last hB (by rw [hq0]; exact fun j hj => absurd hj (Nat.not_lt_zero _)) hbs (by omega) (List.length_set ..)
            (fun j hj => getD_set_ne2 (by omega)) ?_⟩
        rw [hd0, show pl x + 4 + 2 * (x.bs.length / 8) = pl x + 4 by omega]
        exact word_4 rfl (by omega) (by omega) (hz (by omega) |> fun h => by rw [hq0] at h; exact h)
      · rw [hi, hi12, hr3, List.set_set, h14, h15, hdi, hsp] at hm
        delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
        xsep hm
      all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_two {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) (.lt4 L) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hn8, hB, hfull, hz⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hlen : L.length = x.img.us.length := hB.1
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hq0 : x.bs.length / 8 = 0 := by omega
  have hd0 : x.bs.drop (8 * (x.bs.length / 8)) = x.bs := by rw [hq0]; rfl
  have ho := offl0 hr8 (by omega)
  have hi : (s.regs.r8.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat / 4 = pl x + 4 := by rw [ho]; omega
  have c2 := cmp_len hsi hn32 2 (by decide)
  by_cases h4 : x.bs.length < 2
  · rw [decide_eq_true h4] at c2
    xstep 3
    rotate_left
    · exact absurd (show (BitVec.setWidth 32 s.regs.rsi.toBitVec).ult 2#32 = false by assumption) (by rw [c2]; decide)
    · skip
      xcut (.lt2 L)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, by omega, hB, hfull, hz⟩
      · rw [h14, h15, hdi, hsp] at hm
        delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
        xsep hm
      all_goals omega
  rw [decide_eq_false h4] at c2
  have hro := offr (D := s.regs.rdi.toBitVec) hsi (show (1#64).toNat = 1 from rfl) (by omega)
  have hr3 : (s.regs.rsi.toBitVec - 1#64).toNat = x.bs.length - 1 := by
    rw [BitVec.toNat_sub, hsi, show (1#64).toNat = 1 from rfl]; omega
  have ho15 := offl hr8 hsi (show (15#64).toNat = 15 from rfl) (by omega)
  have hm0 : (s.regs.r8.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat % 4 = 0 := by rw [ho]; omega
  have hi15 : (s.regs.r8.toBitVec + s.regs.rsi.toBitVec + 15#64 - s.regs.r15.toBitVec).toNat / 4 = pl x + 4 := by
    rw [ho15]; omega
  have hm15 : (s.regs.r8.toBitVec + s.regs.rsi.toBitVec + 15#64 - s.regs.r15.toBitVec).toNat % 4 =
      x.bs.length - 1 := by rw [ho15]; omega
  have hr0 : RdOK s.regs.rdi.toBitVec 2 := RdOK.within hrd (by rw [BitVec.sub_self]; show 0 + 2 ≤ _; omega)
  have hr4 : RdOK (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec - 1#64) 1 := RdOK.within hrd (by rw [hro]; omega)
  have hwa : WrOK (s.regs.r8.toBitVec + 16#64) 2 := hwP.2.off (by have := hok.floor; rw [ho]; first | omega | (unfold pl at *; omega)) (by rw [ho]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hwb : WrOK (s.regs.r8.toBitVec + s.regs.rsi.toBitVec + 15#64) 1 := hwP.2.off (by have := hok.floor; rw [ho15]; first | omega | (unfold pl at *; omega)) (by rw [ho15]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  xrun hk
  · exact absurd (show (BitVec.setWidth 32 s.regs.rsi.toBitVec).ult 2#32 = true by assumption) (by rw [c2]; decide)
  · skip
    xcut (.done (L.set (pl x + 4)
      (putU ((L.set (pl x + 4) (putU (L.getD (pl x + 4) 0#32) 0 .W16 (wordOfBytes .W16 (x.bs.take 2)))).getD
        (pl x + 4) 0#32) (x.bs.length - 1) .W8 (wordOfBytes .W8 ((x.bs.drop (x.bs.length - 1)).take 1)))))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, doneP_of_last hB (by rw [hq0]; exact fun j hj => absurd hj (Nat.not_lt_zero _)) hbs (by omega) (List.length_set ..)
          (fun j hj => getD_set_ne2 (by omega)) ?_⟩
      rw [hd0, show pl x + 4 + 2 * (x.bs.length / 8) = pl x + 4 by omega]
      exact word_23 rfl (by omega) hn8 (by omega) (hz (by omega) |> fun h => by rw [hq0] at h; exact h)
    · rw [hi, hm0, hi15, hm15, hr3, List.set_set, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
      xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_one {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (internBytesRC.Outcome 0 x R ra t) (.lt2 L) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
    ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hn8, hB, hfull, hz⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hlen : L.length = x.img.us.length := hB.1
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hq0 : x.bs.length / 8 = 0 := by omega
  have hd0 : x.bs.drop (8 * (x.bs.length / 8)) = x.bs := by rw [hq0]; rfl
  have ho := offl0 hr8 (by omega)
  have hi : (s.regs.r8.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat / 4 = pl x + 4 := by rw [ho]; omega
  have hm0 : (s.regs.r8.toBitVec + 16#64 - s.regs.r15.toBitVec).toNat % 4 = 0 := by rw [ho]; omega
  have hs32 : (BitVec.setWidth 32 s.regs.rsi.toBitVec).toNat = x.bs.length := by
    rw [BitVec.toNat_setWidth, hsi]; omega
  by_cases h1 : x.bs.length = 0
  · xstep 3
    · xcut (.done L)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, hB, ?_⟩
        rw [show (x.bs.length + 7) / 8 = 0 by omega]; exact fun j hj => absurd hj (Nat.not_lt_zero _)
      · rw [h14, h15, hdi, hsp] at hm
        delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
        xsep hm
      all_goals omega
    · exact absurd (show (BitVec.setWidth 32 s.regs.rsi.toBitVec == 0#32) = false by assumption)
        (by rw [show BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32 from BitVec.eq_of_toNat_eq (hs32.trans h1)]; decide)
  have hr0 : RdOK s.regs.rdi.toBitVec 1 := RdOK.within hrd (by rw [BitVec.sub_self]; show 0 + 1 ≤ _; omega)
  have hwa : WrOK (s.regs.r8.toBitVec + 16#64) 1 := hwP.2.off (by have := hok.floor; rw [ho]; first | omega | (unfold pl at *; omega)) (by rw [ho]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  xrun hk
  · exact absurd (hs32.symm.trans (congrArg BitVec.toNat
      (show BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32 by assumption))) h1
  · skip
    xcut (.done (L.set (pl x + 4) (putU (L.getD (pl x + 4) 0#32) 0 .W8 (wordOfBytes .W8 (x.bs.take 1)))))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hdx, hr8, ⟨⟨hok, hg, hp⟩, hbs, hn32, hroom⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩, doneP_of_last hB (by rw [hq0]; exact fun j hj => absurd hj (Nat.not_lt_zero _)) hbs (by omega) (List.length_set ..)
          (fun j hj => getD_set_ne2 (by omega)) ?_⟩
      rw [hd0, show pl x + 4 + 2 * (x.bs.length / 8) = pl x + 4 by omega]
      exact word_1 rfl (by omega) (by omega) (hz (by omega) |> fun h => by rw [hq0] at h; exact h)
    · rw [hi, hm0, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells; try dsimp only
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
    · refine ⟨(genOff_bytes x.b).symm, fun us h => ?_⟩
      unfold bytesNode at h
      split at h <;> exact nomatch h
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
      | .lt8 L => r_short hk hgv x R ra t L
      | .lt4 L => r_two hk hgv x R ra t L
      | .lt2 L => r_one hk hgv x R ra t L
      | .done L => r_done hk hgv x R ra t L)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl⟩ hmem

end Str

end ConLecheX86.F2.Prove.Store.GenChunkMk
