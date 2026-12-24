import ConLecheX86.F2.Prove.Store.MkFixLemmas2
import ConLecheX86.F2.Prove.Store.MakerTailAny
import ConLecheX86.F2.Store.GenWayRegs
import ConLecheX86.F2.Store.GenNext2
import ConLecheX86.F2.Prove.Store.FixMissRun2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk
open_if_ns ConLecheX86.Prove.Store.GenMk ConLecheX86.Prove.Store ConLecheX86.Prove ConLecheX86.Prove.Store.GenFix
open ConLecheX86.F2.Prove.Store.GenFix0 (slotAt0 ArgsOK FixRegs0 genFix0RC fix_exh fix_ret hdl_zero_iff)
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf)

set_option linter.unusedSectionVars false

variable [XHost]

/-- `st_mk_fvar:` (4 instructions): the door. -/
def fvd : Program := ⸨prog|
st_mk_fvar:
  movq %rdi, %rax
  shrq $29, %rax
  jne cl_exhausted
  jmp st_mk_fvar_n⸩

/-- `st_mk_fvar_n:` (14 instructions). -/
def fv0 : Program := ⸨prog|
st_mk_fvar_n:
  shlq $32, %rsi
  orq %rdi, %rsi
  movabsq $11400714819323198485, %r10
  movq %rsi, %rax
  xorq $2, %rax
  imulq %r10, %rax
  movq %rax, %r10
  shrq $32, %r10
  andl $2147483647, %r10d
  movzbl 3704(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %rcx
  xorl %r8d, %r8d⸩

/-- `st_mk_fvar_n__probe:` (3 instructions). -/
def fv1 : Program := ⸨prog|
st_mk_fvar_n__probe:
  movq (%rcx,%rax), %r11
  cmpl %r10d, %r11d
  je st_mk_fvar_n__tag⸩

/-- `st_mk_fvar_n__chk:` (4 instructions). -/
def fv2 : Program := ⸨prog|
st_mk_fvar_n__chk:
  testq %r11, %r11
  je st_mk_fvar_n__miss
  addl $536870912, %r8d
  jb st_mk_fvar_n__far⸩

/-- `st_mk_fvar_n__on:` (2 instructions). -/
def fv2n : Program := ⸨prog|
st_mk_fvar_n__on:
  addq $8, %rax
  andq 328(%r14), %rax⸩

/-- `st_mk_fvar_n__look:` (3 instructions). -/
def fv2k : Program := ⸨prog|
st_mk_fvar_n__look:
  movq (%rcx,%rax), %r11
  cmpl %r10d, %r11d
  jne st_mk_fvar_n__chk⸩

/-- `st_mk_fvar_n__tag:` (5 instructions). -/
def fv3 : Program := ⸨prog|
st_mk_fvar_n__tag:
  shrq $32, %r11
  cmpb $2, 0(%r15,%r11,4)
  jne st_mk_fvar_n__chk
  cmpq %rsi, 8(%r15,%r11,4)
  jne st_mk_fvar_n__chk⸩

/-- `st_mk_fvar_n__hit:` (2 instructions). -/
def fv4 : Program := ⸨prog|
st_mk_fvar_n__hit:
  movl %r11d, %eax
  retq⸩

/-- `st_mk_fvar_n__miss:` (12 instructions). -/
def fv5 : Program := ⸨prog|
st_mk_fvar_n__miss:
  movq %rsi, %rdx
  shrq $32, %rdx
  movl 0(%r15,%rdx,4), %edx
  andl $1536, %edx
  orl $4354, %edx
  xorl %r11d, %r11d
  movl $2048, %r9d
  cmpq $8, %rdi
  cmovael %r9d, %r11d
  orl %r11d, %edx
  movl %edx, %edi
  movl $6, %r8d⸩

/-- `st_mk_fvar_n__mmiss:` (25 instructions). -/
def fv6 : Program := ⸨prog|
st_mk_fvar_n__mmiss:
  movq 344(%r14), %r11
  cmpq 352(%r14), %r11
  jae cl_exhausted
  movq 72(%r14), %r9
  leaq 1(%r9,%r8), %r11
  andq $-2, %r11
  cmpq 80(%r14), %r11
  ja cl_exhausted
  movl $0, (%r15,%r9,4)
  addq $1, %r9
  andq $-2, %r9
  addq $1, 344(%r14)
  movq %r11, 72(%r14)
  movq %r9, %r11
  shlq $32, %r11
  orq %r10, %r11
  movq %r11, (%rcx,%rax)
  shlq $32, %r10
  orq %r10, %rdi
  movq %rdi, 0(%r15,%r9,4)
  movq %rsi, 8(%r15,%r9,4)
  movq $0, 16(%r15,%r9,4)
  cmpq $8, %r8
  jne st_mk_fvar_n__mdone
  movq $0, 24(%r15,%r9,4)⸩

/-- `st_mk_fvar_n__mdone:` (2 instructions). -/
def fv7 : Program := ⸨prog|
st_mk_fvar_n__mdone:
  movl %r9d, %eax
  retq⸩

/-- `st_mk_fvar_n__far:` (21 instructions). -/
def fv8 : Program := ⸨prog|
st_mk_fvar_n__far:
  cmpl $1040, %r8d
  jae st_mk_fvar_n__on
  addl $16, %r8d
  movl %r8d, %eax
  shrl $4, %eax
  imulq $-1640531535, %rax, %rax
  movq %rax, %r11
  shrq $32, %r11
  xorq %r11, %rax
  addq %rsi, %rax
  imulq $-1640531535, %rax, %rax
  movq %rax, %r11
  shrq $32, %r11
  xorq %r11, %rax
  movabsq $11400714819323198485, %r11
  imulq %r11, %rax
  movzbl 336(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 320(%r14), %rcx
  jmp st_mk_fvar_n__look⸩

/-- `st_mk_fvar` with its second entry in its 12 blocks, the reader's reading of the text. -/
def fvCode : Program := fvd ++ fv0 ++ fv1 ++ fv2 ++ fv2n ++ fv2k ++ fv3 ++ fv4 ++ fv5 ++ fv6 ++ fv7 ++ fv8

/-- The cuts of `st_mk_fvar_n`: its entry, then the find's first look (probe), the later ones (look), chk and tag (as
`st_gen_fix0`'s), far (8 slots of a home seen), the miss (the header is built) and the miss words (`st_gen_fix0`'s miss, on
its registers). -/
inductive FvCut | entry | probe (d : Nat) | look (d : Nat) | chk (d : Nat) | tag (d : Nat) | far (d : Nat) | miss (d : Nat) | mmiss (d : Nat)

/-- The node `st_mk_fvar` interns, as the ghost values of `st_gen_fix0`'s contract. -/
abbrev fvX (y : MkFVar.Args) : ConLecheX86.F2.Prove.Store.GenFix.Args := ⟨y.st, y.img, y.g, .e (.fvar y.idx y.ty)⟩

/-- The registers of the find before the header is built: word 1 in `rsi` (word 3 0 and no key, the tag
2), `rdi` = `idx`, and the count of the steps in `r8`. -/
def FvRegs (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (c : BitVec 32) (s : MachineData) : Prop :=
  s.regs.rsi.toBitVec = genW1 x.v ∧ genW3 x.v = 0#64 ∧ genKey3 x.v = false ∧ tagOf x.v = 2 ∧
  s.regs.rdi.toBitVec.toNat = y.idx ∧ s.regs.r8.toBitVec = BitVec.setWidth 64 c

/-- What the find knows after `d` steps along the node's path of 66 homes (`GenImg.way`), its registers `Q` left open. -/
def WayFacts (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t : MachineData) (d : Nat) (Q : Prop) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  ArgsOK x ∧ Q ∧ genFix0RC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.rcx.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  s.regs.rax.toBitVec.toNat = 8 * (slotAt0 x d) ∧ d < x.g.seqLen ∧
  ∀ e, e < d → x.g.slot ((slotAt0 x e)) ≠ 0#64 ∧ x.st.node? (x.g.hdl ((slotAt0 x e))) ≠ some x.v

/-- The find's facts before the header is built (`FvRegs`), after `d` steps. -/
abbrev FvProbe (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  WayFacts x t d (FvRegs x y (up 0 d) s) s

/-- The count where the 8 slots of a home end: the steps are gone, the number of the home stands. -/
@[irreducible] def fvEnd (d : Nat) : BitVec 32 := up 0 d + 536870912#32

theorem fvEnd_eq (d : Nat) : up 0 d + 536870912#32 = fvEnd d := by unfold fvEnd; rfl

theorem fv_zext (c : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 c) = c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := c.isLt
  omega

theorem fv_w0_lo : (0#64).extractLsb' 0 32 = 0#32 := rfl

theorem fv_w0_hi : (0#64).extractLsb' 32 32 = 0#32 := rfl

def fvCuts (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FvCut where
  lab
    | .entry => "st_mk_fvar_n" | .probe _ => "st_mk_fvar_n__probe" | .chk _ => "st_mk_fvar_n__chk"
    | .look _ => "st_mk_fvar_n__look" | .far _ => "st_mk_fvar_n__far"
    | .tag _ => "st_mk_fvar_n__tag" | .miss _ => "st_mk_fvar_n__miss" | .mmiss _ => "st_mk_fvar_n__mmiss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ MkFVar.mkFVarNC.args y s ∧ MkFVar.mkFVarNC.acc y s ∧ StackOK 0 s
    | .probe d => FvProbe x y t d
    | .look d => FvProbe x y t d
    | .far d => fun s => WayFacts x t d (FvRegs x y (fvEnd d) s) s ∧ (d + 1) % 8 = 0 ∧
        x.g.slot (slotAt0 x d) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt0 x d)) ≠ some x.v
    | .chk d => fun s => FvProbe x y t d s ∧ (s.regs.r11.toBitVec = 0#64 ↔ x.g.slot ((slotAt0 x d)) = 0#64) ∧
        (x.g.slot ((slotAt0 x d)) ≠ 0#64 → x.st.node? (x.g.hdl ((slotAt0 x d))) ≠ some x.v)
    | .tag d => fun s => FvProbe x y t d s ∧ s.regs.r11.toBitVec = x.g.slot ((slotAt0 x d)) ∧
        (x.g.slot ((slotAt0 x d))).toNat % 2 ^ 32 = hash32 x.v
    | .miss d => fun s => FvProbe x y t d s ∧ x.g.slot ((slotAt0 x d)) = 0#64
    | .mmiss d => fun s => WayFacts x t d (FixRegs0 x.st x.img.us x.v s) s ∧ x.g.slot ((slotAt0 x d)) = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (MkFVar.mkFVarNC.pre y t.noMem ∗ R))
    | .probe _ | .look _ | .chk _ | .tag _ | .far _ | .miss _ | .mmiss _ => fun _ => SepProp.Satisfies
        ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => 4 * (x.g.seqLen - d) + 5
    | .look d => fun _ => 4 * (x.g.seqLen - d) + 4
    | .tag d => fun _ => 4 * (x.g.seqLen - d) + 3
    | .chk d => fun _ => 4 * (x.g.seqLen - d) + 2
    | .far d => fun _ => 4 * (x.g.seqLen - d) + 1
    | .miss _ => fun _ => 1
    | .mmiss _ => fun _ => 0

theorem fv_out {x : ConLecheX86.F2.Prove.Store.GenFix.Args} {y : MkFVar.Args} (hxy : x = fvX y) {R : SepProp} {ra : Int64} {t : MachineData}
    {r : MachineState} (h : genFix0RC.Outcome 0 x R ra t r) : MkFVar.mkFVarNC.Outcome 0 y R ra t r := by
  subst hxy
  exact find_out (cf := genFix0RC) (xf := fvX y) (fun _ _ h => h) (fun _ => by
      show GenMadeRPost2 _ _ _ _ _ _ _ ⊢ GenMadePost2 _ _ _ _ _ _ _
      exact GenMadeRPost2.weaken) (fun _ => trivial) (fun _ _ h => h) h

set_option maxHeartbeats 4000000 in
/-- `st_mk_fvar_n`: word 1, the hash and the home slot. -/
theorem fv_entry {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) .entry := by
  obtain ⟨st, img, g, v⟩ := x
  injection hxy with h1 h2 h3 hv
  subst h1 h2 h3
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hidx, hty, hdi, hsi⟩, hacc, hstk⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩ := hacc
  have hG : WrOK y.g.base (8 * y.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨vty, hvty⟩ := live_of_decodeE hty
  obtain ⟨htyl, hty32⟩ := live_facts hok hvty
  rw [show MkFVar.mkFVarNC.pre y t.noMem = (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.img ∗
    GenCells t.noMem.regs.r14.toBitVec y.g) from rfl]
  delta StoreCells2 HotCellsApp2 HotCells; try dsimp only
  simp only [GenCells]
  rw [← h14, ← h15]
  xrun hk
  · have hW1 : s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = genW1 v := by
      subst hv; exact key_regs hdi hsi hidx hty32
    have hvar : genVar v = false := by subst hv; rfl
    rw [hW1, h64_c (n := 2) hvar (by subst hv; rfl) (by decide) (by subst hv; rfl)]
    xcut (.probe 0)
    · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, by subst hv; exact hty, by subst hv; rfl, ?_⟩,
        ⟨rfl, by subst hv; rfl, by subst hv; rfl, by subst hv; rfl, hdi, by rw [up_zero]; rfl⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hstk.ret (by decide), rfl, ?_, ?_,
        Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _), ?_⟩
      · subst hv
        show decide (y.idx < 2 ^ 32) = true
        exact decide_eq_true hidx
      · exact hash32_reg hvar
      · exact hg.first_rax _
      · intro e he; omega
    · rw [hsp, h14, h15] at hm
      simp only [fvX, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · have hn := hg.seqLen_lt
      show 4 * (y.g.seqLen - 0) + 5 < 2 ^ 64
      omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_mk_fvar_n__probe`: the slot at step `d` is loaded and its low half compared with the hash. -/
theorem fv_probe {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) (.probe d) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : (slotAt0 x d) < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = (slotAt0 x d) := by omega
  obtain ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩ := hregs
  xrun hk
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    rw [hr10] at hlo
    have hh := low_eq hlo
    rw [hi] at hh
    xcut (.tag d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, hh⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slots.getD ((slotAt0 x d)) 0#64
      rw [hi]
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    rw [hr10] at hlne
    have hl := low_ne hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, ?_⟩
      · show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 ↔ x.g.slots.getD ((slotAt0 x d)) 0#64 = 0#64
        rw [hi]
      · intro hs
        exact hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inl hl)
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_mk_fvar_n__look`: the same at a later step: the slot at step `d` is loaded and its low half compared with the hash. -/
theorem fv_look {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) (.look d) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : (slotAt0 x d) < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = (slotAt0 x d) := by omega
  obtain ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩ := hregs
  xrun hk
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    rw [hr10] at hlne
    have hl := low_ne hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, ?_⟩
      · show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 ↔ x.g.slots.getD ((slotAt0 x d)) 0#64 = 0#64
        rw [hi]
      · intro hs
        exact hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inl hl)
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    rw [hr10] at hlo
    have hh := low_eq hlo
    rw [hi] at hh
    xcut (.tag d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, hh⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slots.getD ((slotAt0 x d)) 0#64
      rw [hi]
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_mk_fvar_n__chk`: an empty slot goes to the miss; past an occupied slot (another node) the count goes up: where 8 slots
of a home are seen to `far`, else to the next slot. -/
theorem fv_chk {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) (.chk d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hz11, hocc⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  obtain ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩ := hregs
  have hnext : x.g.slot (slotAt0 x d) ≠ 0#64 → d + 1 < x.g.seqLen ∧
      ∀ e, e < d + 1 → x.g.slot (slotAt0 x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt0 x e)) ≠ some x.v := by
    intro hs
    have hall : ∀ e, e < d + 1 → x.g.slot (slotAt0 x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt0 x e)) ≠ some x.v := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | rfl
      · exact hprev e h
      · exact ⟨hs, hocc hs⟩
    exact ⟨hg.next_lt (fun e he => (hall e he).1), hall⟩
  xrun hk
  ·
    have h0 : s.regs.r11.toBitVec = 0#64 := by with_reducible assumption
    xcut (.miss d)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        hz11.mp h0⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 1 < 4 * (x.g.seqLen - d) + 2
      omega
  ·
    rename_i hn0 hcar
    have hs : x.g.slot (slotAt0 x d) ≠ 0#64 := fun h => by rw [hz11.mpr h] at hn0; exact absurd hn0 (by decide)
    have h16 : (d + 1) % 8 = 0 := (up_carry (u := 0) (by decide) d).mp (by
      have h1 := of_decide_eq_true hcar
      rw [show BitVec.setWidth 32 s.regs.r8.toBitVec = up 0 d by rw [hq]; exact fv_zext _] at h1
      omega)
    obtain ⟨c, hcc⟩ : ∃ c, BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec + 536870912#32) = c := ⟨_, rfl⟩
    have hq1 : c = BitVec.setWidth 64 (fvEnd d) := by rw [← hcc, hq, fv_zext, fvEnd_eq]
    rw [hcc]
    clear hcar hcc
    xcut (.far d)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq1⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩, h16, hs, hocc hs⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 4 * (x.g.seqLen - d) + 1 < 4 * (x.g.seqLen - d) + 2
      omega
  ·
    have hn0 : (s.regs.r11.toBitVec == 0#64) = false := by with_reducible assumption
    have hs : x.g.slot (slotAt0 x d) ≠ 0#64 := fun h => by rw [hz11.mpr h] at hn0; exact absurd hn0 (by decide)
    have hcar : decide (4294967296 ≤ 536870912 + (BitVec.setWidth 32 s.regs.r8.toBitVec).toNat) = false := by with_reducible assumption
    have hc : BitVec.setWidth 32 s.regs.r8.toBitVec = up 0 d := by rw [hq]; exact fv_zext _
    rw [hc] at hcar ⊢
    have h16 : (d + 1) % 8 ≠ 0 := fun h =>
      absurd ((up_carry (u := 0) (by decide) d).mpr h) (by have := of_decide_eq_false hcar; omega)
    clear hcar hc
    rw [up_on (by decide) h16]
    obtain ⟨hd1, hprev1⟩ := hnext hs
    have hX := hg.on_step hrax (Or.inl h16)
    obtain ⟨X, hXe⟩ : ∃ X, (s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8) = X := ⟨_, rfl⟩
    rw [hXe] at hX ⊢
    clear hXe
    xcut (.look (d + 1))
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, rfl⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hX, hd1, hprev1⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 4 * (x.g.seqLen - (d + 1)) + 4 < 4 * (x.g.seqLen - d) + 2
      omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_mk_fvar_n__far`: the next home from the fold of word 1 begun at its number, or, when the 65 further homes are used up,
the next slot. -/
theorem fv_far {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) (.far d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, h16, hs, hne⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hU : Unit → (1040 ≤ (fvEnd d).toNat ↔ 528 ≤ d + 1) := fun _ => by rw [← fvEnd_eq]; exact up_last (u := 0) (by decide) h16
  have hF : Unit → d + 1 < 528 → fvEnd d + 16#32 = up 0 (d + 1) := fun _ hn => by rw [← fvEnd_eq]; exact up_far (by decide) h16 hn
  have hS1 : Unit → 528 ≤ d + 1 → fvEnd d = up 0 (d + 1) := fun _ hn => by rw [← fvEnd_eq]; exact up_stay (by decide) h16 hn
  have hprev1 : ∀ e, e < d + 1 → x.g.slot (slotAt0 x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt0 x e)) ≠ some x.v := by
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | rfl
    · exact hprev e h
    · exact ⟨hs, hne⟩
  have hd1 : d + 1 < x.g.seqLen := hg.next_lt (fun e he => (hprev1 e he).1)
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  xrun hk
  ·
    have hlt : BitVec.ult (BitVec.setWidth 32 s.regs.r8.toBitVec) 1040#32 = true := by with_reducible assumption
    have hc : BitVec.setWidth 32 s.regs.r8.toBitVec = fvEnd d := by rw [hq]; exact fv_zext _
    rw [hc] at hlt ⊢
    have hn : d + 1 < 528 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      exact Nat.lt_of_not_le fun h => absurd ((hU ()).mpr h) (Nat.not_le.mpr hlt)
    have hsh : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - x.g.lg)))))).toNat &&& 63 = 61 - x.g.lg := shamt8 hg.lg_pos hg.lg_le
    have hX := hg.far_step (v := x.v) (n := d) (w := foldW (foldW (BitVec.ofNat 64 (placeOf (d + 1))) 0#64) (genW1 x.v))
      (by rw [fold_fix (gen_genFixed_genVar hfx), hrdx]) h16 hn
    rw [hF () hn, up_seed (by decide) h16, foldW_reg0 (BitVec.ofNat 64 _), foldW_reg, hrsi, hsh]
    rw [BitVec.mul_comm, show HC = 11400714819323198485#64 from rfl] at hX
    obtain ⟨X, hXe⟩ : ∃ X, ((foldW (foldW (BitVec.ofNat 64 (placeOf (d + 1))) 0#64) (genW1 x.v) * 11400714819323198485#64) >>>
      (61 - x.g.lg)) &&& 18446744073709551608#64 = X := ⟨_, rfl⟩
    rw [hXe] at hX ⊢
    clear hXe
    clear hlt hc
    xcut (.look (d + 1))
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, rfl⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hX, hd1, hprev1⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 4 * (x.g.seqLen - (d + 1)) + 4 < 4 * (x.g.seqLen - d) + 1
      omega
  ·
    have hge : BitVec.ult (BitVec.setWidth 32 s.regs.r8.toBitVec) 1040#32 = false := by with_reducible assumption
    have hc : BitVec.setWidth 32 s.regs.r8.toBitVec = fvEnd d := by rw [hq]; exact fv_zext _
    rw [hc] at hge
    have hn : 528 ≤ d + 1 := (hU ()).mp (by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge
      exact Nat.le_of_not_lt hge)
    rw [hS1 () hn] at hq
    have hX := hg.on_step hrax (Or.inr hn)
    obtain ⟨X, hXe⟩ : ∃ X, (s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8) = X := ⟨_, rfl⟩
    rw [hXe] at hX ⊢
    clear hXe
    clear hge hc
    xcut (.look (d + 1))
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hX, hd1, hprev1⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 4 * (x.g.seqLen - (d + 1)) + 4 < 4 * (x.g.seqLen - d) + 1
      omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_mk_fvar_n__tag`: the tag byte and word 1 of the node at the slot's handle against the call's; a hit returns
the handle, a mismatch goes to `st_mk_fvar_n__chk` with `r11` the handle. -/
theorem fv_tag {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) (.tag d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hr11, hh⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hwl : (slotAt0 x d) < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hb := fixBounds_of_kids hok.wf hkids hfit hfx
  obtain ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩ := hregs
  have hhd : (s.regs.r11.toBitVec >>> 32).toNat = x.g.hdl ((slotAt0 x d)) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr11]; rfl
  have hz32 := hdl_zero_iff hok hg hwl hr11
  have hlenu : x.img.us.length = x.st.cap := hok.arena.len
  have htopc := hok.wf2.top_le
  have hcap32 := hok.wf2.cap_le
  have htop2 := hok.wf2.top_two
  by_cases hs : x.g.slot ((slotAt0 x d)) = 0#64
  ·
    have hh0 : x.g.hdl ((slotAt0 x d)) = 0 := by
      show (x.g.slot ((slotAt0 x d))).toNat / 2 ^ 32 = 0
      rw [hs]; rfl
    have hW1 : (s.regs.r11.toBitVec >>> 32).toNat < x.img.us.length := by
      rw [hhd, hh0]; omega
    have hW32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by rw [hhd, hh0]; decide
    have hu0 : x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32 = 0#32 := by
      rw [hhd, hh0]; exact hok.arena.unit0
    have htn : (BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
        BitVec.ofNat 8 2) = false :=
      tag_unit_zero_neC hu0 (by decide) (by decide)
    have ra0 := FixRun.rd_unit0 (n := 1) (idx := s.regs.r11.toBitVec >>> 32) hB (by omega)
    refine FixRun.wpS_rdU (FixRun.rd_tagU (idx := s.regs.r11.toBitVec >>> 32) (by xent) hW1) (fun rd0 => ?_)
    xstep 4
    rotate_left
    · rename_i he
      exact absurd (htn.symm.trans (beq_iff_eq.mpr he)) (by decide)
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
        ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        hz32, fun h => absurd hs h⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    obtain ⟨v', hv', hin', hh1, hhl, hhw, hlow⟩ := hg.occupied hok.wf hwl hs
    obtain ⟨ent', hent', hev'⟩ := node?_eq_some hv'
    have hspan := hok.wf2.span _ ent' hent'
    have hsm : v'.small = false := inGen_not_small2 hin'
    have hu4 : 4 ≤ v'.units := by
      have := gen_two_le_words v'; unfold Node.units; rw [hsm]; simp only [Bool.false_eq_true, ite_false]; omega
    rw [hev'] at hspan
    obtain ⟨-, hspan⟩ := hspan
    simp only [Handle] at hspan
    have hW4 : (s.regs.r11.toBitVec >>> 32).toNat + 4 ≤ x.img.us.length := by
      rw [hhd]; omega
    have hW32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by
      rw [hhd]; exact hhl
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r11.toBitVec >>> 32))).toNat =
        x.g.hdl ((slotAt0 x d)) := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hhd]; omega
    have hlt : x.g.hdl ((slotAt0 x d)) < x.img.top := by rw [hok.top]; omega
    have ra0 := FixRun.rd_unit0 (n := 1) (idx := s.regs.r11.toBitVec >>> 32) hB (by omega)
    have ra1 : RdOK (s.regs.r15.toBitVec + s.regs.r11.toBitVec >>> 32 * 4#64 + 8#64) 8 :=
      FixRun.rd_unit (n := 8) (c := 8) hB (by omega) (by decide)
    refine FixRun.wpS_rdU (FixRun.rd_tagU (idx := s.regs.r11.toBitVec >>> 32) (by xent) (by omega)) (fun rd0 => ?_)
    refine FixRun.wpS_rdU (FixRun.rd_w1U (idx := s.regs.r11.toBitVec >>> 32) (by xent) (by omega)) (fun rd1 => ?_)
    xrun hk
    ·
      have htne : (BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
          BitVec.ofNat 8 2) = false := by assumption
      rw [hhd] at htne
      have hne : x.st.node? (x.g.hdl ((slotAt0 x d))) ≠ some x.v := by
        refine hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inl fun he => ?_))
        rw [fld_hdrAt_tag, htg] at he
        exact tag_unit_neC htne (by decide) he
      xcut (.chk d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
          ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
          hz32, fun _ => hne⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · omega
    ·
      have hw1ne : (u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) ==
          s.regs.rsi.toBitVec) = false := by assumption
      rw [hhd, hrsi] at hw1ne
      have hne : x.st.node? (x.g.hdl ((slotAt0 x d))) ≠ some x.v := by
        refine hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inr (Or.inl fun he => ?_)))
        rw [he] at hw1ne; simp at hw1ne
      xcut (.chk d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
          ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
          hz32, fun _ => hne⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · omega
    ·
      have htE : BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
          BitVec.ofNat 8 2 := by assumption
      have hw1E : u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) = s.regs.rsi.toBitVec := by assumption
      rw [hhd] at htE hw1E
      rw [hrsi] at hw1E
      have hk3f : genKey3 x.v = false := hr9
      have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us (x.g.hdl ((slotAt0 x d)))) 0 8 = tagOf x.v :=
        ((fld_hdrAt_tag _ _).trans (tag_unit_eqC htE (by decide))).trans htg.symm
      have hv := hg.hit_fix2 hok.wf hok.arena hp hfx hb hwl hs hh htag hw1E
        (fun hk => by rw [hk3f] at hk; cases hk)
      xend
      refine fv_out hxy <| fix_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_, AppKeep.refl _⟩ ?_
      · rw [hval]; exact intern2_hit hok.wf hv
      · intro w _ hle
        rw [hval] at hle
        exact absurd hle (Nat.not_le.mpr hlt)
      · intro hgt
        rw [hval] at hgt
        exact absurd hgt (Nat.lt_asymm hlt)
      · show m ⊨ _
        rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem fv_mmiss {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) (.mmiss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hz⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : (slotAt0 x d) < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = (slotAt0 x d) := by omega
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  have hin : inGen x.v = true := by simp [inGen, hfx]
  have hun : x.v.units = 2 * x.v.words := gen_units2 hin
  have hwd := genFixed_words hfx
  have hu6 : 6 ≤ x.v.units := by omega
  have hu8 : x.v.units ≤ 8 := by omega
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; omega
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  xstep 9
  ·
    xend; exact fv_out hxy (fix_exh hsp h14 h15 hdf hkept hm)
  ·
    xend; exact fv_out hxy (fix_exh hsp h14 h15 hdf hkept hm)
  · have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    have hroom := ‹(BitVec.ofNat 64 x.img.limit).ult _ = false›
    have hroomU : x.img.top + x.img.top % 2 + x.v.units ≤ x.img.us.length := by
      have h := GenChunkMk.ult_false hroom
      simp only [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, hr8] at h
      omega
    have htl : x.img.top < x.img.us.length := by omega
    have hplace := GenChunkMk.place_code (top := x.img.top) (by omega)
    have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
    have hPl : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_ofNat]; omega
    refine FixRun.wpS_fixPut (us := x.img.us) (ss := x.g.slots) (pb := BitVec.ofNat 64 (x.img.top + x.img.top % 2))
      (j := slotAt0 x d) (F := ?FF) (by xent) (hP.2.unit (i := BitVec.ofNat 64 x.img.top) rfl (by rw [hT]; exact hok.floor) (by rw [hT]; omega) hcap)
      (by rw [hlen]; exact hG') hS hplace hcap (by rw [hT]; exact htl)
      (by rw [hPl]; omega) hrax (by rw [hlen]; exact hwl) ?_
    intro st
    have hsm : x.v.small = false := inGen_not_small2 hin
    have hplS : placeU x.st.top x.v = x.st.top + x.st.top % 2 := by
      unfold placeU; rw [hsm]; rfl
    have hpl : placeU x.img.top x.v = x.img.top + x.img.top % 2 := by
      unfold placeU; rw [hsm]; rfl
    have habs := hg.absent hok.wf hin (notLet_of_key3 hr9) hz (fun e he => (hprev e he).2)
    have hroom' : placeU x.st.top x.v + x.v.units ≤ x.st.cap := by
      rw [hplS]; have := hok.top; have := hok.limit; omega
    have hlim : x.g.count < x.g.limit := by
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcnt
      omega
    obtain ⟨st', hint, hok', hg', hp'⟩ := StoreImgOK2.miss_fix hok hg hp hfx hkids hfit habs hroom'
      (HdrOK.or_high hdi hhdr (hash32 x.v) (hash32_lt _)) (FvrW.or_high hdi hfv (hash32 x.v) (hash32_lt _))
      (NatBitOK.or_high hdi hnb (hash32 x.v) (hash32_lt _))
      hz (fun e he => (hprev e he).1) hlim
    have hg'' : GenOKx st' (x.g.put ((slotAt0 x d)) (slotWord x.v (x.img.top + x.img.top % 2))) := by
      rw [hok.top, ← hplS]; exact hg'
    have hrx : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat =
        x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have h32 : x.img.top + x.img.top % 2 < 2 ^ 32 := by omega
    have h9 : BitVec.ofNat 64 x.img.top + s.regs.r8.toBitVec + 1#64 &&& 18446744073709551614#64 =
        BitVec.ofNat 64 (x.img.top + x.img.top % 2 + x.v.units) := by
      apply BitVec.eq_of_toNat_eq
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, hr8]
      omega
    have hc1 : BitVec.ofNat 64 x.g.count + 1#64 = BitVec.ofNat 64 (x.g.count + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      omega
    have hfresh : ∀ w ∈ freshW x.v, Fresh02 x.img
        (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat w := by
      intro w hw _
      rw [hrx, ← hpl]
      rcases freshW_cases hfx hw with rfl | ⟨rfl, h4', hk3'⟩
      · exact fixWs2_w2 (by rw [hpl]; omega)
      · show u64At (fixWs2 x.img.us x.img.top x.v _) (placeU x.img.top x.v + 6) = 0
        rw [fixWs2_w3 h4' (by rw [hpl]; omega), ConLecheX86.Prove.Store.genW3_of_not_key hk3']
        rfl
    have hpad : Pad02 x.img (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat := by
      intro hlt
      have hlt' : x.img.top < placeU x.img.top x.v := by rw [hpl, ← hrx]; exact hlt
      exact fixWs2_pad hlt' htl
    have hint' : x.st.intern2 x.v = some ((BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat, st') := by
      rw [hrx, hok.top, ← hplS]; exact hint
    have e3 : x.img.top + x.img.top % 2 + 2 + 1 = x.img.top + x.img.top % 2 + 3 := rfl
    have e5 : x.img.top + x.img.top % 2 + 4 + 1 = x.img.top + x.img.top % 2 + 5 := rfl
    have e7 : x.img.top + x.img.top % 2 + 6 + 1 = x.img.top + x.img.top % 2 + 7 := rfl
    xstep 2
    rotate_left
    ·
      have h88 : s.regs.r8.toBitVec = 8#64 := by assumption
      have hu8' : x.v.units = 8 := by rw [← hr8, h88]; rfl
      have h4w : x.v.words = 4 := by omega
      refine FixRun.wpS_fixW3z (F := ?FG) (by xent)
        (by simpa only [List.length_set] using hP.2.unit (i := BitVec.ofNat 64 (x.img.top + x.img.top % 2)) rfl (by rw [hPl]; exact Nat.le_trans hok.floor (Nat.le_add_right _ _)) (by rw [hPl]; omega) hcap)
        (by simpa only [List.length_set] using hcap) (by simp only [List.length_set]; rw [hPl]; omega) ?_
      xrun hk
      xend
      refine fv_out hxy <| fix_ret st' (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (x.g.put ((slotAt0 x d)) (slotWord x.v (x.img.top + x.img.top % 2)))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨hint', hok', hg'', hp', Grow2.fix _ _ _ hfx, rfl, rfl, hfresh, hpad, ⟨rfl, rfl⟩⟩ ?_
      show m ⊨ _
      rw [hT, hPl, hi, hr10, slot_or h32, ofNat_shl32, hrsi, h9, hc1, hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells, GenImg.put_n]
      simp only [fixImg2, fixWs2, GenImg.put, h4w, ite_true, hrdx, fv_w0_lo, fv_w0_hi]
      rw [hpl, hu8']
      rw [e3, e5, e7, hu8'] at hm
      xsep hm
    ·
      xrun hk
      have h88 : (s.regs.r8.toBitVec == 8#64) = false := by assumption
      have h3w : x.v.words = 3 := by
        rcases hwd with h | h
        · exact h
        · exfalso
          have hr8'' : s.regs.r8.toBitVec = 8#64 := by
            apply BitVec.eq_of_toNat_eq; rw [hr8, hun, h]; rfl
          rw [hr8''] at h88; simp at h88
      have hn4 : ¬ x.v.words = 4 := by omega
      have hu6' : x.v.units = 6 := by omega
      xend
      refine fv_out hxy <| fix_ret st' (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (x.g.put ((slotAt0 x d)) (slotWord x.v (x.img.top + x.img.top % 2)))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨hint', hok', hg'', hp', Grow2.fix _ _ _ hfx, rfl, rfl, hfresh, hpad, ⟨rfl, rfl⟩⟩ ?_
      show m ⊨ _
      rw [hT, hPl, hi, hr10, slot_or h32, ofNat_shl32, hrsi, h9, hc1, hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells, GenImg.put_n]
      simp only [fixImg2, fixWs2, GenImg.put, hn4, ite_false]
      rw [hpl, hu6']
      rw [e3, e5, hu6'] at hm
      xsep hm

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_mk_fvar_n__miss`: the header of `fvar idx ty` (from `ty`'s header unit, `ty` = word 1's high half; bit 11 iff
`idx >= 8`) into `rdi`, the size into `r8`: `st_gen_fix0`'s registers for the miss words. -/
theorem fv_miss {k : Nat} (hk : XInfixAt fvCode k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (y : MkFVar.Args) (hxy : x = fvX y)
    (R : SepProp) (ra : Int64) (t : MachineData) (d : Nat) :
    (fvCuts x y R ra t).Region (MkFVar.mkFVarNC.Outcome 0 y R ra t) (.miss d) := by
  have hv : x.v = Node.e (.fvar y.idx y.ty) := by rw [hxy]
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, ⟨hrsi, hrdx, hr9, htg, hdi, hq⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩, hz⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hty : (x.st.decodeE y.ty).isSome := by have h := hkids; rw [hv] at h; exact h
  have hidx : y.idx < 2 ^ 32 := by have h := hfit; rw [hv] at h; exact of_decide_eq_true h
  obtain ⟨vty, hvty⟩ := live_of_decodeE hty
  obtain ⟨htyl, hty32⟩ := live_facts hok hvty
  have hsh : (s.regs.rsi.toBitVec >>> 32).toNat = y.ty := by
    rw [hrsi, hv]; exact pack_shr32 hidx hty32
  have hW : (s.regs.rsi.toBitVec >>> 32).toNat < x.img.us.length := by rw [hsh]; omega
  simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  xrun hk
  xcut (.mmiss d)
  · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩, ?_,
      ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩, hz⟩
    rw [hv]
    refine ⟨hdr32 _, hdr_fvar5 hsh (live_hdr hok hvty).lp (live_hdr hok hvty).nres (cmov_b_lt y.idx) (cmov_fvr hdi),
      trivial, ?_, by rw [← hv]; exact hrsi, rfl, rfl, rfl⟩
    refine ⟨?_, fvar_cls (cmov_b_lt y.idx) (cmov_fvr hdi)⟩
    show decide (ConLecheX86.Prove.Store.fld _ 11 1 = 1) = decide (8 ≤ y.idx)
    exact fvar_fvr (cmov_b_lt y.idx) (cmov_b_eq y.idx) (cmov_fvr hdi)
  · rw [hsp, h14, h15, hrcx] at hm
    simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
    xsep hm

/-- **`st_mk_fvar_n` meets its contract** at every placement `k` of the code: the composition of the eight regions. -/
theorem fvn_meets_code {k : Nat} (hk : XInfixAt fvCode k) :
    MkFVar.mkFVarNC.Meets 0 (Kraken.Labels.label! "st_mk_fvar_n") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fvCuts (fvX y) y R ra t).runs_label
    (fun | .entry => fv_entry hk _ y rfl R ra t
         | .probe d => fv_probe hk _ y rfl R ra t d
         | .look d => fv_look hk _ y rfl R ra t d
         | .chk d => fv_chk hk _ y rfl R ra t d
         | .far d => fv_far hk _ y rfl R ra t d
         | .tag d => fv_tag hk _ y rfl R ra t d
         | .miss d => fv_miss hk _ y rfl R ra t d
         | .mmiss d => fv_mmiss hk _ y rfl R ra t d)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-! ## The door -/

omit [XHost] in
theorem lt29_of_shr {w : BitVec 64} (h : w >>> 29 = 0#64) : w.toNat < 2 ^ 29 := by
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at e
  have := w.isLt
  omega

/-- `st_mk_fvar`: `idx >= 2^29` gives up; otherwise the jump to the second entry. -/
theorem fd_entry {k : Nat} (hk : XInfixAt fvd k)
    (hn : MkFVar.mkFVarNC.Meets 0 (Kraken.Labels.label! "st_mk_fvar_n"))
    (y : MkFVar.Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "st_mk_fvar" MkFVar.mkFVarC y R ra t).Region (MkFVar.mkFVarC.Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hgi, hty, hdi, hsi⟩, hacc, hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [show MkFVar.mkFVarC.pre y t.noMem = (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.img ∗
    GenCells t.noMem.regs.r14.toBitVec y.g) from rfl]
  rw [← h14, ← h15]
  xrun hk
  · xend
    exact exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept (by simpa only [h14, h15] using hm)
  · have hlow : y.idx < 2 ^ 29 := by rw [← hdi]; exact lt29_of_shr ‹_›
    refine exit_runs (fun m hm => ?_)
    refine jump_any (C := MkFVar.mkFVarC) (x := y) (xf := y) (F := emp) hn
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ h => h) ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · simp only [MkFVar.mkFVarNC, emp_sepConj, MachineData.noMem]; exact hm
    · exact ⟨hgi, by omega, hty, hdi, hsi⟩
    · exact hacc
    · exact hstk
    · intro u
      simp only [MkFVar.mkFVarNC, MkFVar.mkFVarC, sepConj_emp, MachineData.noMem, h14, h15, Store.mkFVar2, Store.mkFVarN2,
        if_pos hlow]
      exact entails_refl _

/-- **`st_mk_fvar` meets its contract** at every placement `k` of the code. -/
theorem fv_meets_code {k : Nat} (hk : XInfixAt fvCode k) :
    MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
  have hkd : XInfixAt fvd k :=
    hk.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts "st_mk_fvar" MkFVar.mkFVarC y R ra t).runs_label (fun | .entry => fd_entry hkd (fvn_meets_code hk) y R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.Store.GenMk
