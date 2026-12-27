import ConLecheX86.F2.Prove.F9.DeclTbl30C16R
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.FlushIface
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.F2.Prove.F9.FlushIfaceR
import ConLecheX86.F2.Prove.F9.MemoWords
import ConLecheX86.F2.Prove.F9.EdgeWords

/-!
# The text of `rg_drv_fold`

The release's `drv_fold` with the names `rg_drv_fold` and `rg_decl_step` (a program has every label once). The proof is the
release's (`ConLecheX86/F2/Cap16/DrvFoldFR.lean`), which holds for every interface, with the names changed.
-/

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Model (fold declStep Parts)
open ConLecheX86.Prove.F9.Flush (BndW BndCells FlushI LArgs)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit MemoCells StartCells StartStep RiseCells RiseStep)
open ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Decl ConLecheX86.Prove.F9.Decl.Cap16Fold

open ConLecheX86.F2.Cap16.DrvFoldR (nextCur CurLaws)

namespace Doppio.Par.FoldR

/-! ## The text -/

def b0C : Program := ⸨prog|
rg_drv_fold:
  pushq %rbx
  pushq %r12
  pushq %r13
  movq 1200(%r14), %r12
  cmpq 1096(%r14), %r12
  ja cl_exhausted
  movq 1192(%r14), %r13
  leaq (%r13,%r12,4), %r12
  movl $2, %ebx⸩

def b1C : Program := ⸨prog|
rg_drv_fold__loop:
  cmpq %r12, %r13
  je rg_drv_fold__done
  movl (%r13), %edi
  cmpq 1088(%r14), %rdi
  jae cl_exhausted
  movl $-1, 3744(%r14)
  movq $0, 3832(%r14)
  movq $0, 3824(%r14)
  movq %rbx, %rax
  shlq $32, %rax
  orq %rax, %rdi
  callq rg_decl_step
  cmpl $2147483648, 3860(%r14)
  jae cl_exhausted
  addl $1, 3860(%r14)
  movl $0, 3856(%r14)
  movl (%r13), %eax
  shlq $5, %rax
  addq 1080(%r14), %rax
  movzbl (%rax), %ecx
  subl $2, %ecx
  cmpl $2, %ecx
  ja rg_drv_fold__kept
  movl 16(%rax), %edx
  cmpl %edx, %ebx
  cmovbl %edx, %ebx
  movl 20(%rax), %edx
  cmpl %edx, %ebx
  cmovbl %edx, %ebx⸩

def b1K : Program := ⸨prog|
rg_drv_fold__kept:
  cmpq $0, 2184(%r14)
  je rg_drv_fold__next
  movq 72(%r14), %rax
  cmpq 2056(%r14), %rax
  ja rg_drv_fold__flush
  movq 152(%r14), %rax
  cmpq 2064(%r14), %rax
  jb rg_drv_fold__flush
  movq 216(%r14), %rax
  cmpq 2072(%r14), %rax
  jb rg_drv_fold__flush
  movq 280(%r14), %rax
  cmpq 2080(%r14), %rax
  jb rg_drv_fold__flush
  movq 344(%r14), %rax
  cmpq 2088(%r14), %rax
  ja rg_drv_fold__flush
  movq 584(%r14), %rax
  subq 576(%r14), %rax
  cmpq $4194304, %rax
  jb rg_drv_fold__flush
  movq 1528(%r14), %rax
  subq 1520(%r14), %rax
  cmpq $2097152, %rax
  jb rg_drv_fold__flush
  movq 1568(%r14), %rax
  subq 1560(%r14), %rax
  cmpq $4194304, %rax
  jae rg_drv_fold__next⸩

def b3C : Program := ⸨prog|
rg_drv_fold__next:
  addq $4, %r13
  jmp rg_drv_fold__loop⸩

def b2 : Program := ⸨prog|
rg_drv_fold__flush:
  callq cap_flush⸩

def b4 : Program := ⸨prog|
rg_drv_fold__done:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

/-- The directives of `rg_drv_fold`. -/
def codeR : Program := b0C ++ b1C ++ b1K ++ b2 ++ b3C ++ b4

variable [XHost] (I : Iface) (L : FlushI I)

/-- A load whose fact the proof supplies. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (a : BitVec 64) (w : Width) (v : w.type) (hr : MemRd (Satisfies P) a w v)
    (h : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hr

omit [XHost] in
/-- The kind's test as the text makes it: tag 2, 3 or 4. -/
theorem kind_word {w : BitVec 64} : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 w) - 2#32) = false ↔ (2 ≤ w.toNat % 256 ∧ w.toNat % 256 ≤ 4) := by
  have h : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).toNat = w.toNat % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_sub, h]
  simp only [BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- Two times 'the later one', by `cmpl` and `cmovbl`. -/
theorem max_word (a b c : BitVec 32) : (BitVec.setWidth 64 (if (if a.ult b = true then b else a).ult c = true then c else (if a.ult b = true then b else a))).toNat =
    max (max a.toNat b.toNat) c.toNat := by
  have hz : ∀ v : BitVec 32, (BitVec.setWidth 64 v).toNat = v.toNat := fun v => by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))
  have h1 : (if a.ult b = true then b else a).toNat = max a.toNat b.toNat := by
    split
    · rename_i h; rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h; lia
    · rename_i h; rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h; lia
  rw [hz]
  generalize (if a.ult b = true then b else a) = m at h1 ⊢
  split
  · rename_i h; rw [BitVec.ult_eq_decide, decide_eq_true_eq, h1] at h; lia
  · rename_i h; rw [BitVec.ult_eq_decide, decide_eq_true_eq, h1] at h; rw [h1]; lia

/-- The cells in another form. -/
theorem wpS_as {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (hw : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) := fun m hm => hw m (hm.mono h)

/-- A block may use one memory of its cells. -/
theorem wpS_mem {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (h : ∀ m, Satisfies P m → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := fun m hm => h m hm m hm

omit [XHost] in
/-- The entry `i` of ORDER, by its address. -/
theorem rd_ord {P F : SepProp} {ob ea : BitVec 64} {os : List (BitVec 32)} {i : Nat} (h : P ⊢ (ob ↦₃₂* os) ∗ F)
    (hi : i < os.length) (hb : 4 * i < 2 ^ 64) (hea : ea = ob + BitVec.ofNat 64 (4 * i)) :
    MemRd (Satisfies P) ea .W32 (os.getD i 0#32) := by
  have := MemRd.of_words32_in (ea := ea) (off := 4 * i) h (by subst hea; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by lia)
  rwa [show 4 * i / 4 = i by lia] at this

omit [XHost] in
theorem rdi_word {k : BitVec 32} {b : BitVec 64} {c : Nat} (hb : b.toNat = c) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 k ||| b <<< 32 = BitVec.ofNat 64 (k.toNat + 2 ^ 32 * c) := by
  have hk := k.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := k.toNat) (by lia),
    Nat.mod_eq_of_lt (a := c * 2 ^ 32) (by lia), Nat.mod_eq_of_lt (a := k.toNat + 2 ^ 32 * c) (by lia), Nat.or_comm, Nat.mul_comm c,
    ← Nat.two_pow_add_eq_or_of_lt hk c, Nat.add_comm]

/-! ## The cuts: the entry `i` of ORDER, the state -/

inductive CutC (St G : Type) | entry | loop (i : Nat) (σ : St) (g : G) | kept (i : Nat) (σ : St) (g : G) | flush (i : Nat) (σ : St) (g : G) | next (i : Nat) (σ : St) (g : G)

/-- The registers in the loop: `r13` = the entry `i`'s address, `r12` = the end's, `rbx` = the cursor. -/
def RegsC (Cu : I.P.St → I.G → Prop) (x : DArgs I) (t : MachineData) (i : Nat) (σ : I.P.St) (g : I.G) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r12.toBitVec = x.ob + BitVec.ofNat 64 (4 * x.os.length) ∧ s.regs.r13.toBitVec = x.ob + BitVec.ofNat 64 (4 * i) ∧ s.regs.rbx.toBitVec.toNat = I.cur σ ∧ Cu σ g

/-- The frame and the cells in the loop. -/
def MemC (x : DArgs I) (R : SepProp) (ra : Int64) (t : MachineData) (σ : I.P.St) (g : I.G) (b : BitVec 64) : SepProp :=
  ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (b ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (b - 8#64) 8 ∗ memRegion x.lo ((b - 8#64).toNat - x.lo.toNat) ∗ ((Cells I x.S x.B x.d σ g ∗ OrderCells x.S x.ob x.os) ∗ R)

def cutsC (Cu : I.P.St → I.G → Prop) (x : DArgs I) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (CutC I.P.St I.G) where
  lab
    | .entry => "rg_drv_fold" | .loop .. => "rg_drv_fold__loop" | .kept .. => "rg_drv_fold__kept" | .flush .. => "rg_drv_fold__flush" | .next .. => "rg_drv_fold__next"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s
    | .loop i σ g => fun s => RegsC I Cu x t i σ g s ∧ i ≤ x.os.length ∧ FoldF I L.Fl x.σ0 x.g0 (x.rs.take i) σ g ∧
        ((∀ r ∈ x.rs, L.LiveF σ g r) ∧ OwnV I x.d x.os x.rs σ) ∧ I.LoOK g x.lo ∧ ((L.bnd x.S x.B σ g).small = 0#64 ∨ L.Tiled σ g)
    | .kept i σ g | .next i σ g => fun s => RegsC I Cu x t i σ g s ∧ i < x.os.length ∧ FoldF I L.Fl x.σ0 x.g0 (x.rs.take (i + 1)) σ g ∧
        ((∀ r ∈ x.rs, L.LiveF σ g r) ∧ OwnV I x.d x.os x.rs σ) ∧ I.LoOK g x.lo ∧ ((L.bnd x.S x.B σ g).small = 0#64 ∨ L.Tiled σ g)
    | .flush i σ g => fun s => RegsC I Cu x t i σ g s ∧ i < x.os.length ∧ FoldF I L.Fl x.σ0 x.g0 (x.rs.take (i + 1)) σ g ∧
        ((∀ r ∈ x.rs, L.LiveF σ g r) ∧ OwnV I x.d x.os x.rs σ) ∧ I.LoOK g x.lo ∧ L.Tiled σ g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((Cells I x.S x.B x.d x.σ0 x.g0 ∗ OrderCells x.S x.ob x.os) ∗ StackCells x.lo s.noMem) ∗ R))
    | .loop _ σ g | .kept _ σ g | .flush _ σ g | .next _ σ g => fun s => SepProp.Satisfies (MemC I x R ra t σ g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 4 * x.os.length + 4
    | .loop i _ _ => fun _ => 4 * (x.os.length - i) + 3
    | .kept i _ _ => fun _ => 4 * (x.os.length - i) + 2
    | .flush i _ _ => fun _ => 4 * (x.os.length - i) + 1
    | .next i _ _ => fun _ => 4 * (x.os.length - i)

/-! ## The regions -/

theorem r_entryR {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) {k : Nat} (hk : XInfixAt codeR k) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t) :
    (cutsC I L Cu x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept⟩ := hpre
  obtain ⟨h14t, h15t, hshape, hos32, hrecs, hliveA, hlok, hroom, htl, hc2, hcok⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, hrO, harea⟩ := hacc
  simp only [room] at hroom
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14t
  have hroom32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; lia
  have harea' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 32) hroom32
  have hr1200 : X86WP.RdOK (s.regs.r14.toBitVec + 1200#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1200 8 (by lia))
  have hr1096 : X86WP.RdOK (s.regs.r14.toBitVec + 1096#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1096 8 (by lia))
  have hr1192 : X86WP.RdOK (s.regs.r14.toBitVec + 1192#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1192 8 (by lia))
  simp only [Cells, DeclCells, OrderCells, StackCells]
  rw [stack_split hroom32, frame32, ← h14]
  obtain ⟨hbx, hbp, h12', h13', h14', h15'⟩ := hsaved
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' hdf hkept, by xdrop hm⟩
  ·
    xcut (.loop 0 x.σ0 x.g0)
    · refine ⟨⟨by show s.regs.rsp.toBitVec - 24#64 + 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hbp, h14', h15', hdf, hkept, ?_, by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm, by rw [hc2]; rfl, C.start hc2 hcok⟩, Nat.zero_le _,
        by simpa using (FoldF.nil : FoldF I L.Fl x.σ0 x.g0 [] x.σ0 x.g0), ⟨hliveA, hrecs.2.2⟩, hlok, htl⟩
      show x.ob + BitVec.ofNat 64 x.os.length * 4#64 = _
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    · rw [hbx, h12', h13'] at hm
      simp only [MemC, Cells, DeclCells, OrderCells]
      rw [← h14]
      xnorm_at hm
      xnormt
      xsep hm
    · show 4 * (x.os.length - 0) + 3 < 4 * x.os.length + 4; lia

set_option maxHeartbeats 8000000 in
/-- The loop's head: the end, or one record through `rg_decl_step`, and the cursor behind it. -/
theorem r_loopR {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) (N : StartStep L) (E : RiseStep L) {k : Nat} (hk : XInfixAt codeR k)
    (hs : (stepC I).Meets 0 (Kraken.Labels.label! "rg_decl_step")) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t)
    (hal : Kraken.X64.Stack.EntryAligned t) (i : Nat) (σ : I.P.St) (g : I.G) :
    (cutsC I L Cu x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) (.loop i σ g) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hbx, hcok⟩, hi, hfold, ⟨hliveA, hownA⟩, hlok, htl⟩ := hpre
  have hinv : I.Inv σ g := inv_loop I hmem
  obtain ⟨h14t, h15t, hshape, hos32, ⟨hlen, hrecs, -⟩, -, -, hroom, -⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, hrO, harea⟩ := hacc
  simp only [room] at hroom
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hcl := I.cur_lt _ _ (C.ok hcok)
  have hr1088 : X86WP.RdOK (s.regs.r14.toBitVec + 1088#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1088 8 (by lia))
  have hr1080 : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1080 8 (by lia))
  have hw3744 : X86WP.WrOK (s.regs.r14.toBitVec + 3744#64) 4 := by
    rw [h14S]; exact hwS.sub 3744 4 (by lia)
  have hw3832 : X86WP.WrOK (s.regs.r14.toBitVec + 3832#64) 8 := by
    rw [h14S]; exact hwS.sub 3832 8 (by lia)
  have hw3824 : X86WP.WrOK (s.regs.r14.toBitVec + 3824#64) 8 := by
    rw [h14S]; exact hwS.sub 3824 8 (by lia)
  have hw3856 : X86WP.WrOK (s.regs.r14.toBitVec + 3856#64) 4 := by
    rw [h14S]; exact hwS.sub 3856 4 (by lia)
  have hw3860 : X86WP.WrOK (s.regs.r14.toBitVec + 3860#64) 4 := by
    rw [h14S]; exact hwS.sub 3860 4 (by lia)
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroomT : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsR : X86WP.RdOK s.regs.rsp.toBitVec 32 := by
    have h := (harea.guard (slack := 32) hroomT).1
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) = 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  have heq13 : s.regs.r13.toBitVec = s.regs.r12.toBitVec ↔ i = x.os.length := by
    rw [h12, h13]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h2 := congrArg BitVec.toNat (BitVec.add_right_inj x.ob |>.mp h)
    simp only [BitVec.toNat_ofNat] at h2
    lia
  simp only [MemC, Cells, DeclCells, OrderCells]
  rw [← h14S]
  have hr0 : X86WP.RdOK s.regs.r13.toBitVec 4 ∨ x.os.length ≤ i := by
    rcases Nat.lt_or_ge i x.os.length with h | h
    · left; rw [h13]; exact hrO.sub (4 * i) 4 (by lia)
    · exact Or.inr h
  xstep 3
  case ht =>
    rename_i hge
    have hn : i = x.os.length := heq13.mp (by simpa using hge)
    subst hn
    have hall : x.rs.take x.os.length = x.rs := by rw [← hlen, List.take_length]
    have hfold' : FoldF I L.Fl x.σ0 x.g0 x.rs σ g := hall ▸ hfold
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, hbp, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · apply sysv_ret_mem (by lia)
      simp only [foldFC]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (fun m' hm' => ⟨(σ, g), pure_intro hfold' m' hm'⟩)))) ?_
      simp only [StackCells, MachineData.noMem]
      rw [stack_split hroomT, frame32, memRegion_zero, ← hrsp8]
      rw [← hsp]
      simp only [Cells, DeclCells, OrderCells]
      rw [← h14S]
      have h1 := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))
        (show m ⊨ ((s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec)) ∗
          (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
            ((Cells I s.regs.r14.toBitVec x.B x.d σ g ∗ OrderCells s.regs.r14.toBitVec x.ob x.os) ∗ R)) from by simp only [Cells, DeclCells, OrderCells]; xsep hm)
      simp only [Cells, DeclCells, OrderCells] at h1
      xnormt
      xsep h1
  rename_i hlt
  simp only [N.split, StartCells]
  have hin : i < x.os.length := Nat.lt_of_le_of_ne hi (fun h => by simp [heq13.mpr h] at hlt)
  have hi' : i < x.rs.length := by lia
  have hr4 : X86WP.RdOK s.regs.r13.toBitVec 4 := hr0.resolve_right (by lia)
  obtain ⟨kw, hkw⟩ : ∃ w, x.os.getD i 0#32 = w := ⟨_, rfl⟩
  have hkz : BitVec.setWidth 64 kw = BitVec.ofNat 64 kw.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  refine wpS_rd _ .W32 _ (rd_ord (F := ?Fr) (os := x.os) (ob := x.ob) (i := i) ?hP hin (by lia) h13) (fun hr => ?_)
  case hP => xent
  rw [hkw] at hr
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14 h15 hdf hkept, by xdrop hm⟩
  have hkn' : kw.toNat < x.d.n := by
    have h32 := kw.isLt
    have hkn : BitVec.ult (BitVec.setWidth 64 kw) (BitVec.ofNat 64 x.d.n) = true := by with_reducible assumption
    rw [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia),
      Nat.mod_eq_of_lt (by obtain ⟨h1, h2, h3, -⟩ := hshape; lia)] at hkn
    simpa using hkn
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from hrsp8]
    exact harea.below hroomT
  have hroomS : x.lo.toNat + (4096 + 48) ≤ (s.regs.rsp.toBitVec - 8).toNat := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 from hrsp8,
      BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; lia)]
    simp only [BitVec.toNat_ofNat]; lia
  clear hr
  obtain ⟨q, hq⟩ : ∃ q, BitVec.setWidth 64 kw ||| s.regs.rbx.toBitVec <<< 32 = q := ⟨_, rfl⟩
  have hqw := hq.symm.trans (rdi_word (k := kw) hbx hcl)
  rw [hq]
  refine wpS_as (P' := (StartCells s.regs.r14.toBitVec 4294967295#32 0#64 0#64 ∗ N.rest s.regs.r14.toBitVec x.B σ g) ∗ ?Fs) ?hS ?_
  case hS => simp only [StartCells]; xent
  refine wpS_as (sepConj_mono_left (N.fill _ _ σ g hinv)) ?_
  have hfl1 := N.fl σ g hinv
  have hlo1 := N.lo σ g x.lo hinv hlok
  have hsm1 := N.small x.S x.B σ g hinv
  obtain ⟨σ1, hσ1⟩ : ∃ a, N.st σ g = a := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ a, N.lay σ g = a := ⟨_, rfl⟩
  rw [hσ1, hg1]
  rw [hσ1, hg1] at hfl1 hsm1
  rw [hg1] at hlo1
  obtain ⟨hcu1, hcok1⟩ := C.flush _ _ _ _ hcok hfl1
  have hfold1 : FoldF I L.Fl x.σ0 x.g0 (x.rs.take i) σ1 g1 := FoldF.flush hfold hfl1
  have hliveA1 : ∀ r ∈ x.rs, L.LiveF σ1 g1 r := fun r hr => L.liveF_flush _ _ _ _ _ (hliveA r hr) hfl1
  have hownA1 : OwnV I x.d x.os x.rs σ1 := hownA.flush L hliveA hfl1
  have hlok1 : I.LoOK g1 x.lo := hlo1
  have htl1 : (L.bnd x.S x.B σ1 g1).small = 0#64 ∨ L.Tiled σ1 g1 := htl.imp (fun h => hsm1.trans h) (fun h => L.tiled_flush _ _ _ _ h hfl1)
  have hbx1 : s.regs.rbx.toBitVec.toNat = I.cur σ1 := hbx.trans hcu1.symm
  have hcl1 := I.cur_lt _ _ (C.ok hcok1)
  have hqw1 := hqw
  rw [← hcu1] at hqw1
  refine wpS_mem (fun mj hmj => ?_)
  have hinv1 : I.Inv σ1 g1 := I.inv_of _ _ _ _ mj _ hmj
  clear hmj
  xcallHe hs with (⟨x.S, x.B, x.d, σ1, g1, kw.toNat, x.rs[i]'hi', x.lo⟩ : KArgs I) (frame := F)
  case hd => lia
  case hmem =>
    simp only [stepC, Cells, DeclCells, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    rw [← h14S]
    xnormt
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this
    rw [← hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨h14S, by rw [h15]; exact h15t, hqw1, hkn', kw.isLt, hshape, by rw [← hkw]; exact ⟨hrecs _ hi' (by rw [hkw]; exact hkn'), hownA1 _ hi' (by rw [hkw]; exact hkn')⟩,
      L.liveF_live _ _ _ (hliveA1 _ (List.getElem_mem hi')), hlok1, hroomS, C.ok hcok1⟩
  case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea8⟩
  case hstk => exact harea8.guard (by have := harea8.1; lia)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans (by simpa only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] using h14) (by simpa only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] using h15) (by first | exact Kept.intro | exact hkept), by xdrop hm'⟩))
  case hret =>
    intro s2 _
    simp only [stepC]
    refine wpS_open1 (fun p hp => ?_)
    obtain ⟨hstep, hgrow⟩ := hp
    have hfoldF : FoldF I L.Fl x.σ0 x.g0 (x.rs.take (i + 1)) p.1 p.2 :=
      foldF_take_succ I L.Fl hi' hfold1 hstep hgrow
    have hlive' : ∀ r ∈ x.rs, L.LiveF p.1 p.2 r :=
      fun r hr => L.liveF_step _ _ _ _ _ _ (hliveA1 r hr) hstep hgrow
    have hown' : OwnV I x.d x.os x.rs p.1 := hownA1.grows I (fun r hr => L.liveF_live _ _ _ (hliveA1 r hr)) hgrow
    have hlok' : I.LoOK p.2 x.lo := I.lo_grows _ _ _ _ _ hgrow hlok1
    have hsm' : (L.bnd x.S x.B p.1 p.2).small = (L.bnd x.S x.B σ1 g1).small :=
      L.small_step _ _ _ _ _ _ _ hstep hgrow
    have htl' : (L.bnd x.S x.B p.1 p.2).small = 0#64 ∨ L.TiledB p.1 p.2 :=
      htl1.imp (fun h => hsm'.trans h) (fun h => L.tiled_step _ _ _ _ _ h hinv1 (hliveA1 _ (List.getElem_mem hi')) hstep hgrow)
    simp only [Cells, DeclCells, afterCall]
    rw [← h14S]
    refine wpS_mem (fun mi hmi => ?_)
    have hinv' : I.Inv p.1 p.2 := I.inv_of _ _ _ _ _ _ (Satisfies.mono (by xent) hmi)
    clear hmi
    have hrec := hrecs i hi' (by rw [hkw]; exact hkn')
    rw [hkw] at hrec
    obtain ⟨hcur', hcok'⟩ := C.step x.d kw.toNat x.rs[i] σ1 g1 p.1 p.2 hshape hkn' hrec (hliveA1 _ (List.getElem_mem hi')) hinv1 hinv' hcok1 hstep hgrow
    obtain ⟨hncap, hdwl, hcapb, -, -, -, hdbw⟩ := id hshape
    have hk4 : 4 * kw.toNat + 3 < x.d.dw.length := by lia
    have hrD : X86WP.RdOK x.d.db (8 * x.d.dw.length) := hwD
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StackCells, memRegion_zero]
    xnorm
    rw [E.split]
    simp only [RiseCells]
    obtain ⟨nw, hnw⟩ : ∃ w, E.num p.1 p.2 = w := ⟨_, rfl⟩
    rw [hnw]
    xstep 2
    case ht =>
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14 h15 rfl hkept, by xdrop hm⟩
    rename_i hnl
    have hnl' : (E.num p.1 p.2).toNat < 2 ^ 31 := by
      rw [hnw]; rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hnl; exact Nat.lt_of_lt_of_eq hnl (by decide)
    xstep 2
    refine wpS_as (P' := (RiseCells s.regs.r14.toBitVec (BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) (E.num p.1 p.2 + 1#32) ∗ E.rest s.regs.r14.toBitVec x.B p.1 p.2) ∗ ?Fe) ?hE ?_
    case hE => simp only [RiseCells, hnw, ConLecheX86.F2.Prove.Kept.PairHome.bound_w]; xent
    refine wpS_as (sepConj_mono_left (E.fill _ _ p.1 p.2 hinv' hnl')) ?_
    have hfl2 := E.fl p.1 p.2 hinv' hnl'
    have hlo2 := E.lo p.1 p.2 x.lo hinv' hlok'
    have hsm2 := E.small x.S x.B p.1 p.2 hinv'
    obtain ⟨σ2, hσ2⟩ : ∃ a, E.st p.1 p.2 = a := ⟨_, rfl⟩
    obtain ⟨g2, hg2⟩ : ∃ a, E.lay p.1 p.2 = a := ⟨_, rfl⟩
    rw [hσ2, hg2]
    rw [hσ2, hg2] at hfl2 hsm2
    rw [hg2] at hlo2
    obtain ⟨hcu2, hcok2⟩ := C.flush _ _ _ _ hcok' hfl2
    have hfoldF2 : FoldF I L.Fl x.σ0 x.g0 (x.rs.take (i + 1)) σ2 g2 := FoldF.flush hfoldF hfl2
    have hlive2 : ∀ r ∈ x.rs, L.LiveF σ2 g2 r := fun r hr => L.liveF_flush _ _ _ _ _ (hlive' r hr) hfl2
    have hown2 : OwnV I x.d x.os x.rs σ2 := hown'.flush L hlive' hfl2
    have hlok2 : I.LoOK g2 x.lo := hlo2
    have htl2 : (L.bnd x.S x.B σ2 g2).small = 0#64 ∨ L.Tiled σ2 g2 := by
      refine htl'.imp (fun h => hsm2.trans h) (fun h => ?_)
      have h3 := E.tiled p.1 p.2 hinv' hnl' h
      rwa [hσ2, hg2] at h3
    have hcur2 := hcu2.trans hcur'
    refine wpS_rd _ .W32 _ (rd_ord (F := ?Fr2) (os := x.os) (ob := x.ob) (i := i) ?hP2 hin (by lia) h13) (fun hr => ?_)
    case hP2 => xent
    rw [hkw] at hr
    have hsh : BitVec.setWidth 64 kw <<< 5 = BitVec.ofNat 64 (32 * kw.toNat) := by
      have := kw.isLt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      lia
    have e0a : (BitVec.ofNat 64 (32 * kw.toNat)).toNat / 8 = 4 * kw.toNat := by
      have := kw.isLt
      simp only [BitVec.toNat_ofNat]; lia
    have e0b : (BitVec.ofNat 64 (32 * kw.toNat)).toNat % 8 = 0 := by
      have := kw.isLt
      simp only [BitVec.toNat_ofNat]; lia
    have e16 : (BitVec.ofNat 64 (32 * kw.toNat) + 16#64).toNat / 8 = 4 * kw.toNat + 2 := by
      have := kw.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have e20a : ((BitVec.ofNat 64 (32 * kw.toNat)).toNat + 20) / 8 = 4 * kw.toNat + 2 := by
      have := kw.isLt
      simp only [BitVec.toNat_ofNat]; lia
    have e20b : ((BitVec.ofNat 64 (32 * kw.toNat)).toNat + 20) % 8 = 4 := by
      have := kw.isLt
      simp only [BitVec.toNat_ofNat]; lia
    xstep 2
    clear hr
    rw [hsh]
    xrun hk
    ·
      rename_i hc
      rw [e0a] at hc
      have hk3 := mt kind_word.mpr (by rw [hc]; decide)
      xcut (.kept i σ2 g2)
      · exact ⟨⟨hsp, hbp, h14, h15, rfl, hkept, h12, h13, by rw [hcur2]; unfold nextCur; rw [ite_eq_right hk3]; exact hbx1, hcok2⟩, hin, hfoldF2, ⟨hlive2, hown2⟩, hlok2, htl2⟩
      · simp only [MemC, Cells, DeclCells, OrderCells]
        rw [← h14S]
        xsep hm
      · lia
    ·
      rename_i hc
      rw [e0a] at hc
      have hk3 := kind_word.mp hc
      xcut (.kept i σ2 g2)
      · refine ⟨⟨hsp, hbp, h14, h15, rfl, hkept, h12, h13, ?_, hcok2⟩, hin, hfoldF2, ⟨hlive2, hown2⟩, hlok2, htl2⟩
        rw [hcur2]; unfold nextCur; rw [ite_eq_left hk3]
        refine (max_word _ _ _).trans ?_
        rw [e16, e20a, e20b]
        have hw := (x.d.dw.getD (4 * kw.toNat + 2) 0#64).isLt
        have h1 : (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat = I.cur σ1 := by
          rw [BitVec.toNat_setWidth, hbx1]; exact Nat.mod_eq_of_lt hcl1
        rw [h1, BitVec.toNat_setWidth]
        congr 1
        · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia
      · simp only [MemC, Cells, DeclCells, OrderCells]
        rw [← h14S]
        xsep hm
      · lia

set_option maxHeartbeats 8000000 in
/-- `rg_drv_fold__kept`: the boundary test, on to the flush or to the next record. -/
theorem r_keptR {Cu : I.P.St → I.G → Prop} (K : MemoSplit L) {k : Nat} (hk : XInfixAt codeR k) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t)
    (i : Nat) (σ : I.P.St) (g : I.G) :
    (cutsC I L Cu x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) (.kept i σ g) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hbx, hcok⟩, hin, hfold, hliveA, hlok, htl⟩ := hpre
  obtain ⟨h14t, h15t, hshape, hos32, ⟨hlen, hrecs, -⟩, -, -, hroom, -⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, hrO, harea⟩ := hacc
  simp only [room] at hroom
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hr2184 : X86WP.RdOK (s.regs.r14.toBitVec + 2184#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2184 8 (by lia))
  have hr72 : X86WP.RdOK (s.regs.r14.toBitVec + 72#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 72 8 (by lia))
  have hr2056 : X86WP.RdOK (s.regs.r14.toBitVec + 2056#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2056 8 (by lia))
  have hr152 : X86WP.RdOK (s.regs.r14.toBitVec + 152#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 152 8 (by lia))
  have hr2064 : X86WP.RdOK (s.regs.r14.toBitVec + 2064#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2064 8 (by lia))
  have hr216 : X86WP.RdOK (s.regs.r14.toBitVec + 216#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 216 8 (by lia))
  have hr2072 : X86WP.RdOK (s.regs.r14.toBitVec + 2072#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2072 8 (by lia))
  have hr280 : X86WP.RdOK (s.regs.r14.toBitVec + 280#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 280 8 (by lia))
  have hr2080 : X86WP.RdOK (s.regs.r14.toBitVec + 2080#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2080 8 (by lia))
  have hr344 : X86WP.RdOK (s.regs.r14.toBitVec + 344#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 344 8 (by lia))
  have hr2088 : X86WP.RdOK (s.regs.r14.toBitVec + 2088#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 2088 8 (by lia))
  have hr584 : X86WP.RdOK (s.regs.r14.toBitVec + 584#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 584 8 (by lia))
  have hr576 : X86WP.RdOK (s.regs.r14.toBitVec + 576#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 576 8 (by lia))
  have hr1528 : X86WP.RdOK (s.regs.r14.toBitVec + 1528#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1528 8 (by lia))
  have hr1520 : X86WP.RdOK (s.regs.r14.toBitVec + 1520#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1520 8 (by lia))
  have hr1568 : X86WP.RdOK (s.regs.r14.toBitVec + 1568#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1568 8 (by lia))
  have hr1560 : X86WP.RdOK (s.regs.r14.toBitVec + 1560#64) 8 := by
    rw [h14S]; exact X86WP.RdOK.of_wr (hwS.sub 1560 8 (by lia))
  simp only [MemC, Cells, DeclCells, L.v_bnd, BndCells]
  rcases htl with h0 | htl
  ·
    rw [h0]
    rw [← h14S]
    xrun hk
    all_goals first
      | (xcut (.next i σ g)
         · exact ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hbx, hcok⟩, hin, hfold, hliveA, hlok, Or.inl h0⟩
         · simp only [MemC, Cells, DeclCells, L.v_bnd, BndCells]
           rw [h0]
           rw [← h14S]
           xsep hm
         · lia)
  simp only [K.vb_memo, MemoCells]
  rw [← h14S]
  xrun hk
  all_goals first
    | (xcut (.flush i σ g)
       · exact ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hbx, hcok⟩, hin, hfold, hliveA, hlok, htl⟩
       · simp only [MemC, Cells, DeclCells, L.v_bnd, BndCells, K.vb_memo, MemoCells]
         rw [← h14S]
         xsep hm
       · lia)
    | (xcut (.next i σ g)
       · exact ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hbx, hcok⟩, hin, hfold, hliveA, hlok, Or.inr htl⟩
       · simp only [MemC, Cells, DeclCells, L.v_bnd, BndCells, K.vb_memo, MemoCells]
         rw [← h14S]
         xsep hm
       · lia)

set_option maxHeartbeats 4000000 in
theorem r_flushR {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) {k : Nat} (hk : XInfixAt codeR k)
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t)
    (hal : Kraken.X64.Stack.EntryAligned t) (i : Nat) (σ : I.P.St) (g : I.G) :
    (cutsC I L Cu x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) (.flush i σ g) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hbx, hcok⟩, hin, hfold, hliveA, hlok, htl⟩ := hpre
  obtain ⟨h14t, h15t, hshape, hos32, ⟨hlen, hrecs, -⟩, -, -, hroom, -⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, hrO, harea⟩ := hacc
  simp only [room] at hroom
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroomT : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from hrsp8]
    exact harea.below hroomT
  have hroomS : x.lo.toNat + (4096 + 32) ≤ (s.regs.rsp.toBitVec - 8).toNat := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 from hrsp8,
      BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; lia)]
    simp only [BitVec.toNat_ofNat]; lia
  simp only [MemC, Cells, DeclCells]
  rw [← h14S]
  xrun hk
  xcallHe hf with (⟨x.S, x.B, x.d, σ, g, x.lo⟩ : LArgs I) (frame := F)
  case hd => lia
  case hmem =>
    simp only [flushCR, Cells, DeclCells, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    rw [← h14S]
    xnormt
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this
    rw [← hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨h14S, by show s.regs.r15.toBitVec = _; rw [h15]; exact h15t, hshape, hlok, hroomS, htl⟩
  case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea8⟩
  case hstk => exact harea8.guard (by have := harea8.1; lia)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
    intro s2 _
    simp only [flushCR]
    refine wpS_open1 (fun p hp => ?_)
    obtain ⟨hFl, -, hlok', htl'⟩ := hp
    obtain ⟨hcur', hcok'⟩ := C.flush _ _ _ _ hcok hFl
    xrun hk
    xcut (.next i p.1 p.2)
    · exact ⟨⟨hsp, hbp, h14, h15, rfl, hkept, h12, h13, by rw [hcur']; exact hbx, hcok'⟩, hin, FoldF.flush hfold hFl,
        ⟨fun r hr => L.liveF_flush _ _ _ _ _ (hliveA.1 r hr) hFl, hliveA.2.flush L hliveA.1 hFl⟩, hlok', Or.inr htl'⟩
    · simp only [MemC, Cells, DeclCells]
      simp only [Cells, DeclCells, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
      rw [← h14S]
      rw [← h14S] at hm
      xnorm_at hm
      xsep hm
    · lia

/-- The step to the next record: `i := i + 1`, back to the loop head. -/
theorem r_nextR {Cu : I.P.St → I.G → Prop} {k : Nat} (hk : XInfixAt codeR k) (x : DArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (foldFC I L).args x t) (hacc : (foldFC I L).acc x t)
    (i : Nat) (σ : I.P.St) (g : I.G) :
    (cutsC I L Cu x R ra t).Region ((foldFC I L).Outcome 0 x R ra t) (.next i σ g) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, h13, hbx, hcok⟩, hin, hfold, hliveA, hlok, htl⟩ := hpre
  obtain ⟨h14t, h15t, hshape, hos32, ⟨hlen, hrecs, -⟩, -, -, hroom, -⟩ := hargs
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  simp only [MemC]
  xrun hk
  xcut (.loop (i + 1) σ g)
  · refine ⟨⟨hsp, hbp, h14, h15, hdf, hkept, h12, ?_, hbx, hcok⟩, hin, hfold, hliveA, hlok, htl⟩
    show s.regs.r13.toBitVec + 4#64 = x.ob + BitVec.ofNat 64 (4 * (i + 1))
    rw [h13, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  · simp only [MemC]
    xsep hm
  · lia

/-! ## The theorem -/

/-- **`rg_drv_fold` meets `foldFC I L`** (the model's fold with a flush step after any record, `FoldF`) in the knot's
form, on every host that holds its code (at any placement `k`), whose `rg_decl_step` meets `stepC I` and whose
`cap_flush` meets `flushCR I L`, for every view `I` and every flush interface `L` whose view holds the six words of the
tables that forget (`K`), and whose cursor goes as the text's (`C`), with the words that the fold itself writes (`N`, `E`). -/
theorem drvFoldFR_meets_code (K : MemoSplit L) {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) (N : StartStep L) (E : RiseStep L) {k : Nat} (hk : XInfixAt codeR k)
    (hs : (stepC I).Meets 0 (Kraken.Labels.label! "rg_decl_step"))
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    (foldFC I L).Meets 0 (Kraken.Labels.label! "rg_drv_fold") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsC I L Cu x R ra t).runs_label
    (fun
      | .entry => r_entryR I L C hk x R ra t hargs hacc
      | .loop i σ g => r_loopR I L C N E hk hs x R ra t hargs hacc hal i σ g
      | .kept i σ g => r_keptR I L K hk x R ra t hargs hacc i σ g
      | .flush i σ g => r_flushR I L C hk hf x R ra t hargs hacc hal i σ g
      | .next i σ g => r_nextR I L hk x R ra t hargs hacc i σ g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem

section
open ConLecheX86.F2.Prove.F9.Tbl30C16R ConLecheX86.Prove.F9.Decl.Tbl30
open ConLecheX86.Prove.F9.Decl.Tbl30C16 (foldXFC tblL foldXFC_of_tbl)
open ConLecheX86.Prove.F9.ArmX (stepXC)

/-- **`rg_drv_fold` in the form with the read-only table**, as the release's `drvFoldXFR_meets_code`. -/
theorem drvFoldXFR_meets_code (K : MemoSplit L) {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) (N : StartStep L)
    (E : RiseStep L) {k : Nat} (hk : XInfixAt codeR k)
    (hs : (stepXC I).Meets 0 (Kraken.Labels.label! "rg_decl_step"))
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    (foldXFC I L).Meets 0 (Kraken.Labels.label! "rg_drv_fold") :=
  foldXFC_of_tbl I L (drvFoldFR_meets_code (tblI I) (tblL I L) (memo_tbl I L K) (curLaws_tbl I L C) (start_tbl I L N)
    (rise_tbl I L E) hk (stepC_tbl I hs) (flushCR_tbl I L hf))

end

end Doppio.Par.FoldR
