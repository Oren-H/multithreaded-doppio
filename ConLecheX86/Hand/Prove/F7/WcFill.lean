import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.Hand.Prove.F7.InlineKnot
import ConLecheX86.Hand.Prove.F7.InlineKnotC
import X86WP.Heap.Extra

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KAt KCells KRep KGeom KAcc KPadsKept StoreStep2)
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Prove.F5.InlineLoops

namespace ConLecheX86.Hand.Prove.F7.WcFill

/-- The code of `c4f` after its loop. -/
def rest4f : Program := ⸨prog|
  movq 40(%rbp), %rdi
  movq 48(%rbp), %rsi
  movq 64(%rbp), %rdx
  movq %r13, %rcx
  movq 16(%rbp), %r8
  movq 0(%rbp), %r9
  callq iota_rec
  testq %rax, %rax
  je whnf_core__stuck_none
  movl %eax, %edi
  movq %r13, %rsi
  movq 56(%rbp), %rdx
  movq 16(%rbp), %rcx
  callq mk_app_n
  addq 24(%rbp), %rsp
  movl %eax, %ebx
  jmp whnf_core__loop⸩

theorem c4f_eq : ConLecheX86.F2.Prove.F7.WhnfCore.c4f = fillBlk "whnf_core__wm2f0l" ++ rest4f := rfl

theorem c9f_eq : ConLecheX86.F2.Prove.F7.WhnfCore.c9f =
    ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core__wm2f1l" ++ [] := rfl

/-- The code of `c11f` after its loop. -/
def rest11f : Program := ⸨prog|
  cmpb $6, (%r15,%rdi,4)
  jne whnf_core__nl⸩

theorem c11f_eq : ConLecheX86.F2.Prove.F7.WhnfCore.c11f =
    ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core__wm2f3l" ++ rest11f := rfl

variable [XHost]

/-- Where `c4f` sits in `code`. -/
theorem c4f_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) :
    ∃ k', XInfixAt (fillBlk "whnf_core__wm2f0l" ++ rest4f) k' := by
  unfold ConLecheX86.F2.Prove.F7.WhnfCore.code at hk
  iterate 57 replace hk := X86WP.infix_append_left hk
  have h := X86WP.Loop.infix_right_at hk rfl
  rw [c4f_eq] at h
  exact ⟨_, h⟩

/-- Where `c9f` sits in `code`, and `c10` right after it. -/
theorem c9f_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) :
    ∃ k', XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core__wm2f1l" ++ []) k' ∧
      XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.c10 (k' + ConLecheX86.F2.Prove.F7.WhnfCore.c9f.length) := by
  unfold ConLecheX86.F2.Prove.F7.WhnfCore.code at hk
  iterate 43 replace hk := X86WP.infix_append_left hk
  have h10 := X86WP.Loop.infix_right_at hk rfl
  have h9 := X86WP.Loop.infix_right_at (X86WP.infix_append_left hk) rfl
  rw [List.length_append, ← Nat.add_assoc] at h10
  rw [c9f_eq] at h9
  exact ⟨_, h9, h10⟩

/-- The fall-through of `c9f` is the end of its loop's code. -/
theorem c9f_len (k : Nat) :
    k + (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core__wm2f1l").length + ([] : Program).length =
      k + ConLecheX86.F2.Prove.F7.WhnfCore.c9f.length := by
  rw [c9f_eq, List.length_append, Nat.add_assoc]

/-- The fall-through of `c11f` is the end of its loop's code and of `rest11f`. -/
theorem c11f_len (k : Nat) :
    k + (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core__wm2f3l").length + rest11f.length =
      k + ConLecheX86.F2.Prove.F7.WhnfCore.c11f.length := by
  rw [c11f_eq, List.length_append, Nat.add_assoc]

/-- The stack region below `r` as the buffer (`B` bytes at `r - B`: `4k` bytes for the cells, the pad) and the
region below it. -/
theorem alloc_split {lo r : BitVec 64} {B k : Nat} (hn : lo.toNat + B ≤ r.toNat) (hB : 4 * k ≤ B) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 B) (4 * k) ∗
        memRegion (r - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * k)) (B - 4 * k) ∗
          memRegion lo ((r - BitVec.ofNat 64 B).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := B) hn]
  have e : (r - BitVec.ofNat 64 B).toNat = r.toNat - B := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, ← sepConj_assoc]
  congr 1
  have := memRegion_split (r - BitVec.ofNat 64 B) (4 * k) (B - 4 * k) (by omega)
  rw [show 4 * k + (B - 4 * k) = B by omega] at this
  exact this

variable (V : KView)

/-- **The fill loop at the stack pointer of its label's state**: `fill_exit_knotR` with the knot form's stack bound
`s.rsp` and the memory given as an entailment from the state's assertion. -/
theorem fill_exit_rsp {β : Type} {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (fillBlk L ++ rest) k) (he : k + (fillBlk L).length + rest.length = e)
    {T : MachineState → Prop} {s : MachineData} {P : SepProp}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp)
    (ee : Handle) (buf : BitVec 64) (kk : Nat)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (memRegion buf (4 * kk) ∗ F))
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = ee) (hrsi : s.regs.rsi.toBitVec = buf)
    (hrdx : s.regs.rdx.toBitVec.toNat = kk) (hk1 : 1 ≤ kk) (hnum : Red.numArgsS σ.store ee 0 = some kk)
    (hbuf : buf.toNat + 4 * kk ≤ 2 ^ 64) (hwr : WrOK buf (4 * kk))
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store ee [] = some args →
      args.length = kk →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (fillOut s s')
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
          (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) :=
  ConLecheX86.Hand.Prove.F7.InlineKnot.fill_exit_knotR V hb he y x σ φ xc F s.regs.rsp.toBitVec ee buf kk
    (fun _ hm => SepProp.Satisfies.mono hmem hm) h15 hrdi hrsi hrdx hk1 hnum hbuf hwr hrep hacc hret

/-- **The fill loop on `rcx` at the stack pointer of its label's state**: `InlineKnotC.fill_exit_knotR` with the knot form's stack bound
`s.rsp` and the memory given as an entailment from the state's assertion. -/
theorem fill_exit_rspC {β : Type} {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk L ++ rest) k)
    (he : k + (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk L).length + rest.length = e)
    {T : MachineState → Prop} {s : MachineData} {P : SepProp}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp)
    (ee : Handle) (buf : BitVec 64) (kk : Nat)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (memRegion buf (4 * kk) ∗ F))
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrcx : s.regs.rcx.toBitVec.toNat = ee) (hrsi : s.regs.rsi.toBitVec = buf)
    (hrdx : s.regs.rdx.toBitVec.toNat = kk) (hk1 : 1 ≤ kk) (hnum : Red.numArgsS σ.store ee 0 = some kk)
    (hbuf : buf.toNat + 4 * kk ≤ 2 ^ 64) (hwr : WrOK buf (4 * kk))
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store ee [] = some args →
      args.length = kk →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillOut s s')
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
          (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) :=
  ConLecheX86.Hand.Prove.F7.InlineKnotC.fill_exit_knotR V hb he y x σ φ xc F s.regs.rsp.toBitVec ee buf kk
    (fun _ hm => SepProp.Satisfies.mono hmem hm) h15 hrcx hrsi hrdx hk1 hnum hbuf hwr hrep hacc hret

end ConLecheX86.Hand.Prove.F7.WcFill
