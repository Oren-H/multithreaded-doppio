import ConLecheX86.F2.Prove.Walk.WkOver

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn.Look
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

def jc (c : CondCode) (l : String) : Directive := .instr (.regular .W64 .W64 (.jcc c l))

def jm (l : String) : Directive := .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))))

def acctOf (w on lk : String) : Program :=
  .label w :: (⸨prog|
  movl 3640(%r14), %esi
  cmpq 3944(%r14), %rsi⸩ ++ jc .z lk :: ⸨prog|
  movq 3936(%r14), %rsi
  testq %rsi, %rsi⸩ ++ jc .nz on :: ⸨prog|
  movq 72(%r14), %rsi⸩)

def acctPay (on lk ms : String) : Program :=
  .label on :: (⸨prog|
  cmpq 72(%r14), %rsi⸩ ++ jc .a lk :: (⸨prog|
  cmpq 96(%r14), %rsp⸩ ++ jc .c lk :: (⸨prog|
  addq $48, %rsi
  movq %rsi, 3936(%r14)⸩ ++ [jm ms])))

structure Same (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  saved : Kraken.X64.SysV.SavedRegs s s'
  df : s'.df = s.df
  rdi : s'.regs.rdi = s.regs.rdi
  rdx : s'.regs.rdx = s.regs.rdx
  rcx : s'.regs.rcx = s.regs.rcx

theorem Same.trans {s s' s2 : MachineData} (h : Same s s') (h2 : Same s' s2) : Same s s2 := by
  obtain ⟨a1, ⟨a2, a3, a4, a5, a6, a7⟩, a8, a9, a10, a11⟩ := h
  obtain ⟨b1, ⟨b2, b3, b4, b5, b6, b7⟩, b8, b9, b10, b11⟩ := h2
  exact ⟨b1.trans a1, ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11⟩

def StoreRest (B S : BitVec 64) (img : StoreImg2) : SepProp :=
  (X86WP.Heap.pointsToWords32 B img.us) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗ HotCellsLam2 S img.tlam ∗ HotCellsPi2 S img.tpi

theorem storeCells2_top (B S : BitVec 64) (img : StoreImg2) : StoreCells2 B S img = ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ StoreRest B S img := by
  unfold StoreCells2 StoreRest
  ac_rfl

variable [XHost]

theorem acctPay_runs {on lk ms : String} {k : Nat} (hk : XInfixAt (acctPay on lk ms) k) {s : MachineData} {c : NumSt} {top : BitVec 64} {F : SepProp}
    {post : MachineState → Prop} (hacc : WrOK s.regs.r14.toBitVec 4096)
    (hm : s.dmem ⊨ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ top) ∗ (NumCells s.regs.r14.toBitVec c ∗ F))
    (hlook : ∀ s', Same s s' → (s'.dmem ⊨ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ top) ∗ (NumCells s.regs.r14.toBitVec c ∗ F)) → Runs (Kraken.Labels.label! lk) s' post)
    (hmiss : ∀ (ac : BitVec 64) s', Same s s' →
      (s'.dmem ⊨ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ top) ∗ (NumCells s.regs.r14.toBitVec { c with wk := { c.wk with acct := ac } } ∗ F)) → Runs (Kraken.Labels.label! ms) s' post) :
    Runs (Kraken.Labels.label! on) s post := by
  refine region_enter (s := s) (m := s.dmem) (M := Satisfies _) hk (label_addr (j := 0) hk rfl) hm ?_
  unfold acctPay jc jm
  simp only [List.cons_append, List.nil_append]
  refine wpS_label ?_
  obtain ⟨num, old, wn, ⟨tree, turn, ser, ents, tab, nodes, mark, acct, took, kept⟩⟩ := c
  unfold NumCells WkCells wkHints
  unfold NumCells WkCells wkHints at hlook hmiss
  dsimp only at hlook hmiss ⊢
  xstep 2
  · exact exit_runs fun m hm => hlook _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ hm
  · xstep 2
    · exact exit_runs fun m hm => hlook _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ hm
    · xstep 3
      refine exit_runs fun m hm => hmiss (s.regs.rsi.toBitVec + 48#64) _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ ?_
      xsep hm

theorem front_runs {w on lk ms : String} {k : Nat} (hk : XInfixAt (acctOf w on lk ++ acctPay on lk ms) k) {s : MachineData} {c : NumSt} {top : BitVec 64} {F : SepProp}
    {post : MachineState → Prop} (hacc : WrOK s.regs.r14.toBitVec 4096)
    (hm : s.dmem ⊨ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ top) ∗ (NumCells s.regs.r14.toBitVec c ∗ F))
    (hlook : ∀ s', Same s s' → (s'.dmem ⊨ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ top) ∗ (NumCells s.regs.r14.toBitVec c ∗ F)) → Runs (Kraken.Labels.label! lk) s' post)
    (hmiss : ∀ (ac : BitVec 64) s', Same s s' →
      (s'.dmem ⊨ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ top) ∗ (NumCells s.regs.r14.toBitVec { c with wk := { c.wk with acct := ac } } ∗ F)) → Runs (Kraken.Labels.label! ms) s' post) :
    Runs (Kraken.Labels.label! w) s post := by
  have hk2 : XInfixAt (acctPay on lk ms) (k + (acctOf w on lk).length) := XInfixAt.append_right hk
  rw [show (acctOf w on lk).length = 8 from rfl] at hk2
  have hk1 : XInfixAt (acctOf w on lk) k := XInfixAt.append_left hk
  have next : ∀ s', Same s s' → (s'.dmem ⊨ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ top) ∗ (NumCells s.regs.r14.toBitVec c ∗ F)) → Runs (Kraken.Labels.label! on) s' post :=
    fun s' h hm' => by
      have h14 : s'.regs.r14 = s.regs.r14 := h.saved.2.2.2.2.1
      exact acctPay_runs hk2 (by rw [h14]; exact hacc) (by rw [h14]; exact hm') (fun s2 h2 hm2 => hlook s2 (h.trans h2) (by rw [h14] at hm2; exact hm2))
        (fun ac s2 h2 hm2 => hmiss ac s2 (h.trans h2) (by rw [h14] at hm2; exact hm2))
  have hon : Kraken.Labels.label! on = Host.addrOf (k + 8) := label_addr (j := 0) hk2 rfl
  refine region_enter (s := s) (m := s.dmem) (M := Satisfies _) hk1 (label_addr (j := 0) hk1 rfl) hm ?_
  show wpS _ (fun s' => Runs (Host.addrOf (k + 8)) s' post) _ _ _
  rw [← hon]
  unfold acctOf jc
  simp only [List.cons_append, List.nil_append]
  refine wpS_label ?_
  unfold NumCells WkCells wkHints
  unfold NumCells WkCells wkHints at next hlook
  xstep 3
  · exact exit_runs fun m hm => hlook _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ hm
  xstep 3
  · exact exit_runs fun m hm => next _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ hm
  · xstep 1
    exact wpS_nil fun m hm => next _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ hm

end ConLecheX86.F2.Prove.Walk.Wn.Look
