import ConLecheX86.F2.Prove.PinsC16.BlobLemmas
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Mech.CallRoom
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.NatLemmas
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.Pins.Fresh
import ConLecheX86Text.Pins1b
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Lines
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Blob
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes StoreEnvOK StoreOK TabDec WGeo blobF_reads entriesF_L entriesF_append entriesF_close entriesF_comma entriesF_last entriesF_pre entriesF_reads entriesL entriesL_of_pre entriesL_of_pre_last entriesL_pre entriesPre entriesPre_nil entriesPre_snoc fresh_after fresh_grow fresh_growW fresh_of_intern fresh_of_intern0 fresh_of_intern1 fresh_of_intern2 fresh_of_internW fresh_refl fresh_trans fresh_transW pnBlobC pnEntryC pnIdnameC
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16
open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)
open ConLecheX86.F2.Compose.Bridge (FreshFrom)

def b0 : Program := ⸨prog|
pn_blob:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbp
  leaq pn_blob__lits(%rip), %rdx
  movl $8, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq ps_nat
  movq %rax, (%rsp)
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_blob__lits(%rip), %rdx
  addq $8, %rdx
  movl $13, %ecx
  callq pn_lit
  movq %rax, %rbx
  movq 840(%r14), %r12
  addq $32768, %r12
  xorl %r13d, %r13d⸩

def b1 : Program := ⸨prog|
pn_blob__entry:
  cmpq $131072, %r13
  jae cl_exhausted
  movq %rbx, %rdi
  movq %r13, %rsi
  callq pn_entry
  movq %rax, (%r12,%r13,8)
  addq $1, %r13
  movq %rdx, %rbx
  cmpb $44, (%rbx)
  jne pn_blob__close
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_blob__lits(%rip), %rdx
  addq $21, %rdx
  movl $2, %ecx
  callq pn_lit
  movq %rax, %rbx
  jmp pn_blob__entry⸩

def b2 : Program := ⸨prog|
pn_blob__close:
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_blob__lits(%rip), %rdx
  addq $23, %rdx
  movl $4, %ecx
  callq pn_lit
  movq %rax, %rdx
  movq (%rsp), %rcx
  cmpq %r13, %rcx
  jae cl_exhausted
  movq (%r12,%rcx,8), %rax
  movq %rax, %rcx
  shrq $32, %rcx
  cmpq $3, %rcx
  jne cl_exhausted
  movl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

set_option maxRecDepth 8192 in
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.pn_blob := by rfl

/-! ## The window, the literals, the frame -/

/-- The bytes the readers below read: the slice up to its sentinel LF at `m` and the 15 bytes after it. -/
def win (x : BlobArgs) : List (BitVec 8) := x.L.take (x.m + 16)

theorem win_length {x : BlobArgs} (h : EndInv x.L x.m) : (win x).length = x.m + 16 := by
  rw [win, List.length_take]; have := h.1; omega

theorem win_lf {x : BlobArgs} (h : EndInv x.L x.m) : (win x)[x.m]? = some 0x0A#8 := by
  rw [win, List.getElem?_take]; simp only [show x.m < x.m + 16 by omega, ↓reduceIte]; exact h.2.1

theorem lits_split (a : BitVec 64) :
    (a ↦ᵣ Tabs.blobLits) =
      (a ↦ᵣ lit0) ∗ ((a + 8#64) ↦ᵣ lit1) ∗ ((a + 21#64) ↦ᵣ lit2) ∗ ((a + 23#64) ↦ᵣ lit3) := by
  rw [blobLits_eq, pointsToBytesRO_append, pointsToBytesRO_append, pointsToBytesRO_append]
  have e1 : a + BitVec.ofNat 64 lit0.length = a + 8#64 := rfl
  have e2 : a + BitVec.ofNat 64 lit0.length + BitVec.ofNat 64 lit1.length = a + 21#64 := by
    rw [BitVec.add_assoc]; rfl
  have e3 : a + BitVec.ofNat 64 lit0.length + BitVec.ofNat 64 lit1.length + BitVec.ofNat 64 lit2.length =
      a + 23#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [e3, e2, e1]

theorem ro_cut (p : BitVec 64) (L : List (BitVec 8)) {c : Nat} (hc : c ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c) ↦ᵣ L.drop c) := by
  conv => lhs; rw [← List.take_append_drop c L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hc]

/-- The bytes before the cursor `c`, the `d` bytes from it, the rest. -/
theorem ro_cut3 (p : BitVec 64) (L : List (BitVec 8)) {c d : Nat} (hcd : c + d ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c) ↦ᵣ (L.drop c).take d) ∗
      ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 d) ↦ᵣ (L.drop c).drop d) := by
  rw [ro_cut p L (c := c) (by omega), ro_cut (p + BitVec.ofNat 64 c) (L.drop c) (c := d)
    (by rw [List.length_drop]; omega)]

theorem room_split (r0 : BitVec 64) (G : Nat) (hG : G + 40 < 2 ^ 64) :
    memRegion (r0 - 32#64 - BitVec.ofNat 64 (G + 8)) (G + 8) =
      memRegion (r0 - 40#64 - BitVec.ofNat 64 G) G ∗ memRegion (r0 - 40#64) 8 := by
  rw [memRegion_split _ G 8 (by omega)]
  have e1 : r0 - 32#64 - BitVec.ofNat 64 (G + 8) = r0 - 40#64 - BitVec.ofNat 64 G := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : r0 - 40#64 - BitVec.ofNat 64 G + BitVec.ofNat 64 G = r0 - 40#64 := by
    rw [BitVec.sub_add_cancel]
  rw [e1, e2]

theorem off_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem off_sub (p : BitVec 64) {a b : Nat} (h : a ≤ b) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) = p + BitVec.ofNat 64 b := by
  rw [off_add, Nat.add_sub_cancel' h]

variable [XHost]

omit [XHost] in
theorem kept_trans {a b c : MachineData} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- The readers' cells besides the stack: the window and the bytes after it, the store, the reader's cells and the
literals. -/
def dat (x : BlobArgs) (B S : BitVec 64) (w : WholeImg2) (e : Env) : SepProp :=
  (x.p ↦ᵣ win x) ∗ ((x.p + BitVec.ofNat 64 (x.m + 16)) ↦ᵣ x.L.drop (x.m + 16)) ∗ WholeCells2 B S w ∗
    EnvCells S e ∗ ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits)

theorem frame_acc {r0 : BitVec 64} {G : Nat} (hG : G + 40 < 2 ^ 64)
    (hr : X86WP.RdOK (r0 - BitVec.ofNat 64 (G + 40)) (G + 40 + 8))
    (hw : X86WP.WrOK (r0 - BitVec.ofNat 64 (G + 40)) (G + 40 + 8)) :
    X86WP.RdOK (r0 - 40#64 - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (r0 - 40#64 - BitVec.ofNat 64 G) G ∧
      X86WP.RdOK (r0 - 40#64) 48 ∧ X86WP.WrOK (r0 - 40#64) 48 := by
  have e1 : r0 - 40#64 - BitVec.ofNat 64 G = r0 - BitVec.ofNat 64 (G + 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : ((r0 - 40#64) - (r0 - BitVec.ofNat 64 (G + 40))).toNat = G := by
    have := r0.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, hr.within (by rw [e2]; omega), hw.within (by rw [e2]; omega)⟩
  · rw [e1]; exact hr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; omega)
  · rw [e1]; exact hw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; omega)

/-- The stack of a callee of reservation `d` called from a frame whose room of `G` bytes is below `r`. -/
theorem stk_room {r : BitVec 64} {G d : Nat} (hr : X86WP.RdOK (r - BitVec.ofNat 64 G) G)
    (hw : X86WP.WrOK (r - BitVec.ofNat 64 G) G) (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    StackAt d (r - 8#64) := by
  have e : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - 8 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨hr.within (by rw [e]; omega), hw.within (by rw [e]; omega)⟩

/-! ## The ends -/

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- An end of `pn_blob` at a give-up `a` (its own jump to `cl_exhausted`, or a callee's end). -/
theorem blob_end {D : Nat} {x : BlobArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    pnBlobC.Outcome D x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem sat_open3 {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
/-- The grant of `G + 40` bytes below the entry's `rsp = r + 40`: the room of `G`, the root slot and the four saved
registers' words. -/
theorem frame_split (r : BitVec 64) (G : Nat) (hG : G + 40 < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 (G + 40)) (G + 40) =
      memRegion (r - BitVec.ofNat 64 G) G ∗ memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
        memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
  have e0 : r + 40#64 - BitVec.ofNat 64 (G + 40) = r - BitVec.ofNat 64 G := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a1 : memRegion r 40 = memRegion r 8 ∗ memRegion (r + 8#64) 32 := memRegion_split r 8 32 (by omega)
  have a2 : memRegion (r + 8#64) 32 = memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 24 := by
    rw [show r + 16#64 = r + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact memRegion_split _ 8 24 (by omega)
  have a3 : memRegion (r + 16#64) 24 = memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 16 := by
    rw [show r + 24#64 = r + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact memRegion_split _ 8 16 (by omega)
  have a4 : memRegion (r + 24#64) 16 = memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
    rw [show r + 32#64 = r + 24#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact memRegion_split _ 8 8 (by omega)
  rw [e0, memRegion_split _ G 40 (by omega), BitVec.sub_add_cancel, a1, a2, a3, a4]

/-- A return of `pn_blob`: what the contract's outcome asks, from the result, the images and the cells, and the
memory as the epilogue leaves it (the frame at `r = rsp - 40` of the entry). -/
theorem blob_ret {G : Nat} {x : BlobArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {r a0 : BitVec 64}
    (st' : Store) (w' : WholeImg2) (e' : Env) (hD : G + 40 < 2 ^ 64) (hm16 : x.m + 16 ≤ x.L.length)
    (ht : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : BlobRes x st' st.regs.rax.toBitVec st.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ EnvOK e' ∧
      EnvKeepB x.e e' ∧ Store.Ext x.st st' ∧ FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us))
    (hm : st.dmem ⊨ memRegion (r - BitVec.ofNat 64 G) G ∗ (r ↦₆₄ a0) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
      (dat x t.regs.r15.toBitVec t.regs.r14.toBitVec w' e' ∗ R)) :
    pnBlobC.Outcome (G + 40) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, ?_⟩, hkept, trivial⟩
  · rw [hrsp, ht, BitVec.add_assoc]; rfl
  · apply sysv_ret_mem (by omega)
    rw [ht, frame_split r G hD]
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Entails.sepExists_right st' (Entails.sepExists_right w' (Entails.sepExists_right e' (pure_intro hφ))))))) ?_
    have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
    simp only [dat, win] at hm2
    rw [ro_cut x.p x.L (c := x.m + 16) hm16]
    xsep hm2

/-! ## The cuts -/

def LoopPre (G : Nat) (x : BlobArgs) (t : MachineData) (R c : Nat) (st : Store) (w : WholeImg2) (e : Env)
    (tab : Array HVal) (pre : Lines) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧
    X86WP.RdOK s.regs.rsp.toBitVec 48 ∧ X86WP.WrOK s.regs.rsp.toBitVec 48 ∧
    s.regs.rbp.toBitVec = x.p + BitVec.ofNat 64 x.m ∧ s.regs.r12.toBitVec = x.e.W + 32768#64 ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 tab.size ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧
    EndInv x.L x.m ∧ X86WP.RdOK x.p (x.m + 16) ∧ X86WP.RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27 ∧
    StoreOK st w x.anonH x.lzH ∧ StoreEnvOK st w e ∧ EnvOK e ∧ EnvKeepB x.e e ∧ WGrow2 x.w w ∧
    WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w ∧ EnvAcc s.regs.r14.toBitVec e ∧
    TmpOK e.scr.tmp tab ∧ TabDec st tab ∧ entriesPre x.anonH x.lzH pre #[] x.st = some (tab, st) ∧
    HdrOK (win x) R ∧ R < 10 ^ 19 ∧ LinesAt (win x) c (line (win x) :: pre) ∧ c ≤ x.m ∧
    Store.Ext x.st st ∧ FreshFrom x.st st w.img ∧ WGeo x.w w ∧
    (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st w.img.us)

/-- The registers and facts at `pn_blob__close` (an entry read whose next byte is not a comma): as at the loop
head, the entry count `r13 = |tab0| + 1` and the cursor `rbx = p + c0 + n` after the last entry; M6's side: the
lines before it (`line B :: pre` up to `c0`, interned to `tab0`, `st0`), the entry `en` that `rdEntry` reads in `n`
bytes of the line at `c0`, its handle `hv` and the store `st` from `entH`. -/
def ClosePre (G : Nat) (x : BlobArgs) (t : MachineData) (R c0 n : Nat) (st0 st : Store) (w : WholeImg2) (e : Env)
    (tab0 : Array HVal) (hv : HVal) (en : PEnt) (pre : Lines) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧
    X86WP.RdOK s.regs.rsp.toBitVec 48 ∧ X86WP.WrOK s.regs.rsp.toBitVec 48 ∧
    s.regs.rbp.toBitVec = x.p + BitVec.ofNat 64 x.m ∧ s.regs.r12.toBitVec = x.e.W + 32768#64 ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 (tab0.size + 1) ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 (c0 + n) ∧
    EndInv x.L x.m ∧ X86WP.RdOK x.p (x.m + 16) ∧ X86WP.RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27 ∧
    StoreOK st w x.anonH x.lzH ∧ StoreEnvOK st w e ∧ EnvOK e ∧ EnvKeepB x.e e ∧ WGrow2 x.w w ∧
    WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w ∧ EnvAcc s.regs.r14.toBitVec e ∧
    TmpOK e.scr.tmp (tab0.push hv) ∧ entriesPre x.anonH x.lzH pre #[] x.st = some (tab0, st0) ∧
    rdEntry (line ((win x).drop c0)) = some (en, (line ((win x).drop c0)).drop n) ∧
    0x0A#8 ∉ ((win x).drop c0).take n ∧ entHMkF2 x.anonH x.lzH tab0 en st0 = some (hv, st) ∧
    HdrOK (win x) R ∧ R < 10 ^ 19 ∧ LinesAt (win x) c0 (line (win x) :: pre) ∧ c0 + n ≤ x.m ∧
    Store.Ext x.st st ∧ FreshFrom x.st st w.img ∧ WGeo x.w w ∧
    (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st w.img.us)

inductive Cut
  | entry
  /-- the loop head: the root `R`, the cursor `c`, the store, the images, the reader's cells, the table, the lines -/
  | loop (R c : Nat) (st : Store) (w : WholeImg2) (e : Env) (tab : Array HVal) (pre : Lines)
  /-- the close: the root, the last entry's line `c0` and length `n`, the stores before and after it, the images,
  the cells, the table before it, its handle, the entry, the lines before it -/
  | close (R c0 n : Nat) (st0 st : Store) (w : WholeImg2) (e : Env) (tab0 : Array HVal) (hv : HVal) (en : PEnt)
      (pre : Lines)

theorem envAcc_of {S : BitVec 64} {e e' : Env} (h : EnvAcc S e) (hW : e'.W = e.W) (hs : e'.sbase = e.sbase)
    (hc : e'.cap = e.cap) : EnvAcc S e' := by
  unfold EnvAcc at *
  rw [hW, hs, hc]
  exact h

/-- The reader's cells with PNTMP's slot `j` set to `v`. -/
def setTmp (e : Env) (j : Nat) (v : BitVec 64) : Env := { e with scr := { e.scr with tmp := e.scr.tmp.set j v } }

/-- The frame below the entry's `rsp - 40` (= `r`): the room of `G`, the root slot, the four saved registers and the
return address, the readers' cells. -/
def frm (G : Nat) (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (r B S : BitVec 64) (Rt : Nat)
    (w : WholeImg2) (e : Env) : SepProp :=
  memRegion (r - BitVec.ofNat 64 G) G ∗ (r ↦₆₄ BitVec.ofNat 64 Rt) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ (dat x B S w e ∗ R)

def cuts2 (G : Nat) (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pn_blob" | .loop _ _ _ _ _ _ _ => "pn_blob__entry"
      | .close _ _ _ _ _ _ _ _ _ _ _ => "pn_blob__close"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnBlobC.args x s ∧ pnBlobC.acc x s ∧ StackOK (G + 40) s
    | .loop Rt c st w e tab pre => fun s => LoopPre G x t Rt c st w e tab pre s
    | .close Rt c0 n st0 st w e tab0 hv en pre => fun s => ClosePre G x t Rt c0 n st0 st w e tab0 hv en pre s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 40)) (G + 40) ∗ (pnBlobC.pre x t.noMem ∗ R))
    | .loop Rt _ _ w e _ _ => fun s => SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 Rt) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec w e ∗ R))
    | .close Rt _ _ _ _ w e _ _ _ _ => fun s => SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 Rt) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec w e ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ _ _ tab _ => fun _ => 131072 - tab.size
    | .close _ _ _ _ _ _ _ _ _ _ _ => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k dL dN : Nat} (hk : XInfixAt code k) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdL : 8 + dL ≤ G)
    (hdN : 8 + dN ≤ G)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hdi, hsi, hend, hstore, hsenv, heok⟩,
    ⟨hrL, hwacc, heacc, hrlit⟩, hsr, hsw⟩ := hpre
  obtain ⟨hrG, hwG, hrF, hwF⟩ := frame_acc hD hsr hsw
  have hm16 : x.m + 16 ≤ x.L.length := hend.1
  have hL64 : x.L.length < 2 ^ 64 := hend.2.2
  have hwl : (win x).length = x.m + 16 := win_length hend
  have hwlf : (win x)[x.m]? = some 0x0A#8 := win_lf hend
  xrun hk
  refine X86WP.wpS_conseq (M' := Satisfies (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G) G ∗
      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec x.w x.e ∗ R)))
    (fun m hm => ?_) ?_
  · rw [room_split _ G hD, hbx, hbp, h12, h13] at hm
    simp only [pnBlobC, MachineData.noMem, ← h14, ← h15] at hm
    rw [ro_cut x.p x.L (c := x.m + 16) hm16] at hm
    simp only [dat, win]
    xsep hm
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p, (win x).take x.m, (Kraken.Labels.label! "pn_blob__lits").toBitVec, lit0⟩ :
    Lit.Args)) (F := ?frame) (D := G)
    (by xtgt) hlit ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdL
  case hD => omega
  case hmem =>
    simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
    rw [ro_cut x.p (win x) (c := x.m) (by omega), lits_split]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdi, ?_, by simp only [List.length_take]; omega, by rfl, by rfl, by show lit0.length < 2 ^ 32; decide⟩
    show s.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 ((win x).take x.m).length
    rw [List.length_take, Nat.min_eq_left (by omega), hsi]
  case hacc =>
    refine ⟨?_, hrlit.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; decide)⟩
    show X86WP.RdOK x.p ((win x).take x.m).length
    rw [List.length_take, Nat.min_eq_left (by omega)]
    exact hrL.within (by simp)
  case hstk => exact stk_room hrG hwG hdL (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s1 hres
    obtain ⟨hT0, hrax0, -⟩ := hres
    have hrax0' : s1.regs.rax.toBitVec = x.p + 8#64 := hrax0
    have hT0' : lit0 <+: (win x).take x.m := hT0
    obtain ⟨h8m, h0⟩ := take_of_prefix hT0'
    have h8m' : 8 ≤ x.m := h8m
    have h0' : (win x).take 8 = lit0 := h0
    xrun hk
    refine X86WP.wpS_conseq (M' := Satisfies (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G) G ∗
        memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec x.w x.e ∗ R)))
      (fun m hm => ?_) ?_
    · simp only [Lit.litC] at hm
      simp only [dat]
      rw [ro_cut x.p (win x) (c := x.m) (by omega), lits_split]
      xsep hm
    refine X86WP.Mech.wpS_callR' (x := (⟨x.p + 8#64, (win x).drop 8⟩ : LineArgs)) (F := ?frame2) (D := G)
      (by xtgt) hnat ?n_room ?n_D ?n_mem ?n_al ?n_df ?n_args ?n_ret ?n_end ?n_acc ?n_stk
    case n_room => exact hdN
    case n_D => omega
    case n_mem =>
      simp only [psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
      rw [ro_cut x.p (win x) (c := 8) (by omega)]
      xent
    case n_al => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
    case n_df => rfl
    case n_args => exact ⟨hrax0', lineInv_win hwl hwlf (by omega) h8m'⟩
    case n_acc =>
      show X86WP.RdOK (x.p + 8#64) ((win x).drop 8).length
      rw [List.length_drop, hwl]
      exact hrL.sub 8 _ (by omega)
    case n_stk => exact stk_room hrG hwG hdN (by omega)
    case n_end =>
      intro ra' a' s' hends hm'
      exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
        (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
    case n_ret =>
      intro s2 hres
      obtain ⟨⟨n, v, hrdx, hrax, hv, hnL, hlf, hp⟩, -⟩ := hres
      have hrdx' : s2.regs.rdx.toBitVec = x.p + 8#64 + BitVec.ofNat 64 n := hrdx
      have hrax' : s2.regs.rax.toBitVec = BitVec.ofNat 64 v := hrax
      have hnL' : n ≤ ((win x).drop 8).length := hnL
      have hlf' : 0x0A#8 ∉ ((win x).drop 8).take n := hlf
      have hnm : 8 + n ≤ x.m := le_m_of_noLF hwlf h8m' hlf'
      xrun hk
      refine X86WP.wpS_conseq (M' := Satisfies (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G) G ∗
          ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 v) ∗
          ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          (dat x s.regs.r15.toBitVec s.regs.r14.toBitVec x.w x.e ∗ R)))
        (fun m hm => ?_) ?_
      · rw [hrax'] at hm
        simp only [psNatC] at hm
        simp only [dat]
        rw [ro_cut x.p (win x) (c := 8) (by omega)]
        xsep hm
      refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 (8 + n), ((win x).drop (8 + n)).take (x.m - (8 + n)),
        (Kraken.Labels.label! "pn_blob__lits").toBitVec + 8#64, lit1⟩ : Lit.Args)) (F := ?frame3) (D := G)
        (by xtgt) hlit ?l_room ?l_D ?l_mem ?l_al ?l_df ?l_args ?l_ret ?l_end ?l_acc ?l_stk
      case l_room => exact hdL
      case l_D => omega
      case l_mem =>
        simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
        rw [ro_cut3 x.p (win x) (c := 8 + n) (d := x.m - (8 + n)) (by omega), lits_split]
        xent
      case l_al => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
      case l_df => rfl
      case l_args =>
        refine ⟨?_, ?_, by simp only [List.length_take]; omega, by rfl, by rfl,
          by show lit1.length < 2 ^ 32; decide⟩
        · show s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (8 + n)
          rw [hrdx', off_add]
        · show s.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 (8 + n) +
            BitVec.ofNat 64 (((win x).drop (8 + n)).take (x.m - (8 + n))).length
          rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by omega), off_sub _ hnm, hsi]
      case l_acc =>
        refine ⟨?_, ?_⟩
        · show X86WP.RdOK (x.p + BitVec.ofNat 64 (8 + n)) (((win x).drop (8 + n)).take (x.m - (8 + n))).length
          rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by omega)]
          exact hrL.sub (8 + n) _ (by omega)
        · show X86WP.RdOK ((Kraken.Labels.label! "pn_blob__lits").toBitVec + 8#64) lit1.length
          exact hrlit.sub 8 13 (by decide)
      case l_stk => exact stk_room hrG hwG hdL (by omega)
      case l_end =>
        intro ra' a' s' hends hm'
        exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
          (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case l_ret =>
        intro s3 hres
        obtain ⟨hT1, hrax1, -⟩ := hres
        have hT1' : lit1 <+: ((win x).drop (8 + n)).take (x.m - (8 + n)) := hT1
        have hrax1' : s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (8 + n) + 13#64 := hrax1
        obtain ⟨h13m, h1⟩ := take_of_prefix hT1'
        have h13m' : 13 ≤ x.m - (8 + n) := h13m
        have h1' : ((win x).drop (8 + n)).take 13 = lit1 := h1
        obtain ⟨hhdr, hlines⟩ := hdr_ok h0' hnL' hlf' hp h1'
        have hr840 : X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8 := heacc.1
        simp only [EnvCells]
        xrun hk
        xcut (.loop v (8 + n + 13) x.st x.w x.e #[] [])
        · refine ⟨?_, ?_, h14, h15, rfl, hkept, hrG, hwG, hrF, hwF, hsi, rfl, rfl, ?_, hend, hrL, hrlit, hstore, hsenv,
            heok, ⟨rfl, rfl, rfl, rfl, rfl⟩, WGrow2.refl _, hwacc, heacc, ⟨by simp, fun j hj => absurd hj (by simp)⟩,
            fun j hj => absurd hj (by simp), rfl, hhdr, hv, hlines, by omega, Store.Ext.refl _,
            fresh_refl _ _, ConLecheX86.F2.Prove.Pins.WGeo.refl _, id⟩
          · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
            rw [BitVec.sub_add_cancel, hsp]
          · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
            bv_omega
          · show s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (8 + n + 13)
            rw [hrax1', off_add]
        · simp only [Lit.litC] at hm
          simp only [dat, EnvCells]
          rw [ro_cut3 x.p (win x) (c := 8 + n) (d := x.m - (8 + n)) (by omega), lits_split]
          xsep hm
        · simp

set_option maxHeartbeats 4000000 in
theorem r_loop {k dL dE : Nat} (hk : XInfixAt code k) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdL : 8 + dL ≤ G)
    (hdE : 8 + dE ≤ G)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hent : pnEntryC.Meets dE (Kraken.Labels.label! "pn_entry"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (Rt c : Nat) (st : Store) (w : WholeImg2) (e : Env)
    (tab : Array HVal) (pre : Lines) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.loop Rt c st w e tab pre) := by
  xenter hk
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩ := hpre
  have hm16 : x.m + 16 ≤ x.L.length := hend.1
  have hL64 : x.L.length < 2 ^ 64 := hend.2.2
  have hwl : (win x).length = x.m + 16 := win_length hend
  have hwlf : (win x)[x.m]? = some 0x0A#8 := win_lf hend
  have htab : tab.size ≤ 131072 := htmp.1
  xrun hk
  · xend
    exact blob_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hlt : tab.size < 131072 := by
      have h' : s.regs.r13.toBitVec.ult 131072#64 = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat] at h'
      omega
    refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 c, (win x).drop c, tab.size, st, w, x.anonH, x.lzH,
      e, tab⟩ : EntArgs)) (F := ?frame) (D := G)
      (by xtgt) hent ?e_room ?e_D ?e_mem ?e_al ?e_df ?e_args ?e_ret ?e_end ?e_acc ?e_stk
    case e_room => exact hdE
    case e_D => omega
    case e_mem =>
      simp only [pnEntryC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
      rw [ro_cut x.p (win x) (c := c) (by omega)]
      xent
    case e_al => exact hal
    case e_df => exact hdf
    case e_args =>
      refine ⟨?_, ?_, lineInv_win hwl hwlf (by omega) hcm, hstore, hsenv, heok, htmp, rfl, htd⟩
      · show s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c
        exact hbx
      · show s.regs.r13.toBitVec.toNat = tab.size
        rw [h13, BitVec.toNat_ofNat]
        omega
    case e_acc =>
      refine ⟨?_, hwacc, heacc⟩
      show X86WP.RdOK (x.p + BitVec.ofNat 64 c) ((win x).drop c).length
      rw [List.length_drop, hwl]
      exact hrL.sub c _ (by omega)
    case e_stk => exact stk_room hrG hwG hdE (by omega)
    case e_end =>
      intro ra' a' s' hends hm'
      exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
        (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
    case e_ret =>
      intro s1 _
      simp only [pnEntryC]
      refine wpS_open3 (fun st' w' e' hφ => ?_)
      obtain ⟨⟨n, en, hv, hrd, hnL, hlf, hentH, hh32, htd', hrax, hrdx⟩, hso', hsenv', hwg', hwacc', heok', hkeep, hext', hfr', hgeo', hpads'⟩ := hφ
      have hrax' : s1.regs.rax.toBitVec = slotOf hv := hrax
      have hrdx' : s1.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 c + BitVec.ofNat 64 n := hrdx
      have hnL' : n ≤ ((win x).drop c).length := hnL
      have hlf' : 0x0A#8 ∉ ((win x).drop c).take n := hlf
      have hcn : c + n ≤ x.m := le_m_of_noLF hwlf hcm hlf'
      have hwacc'' : WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w' := hwacc'
      refine X86WP.wpS_conseq (M' := Satisfies
          (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w' e'))
        (fun m hm => ?_) ?_
      · simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm
        simp only [frm, dat]
        rw [ro_cut x.p (win x) (c := c) (by omega)]
        xsep hm
      have hW' : e'.W = x.e.W := hkeep.1.trans hkb.1
      have htl : e'.scr.tmp.length = 131072 := heok'.1.2
      have hea : (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64 - (e'.W + 32768#64)).toNat = 8 * tab.size := by
        rw [h12, h13, hW', ConLecheX86.WordArrays.ofNat_mul8, BitVec.add_comm (x.e.W + 32768#64),
          BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        omega
      have hwT : X86WP.WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64) 8 := by
        rw [h12, h13, ← hkb.1]
        exact heacc.2.2.1.word (by rw [BitVec.toNat_ofNat]; omega)
      have hwr : X86WP.MemWr
          (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w' e'))
          (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 8#64) .W64 s1.regs.rax.toBitVec
          (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w'
            (setTmp e' tab.size (slotOf hv)))) := by
        refine ConLecheX86.Prove.Store.MemWr.weaken (ConLecheX86.Prove.Store.MemWr.of_words64_in
          (a := e'.W + 32768#64) (ws := e'.scr.tmp)
          (by simp only [frm, dat, EnvCells, ScratchCells]; xent) hea (by omega) (by rw [htl]; omega)) ?_
        intro m hm
        rw [show 8 * tab.size / 8 = tab.size by omega, hrax'] at hm
        simp only [frm, dat, EnvCells, ScratchCells, setTmp]
        xsep hm
      have hrb : X86WP.MemRd (Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec
            Rt w' (setTmp e' tab.size (slotOf hv))))
          s1.regs.rdx.toBitVec .W8 (wordOfBytes .W8 (((win x).drop (c + n)).take 1)) :=
        rd_at (a := x.p) (L := win x) (c + n) .W8 (by simp only [frm, dat]; xent)
          (by simp only [Width.bytes]; omega) (by rw [hrdx', off_add])
      have hrb' : X86WP.RdOK s1.regs.rdx.toBitVec 1 := by
        rw [hrdx', off_add]; exact hrL.sub (c + n) 1 (by omega)
      have heok'' : EnvOK (setTmp e' tab.size (slotOf hv)) :=
        ⟨⟨heok'.1.1, by simp only [setTmp, List.length_set]; exact htl⟩, heok'.2.1, heok'.2.2.1, heok'.2.2.2⟩
      have hkb'' : EnvKeepB x.e (setTmp e' tab.size (slotOf hv)) :=
        ⟨hkeep.1.trans hkb.1, hkeep.2.2.1.trans hkb.2.1, hkeep.2.2.2.1.trans hkb.2.2.1, hkeep.2.2.2.2.1.trans hkb.2.2.2.1,
          hkeep.2.2.2.2.2.trans hkb.2.2.2.2⟩
      have heacc'' : EnvAcc s.regs.r14.toBitVec (setTmp e' tab.size (slotOf hv)) :=
        envAcc_of heacc hkeep.1 hkeep.2.2.1 hkeep.2.2.2.2.2
      have htmp'' : TmpOK (setTmp e' tab.size (slotOf hv)).scr.tmp (tab.push hv) :=
        TmpOK.push (by rw [hkeep.2.1]; exact htmp) hlt htl hh32
      have h13' : s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (tab.size + 1) := by
        rw [h13, BitVec.ofNat_add_ofNat]
      xrun hk
      ·
        xcut (.close Rt c n st st' w' (setTmp e' tab.size (slotOf hv)) tab hv en pre)
        · refine ⟨hsp, hal, h14, h15, rfl, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13', ?_, hend, hrL, hrlit, hso',
            hsenv', heok'', hkb'', hwg.trans hwg', hwacc'', heacc'', htmp'', hepre, hrd, hlf', hentH, hhdr, hR, hlines,
            hcn, hext.trans hext', fresh_transW hfr hstore hext' hwg' hfr', hgeo.trans hgeo',
              fun hz => hpads' (hpads hz)⟩
          show s1.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + n)
          rw [hrdx', off_add]
        · simp only [frm] at hm
          xsep hm
        · omega

      ·
        refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 (c + n),
          ((win x).drop (c + n)).take (x.m - (c + n)), (Kraken.Labels.label! "pn_blob__lits").toBitVec + 21#64,
          lit2⟩ : Lit.Args)) (F := ?frame4) (D := G)
          (by xtgt) hlit ?c_room ?c_D ?c_mem ?c_al ?c_df ?c_args ?c_ret ?c_end ?c_acc ?c_stk
        case c_room => exact hdL
        case c_D => omega
        case c_mem =>
          simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, frm, dat]
          rw [ro_cut3 x.p (win x) (c := c + n) (d := x.m - (c + n)) (by omega), lits_split]
          xent
        case c_al => exact hal
        case c_df => rfl
        case c_args =>
          refine ⟨?_, ?_, by simp only [List.length_take]; omega, by rfl, by rfl,
            by show lit2.length < 2 ^ 32; decide⟩
          · show s1.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + n)
            rw [hrdx', off_add]
          · show s.regs.rbp.toBitVec = x.p + BitVec.ofNat 64 (c + n) +
              BitVec.ofNat 64 (((win x).drop (c + n)).take (x.m - (c + n))).length
            rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by omega), off_sub _ hcn, hbp]
        case c_acc =>
          refine ⟨?_, ?_⟩
          · show X86WP.RdOK (x.p + BitVec.ofNat 64 (c + n)) (((win x).drop (c + n)).take (x.m - (c + n))).length
            rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by omega)]
            exact hrL.sub (c + n) _ (by omega)
          · show X86WP.RdOK ((Kraken.Labels.label! "pn_blob__lits").toBitVec + 21#64) lit2.length
            exact hrlit.sub 21 2 (by decide)
        case c_stk => exact stk_room hrG hwG hdL (by omega)
        case c_end =>
          intro ra' a' s' hends hm'
          exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
            hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
        case c_ret =>
          intro s3 hres
          obtain ⟨hT2, hrax2, -⟩ := hres
          have hT2' : lit2 <+: ((win x).drop (c + n)).take (x.m - (c + n)) := hT2
          have hrax2' : s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (c + n) + 2#64 := hrax2
          obtain ⟨h2m, h2⟩ := take_of_prefix hT2'
          have h2m' : 2 ≤ x.m - (c + n) := h2m
          have h2' : (((win x).drop c).drop n).take 2 = lit2 := by rw [List.drop_drop]; exact h2
          have hcomma := entry_comma hrd hnL' hlf' h2'
          have hl2 := linesAt_append hlines hcomma.2
          rw [List.cons_append, ← Nat.add_assoc] at hl2
          xrun hk
          xcut (.loop Rt (c + n + 2) st' w' (setTmp e' tab.size (slotOf hv)) (tab.push hv)
            (pre ++ [line ((win x).drop c)]))
          · refine ⟨hsp, hal, h14, h15, rfl, hkept, hrG, hwG, hrF, hwF, hbp, h12, ?_, ?_, hend, hrL, hrlit, hso',
              hsenv', heok'', hkb'', hwg.trans hwg', hwacc'', heacc'', htmp'', htd',
              entriesPre_snoc hcomma.1 hepre hentH, hhdr, hR, hl2, by omega, hext.trans hext',
              fresh_transW hfr hstore hext' hwg' hfr', hgeo.trans hgeo',
              fun hz => hpads' (hpads hz)⟩
            · show s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (tab.push hv).size
              rw [Array.size_push, h13']
            · show s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (c + n + 2)
              rw [hrax2', off_add]
          · simp only [Lit.litC] at hm
            simp only [dat]
            rw [ro_cut3 x.p (win x) (c := c + n) (d := x.m - (c + n)) (by omega), lits_split]
            xsep hm
          · rw [Array.size_push]; omega

set_option maxHeartbeats 4000000 in
theorem r_close {k dL : Nat} (hk : XInfixAt code k) (G : Nat) (hD : G + 40 < 2 ^ 64) (hdL : 8 + dL ≤ G)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (Rt c0 n : Nat) (st0 st : Store) (w : WholeImg2)
    (e : Env) (tab0 : Array HVal) (hv : HVal) (en : PEnt) (pre : Lines) :
    (cuts2 G x R ra t).Region (pnBlobC.Outcome (G + 40) x R ra t) (.close Rt c0 n st0 st w e tab0 hv en pre) := by
  xenter hk
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, hepre, hrd, hlf, hentH, hhdr, hR, hlines, hcn, hext, hfr, hgeo, hpads⟩ := hpre
  have hm16 : x.m + 16 ≤ x.L.length := hend.1
  have hL64 : x.L.length < 2 ^ 64 := hend.2.2
  have hwl : (win x).length = x.m + 16 := win_length hend
  have hnL : n ≤ ((win x).drop c0).length := by rw [List.length_drop, hwl]; omega
  have htab : tab0.size + 1 ≤ 131072 := by have := htmp.1; rw [Array.size_push] at this; exact this
  xrun hk
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 (c0 + n),
    ((win x).drop (c0 + n)).take (x.m - (c0 + n)), (Kraken.Labels.label! "pn_blob__lits").toBitVec + 23#64,
    lit3⟩ : Lit.Args)) (F := ?frame) (D := G)
    (by xtgt) hlit ?c_room ?c_D ?c_mem ?c_al ?c_df ?c_args ?c_ret ?c_end ?c_acc ?c_stk
  case c_room => exact hdL
  case c_D => omega
  case c_mem =>
    simp only [Lit.litC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, dat]
    rw [ro_cut3 x.p (win x) (c := c0 + n) (d := x.m - (c0 + n)) (by omega), lits_split]
    xent
  case c_al => exact hal
  case c_df => exact hdf
  case c_args =>
    refine ⟨hbx, ?_, by simp only [List.length_take]; omega, by rfl, by rfl, by show lit3.length < 2 ^ 32; decide⟩
    show s.regs.rbp.toBitVec = x.p + BitVec.ofNat 64 (c0 + n) +
      BitVec.ofNat 64 (((win x).drop (c0 + n)).take (x.m - (c0 + n))).length
    rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by omega), off_sub _ hcn, hbp]
  case c_acc =>
    refine ⟨?_, ?_⟩
    · show X86WP.RdOK (x.p + BitVec.ofNat 64 (c0 + n)) (((win x).drop (c0 + n)).take (x.m - (c0 + n))).length
      rw [List.length_take, List.length_drop, hwl, Nat.min_eq_left (by omega)]
      exact hrL.sub (c0 + n) _ (by omega)
    · show X86WP.RdOK ((Kraken.Labels.label! "pn_blob__lits").toBitVec + 23#64) lit3.length
      exact hrlit.sub 23 4 (by decide)
  case c_stk => exact stk_room hrG hwG hdL (by omega)
  case c_end =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (blob_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
      hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case c_ret =>
    intro s3 hres
    obtain ⟨hT3, hrax3, -⟩ := hres
    have hT3' : lit3 <+: ((win x).drop (c0 + n)).take (x.m - (c0 + n)) := hT3
    have hrax3' : s3.regs.rax.toBitVec = x.p + BitVec.ofNat 64 (c0 + n) + 4#64 := hrax3
    obtain ⟨h4m, h4⟩ := take_of_prefix hT3'
    have h3' : (((win x).drop c0).drop n).take 4 = lit3 := by rw [List.drop_drop]; exact h4
    have hlast := entry_last hrd hnL hlf h3'
    refine X86WP.wpS_conseq (M' := Satisfies
        (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e))
      (fun m hm => ?_) ?_
    · simp only [Lit.litC, Reg64s.get64] at hm
      simp only [frm, dat]
      rw [ro_cut3 x.p (win x) (c := c0 + n) (d := x.m - (c0 + n)) (by omega), lits_split]
      xsep hm
    have hrR : X86WP.MemRd (Satisfies
        (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e))
        s.regs.rsp.toBitVec .W64 (BitVec.ofNat 64 Rt) := MemRd.of_pts64 (by simp only [frm]; xent)
    have hrR' : X86WP.RdOK s.regs.rsp.toBitVec 8 := hrF.within (by simp)
    xrun hk
    · xend
      simp only [frm] at hm
      exact blob_end (Or.inr (Or.inr rfl)) h14 h15 rfl hkept (any_of (by xent) hm)
    · have hRlt : Rt < tab0.size + 1 := by
        have h' : (BitVec.ofNat 64 Rt).ult s.regs.r13.toBitVec = true := by assumption
        have h19 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
        simp only [BitVec.ult, decide_eq_true_eq, h13, BitVec.toNat_ofNat] at h'
        omega
      have hRs : Rt < (tab0.push hv).size := by rw [Array.size_push]; exact hRlt
      have hea : s.regs.r12.toBitVec + BitVec.ofNat 64 Rt * 8#64 = (e.W + 32768#64) + BitVec.ofNat 64 (8 * Rt) := by
        rw [h12, ← hkb.1, ConLecheX86.WordArrays.ofNat_mul8]
      have hrdT : X86WP.MemRd (Satisfies
          (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e))
          (s.regs.r12.toBitVec + BitVec.ofNat 64 Rt * 8#64) .W64 (e.scr.tmp.getD Rt 0#64) :=
        rd_word (a := e.W + 32768#64) (ws := e.scr.tmp) (by simp only [frm, dat, EnvCells, ScratchCells]; xent) Rt
          (by rw [heok.1.2]; omega) hea
      have hrT' : X86WP.RdOK (s.regs.r12.toBitVec + BitVec.ofNat 64 Rt * 8#64) 8 := by
        rw [hea]; exact X86WP.RdOK.of_wr (heacc.2.2.1.sub (8 * Rt) 8 (by omega))
      have hsl : e.scr.tmp.getD Rt 0#64 = slotOf (tab0.push hv)[Rt] := (htmp.2 Rt hRs).1
      have hh32 := (htmp.2 Rt hRs).2
      have hso := Ref.sortOf_le (tab0.push hv)[Rt]
      xrun hk
      · xend
        simp only [frm] at hm
        exact blob_end (Or.inr (Or.inr rfl)) h14 h15 rfl hkept (any_of (by xent) hm)
      · have hsrt : e.scr.tmp.getD Rt 0#64 >>> 32 = 3#64 := by assumption
        rw [hsl, slotOf, Ref.pack_shr hh32 hso] at hsrt
        have hsort : sortOf (tab0.push hv)[Rt] = 3 := by
          have := congrArg BitVec.toNat hsrt
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        simp only [frm]
        xrun hk
        xend
        have hes := entriesL_of_pre_last hepre hlast.1 hentH
        have hget := getEH_of_sort hRs hsort
        obtain ⟨xs, xs1, hh1, hh2, hh3⟩ := hhdr
        obtain ⟨bl, hreads, hbH⟩ := blobF_reads hh1 hh2 hh3 hes hget
        have hl := linesAt_append hlines hlast.2
        have hls : (line (win x) :: pre) ++ [line ((win x).drop c0), lit "]}"] =
            line (win x) :: (pre ++ [line ((win x).drop c0)]) ++ [lit "]}"] := by simp
        rw [hls, ← Nat.add_assoc] at hl
        have hL : LinesAt x.L (c0 + n + 4) (line (win x) :: (pre ++ [line ((win x).drop c0)]) ++ [lit "]}"]) :=
          linesAt_of_win hl (by omega) hm16
        have h4le : c0 + n + 4 ≤ x.m := by
          have h3l : lit3.length = 4 := by decide
          omega
        rw [h14, h15] at hm
        refine blob_ret (r := s.regs.rsp.toBitVec) st w e hD hm16 hsp rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨⟨c0 + n + 4, _, bl, hdlOf (tab0.push hv)[Rt], h4le, hL, hreads, hbH, ?_, ?_⟩, hstore, hsenv, hwg,
            by rw [← h14, ← h15]; exact hwacc, heok, hkb, hext, hfr, hgeo, hpads⟩ hm
        · show BitVec.setWidth 64 (BitVec.setWidth 32 (e.scr.tmp.getD Rt 0#64)) = _
          rw [hsl, slotOf, Ref.pack_low hh32 hso]
        · show s3.regs.rax.toBitVec = _
          rw [hrax3', off_add]

/-- **`pn_blob` meets its contract** on every host that holds its code, at every placement `k`, given the contracts
of its three callees with any reservations: the reservation `48 + max dL (max dN dE)` (four pushes and the 8 bytes
of the root slot, a call's return cell, the largest callee's reservation). -/
theorem pn_blob_meets_code {k dL dN dE : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hent : pnEntryC.Meets dE (Kraken.Labels.label! "pn_entry")) :
    pnBlobC.Meets (48 + max dL (max dN dE)) (Kraken.Labels.label! "pn_blob") := by
  have e48 : 48 + max dL (max dN dE) = (8 + max dL (max dN dE)) + 40 := by omega
  rw [e48]
  intro x R ra t hcall hargs hacc hstk
  have hD := Ref.call_bound hcall
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hdL : 8 + dL ≤ 8 + max dL (max dN dE) := by omega
  have hdN : 8 + dN ≤ 8 + max dL (max dN dE) := by omega
  have hdE : 8 + dE ≤ 8 + max dL (max dN dE) := by omega
  exact (cuts2 (8 + max dL (max dN dE)) x R ra t).runs_label
    (fun
      | .entry => r_entry hk _ hD hdL hdN hlit hnat x R ra t
      | .loop Rt c st w e tab pre => r_loop hk _ hD hdL hdE hlit hent x R ra t Rt c st w e tab pre
      | .close Rt c0 n st0 st w e tab0 hv en pre =>
        r_close hk _ hD hdL hlit x R ra t Rt c0 n st0 st w e tab0 hv en pre)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem pn_blob_meets {k dL dN dE : Nat}
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hnat : F1.PsNat.psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hent : pnEntryC.Meets dE (Kraken.Labels.label! "pn_entry"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_blob k) :
    pnBlobC.Meets (48 + max dL (max dN dE)) (Kraken.Labels.label! "pn_blob") :=
  pn_blob_meets_code (code_eq_text2 ▸ hk) hlit hnat hent

end ConLecheX86.F2.Prove.PinsC16.Blob
