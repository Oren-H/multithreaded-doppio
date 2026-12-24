import ConLecheX86.F2.Prove.F1.Gap.IdListC
import ConLecheX86.Hand.Prove.F1.NatListSkip

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F1.Gap.NatListId

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.NatList (Args put Cells AccX Cont ro_split rd_from lineInv_drop wpS_rd
  nolf_one put_nil getD_zero line_cons_of line_ne_cons line_open any_frame words_at put_length
  put_snoc_split getD_dropk top_next len_next ofNat_add2 line_drop_eq nolf_add nolf_succ
  drop_drop' cont_open value_empty cont_step value_end kept_trans numJ)
open ConLecheX86.Hand.Prove.F1.NatListSkip (OpenF getD_at getD_drop0 lt_of_nolf gt32_ws skipWs_gt32 gt32_of_ult)

def b0 : Program := ⸨prog|
pi_natlist:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  xorl %r12d, %r12d
  movq %rdx, 8(%rbp)
  movq 760(%r14), %rax
  movq %rax, (%rbp)
  cmpb $91, (%rbx)
  jne cl_reject
  addq $1, %rbx
  cmpb $32, (%rbx)
  ja pi_natlist__open_ok
  movq %rbx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx⸩

def b0a : Program := ⸨prog|
pi_natlist__open_ok:
  cmpb $93, (%rbx)
  je pi_natlist__close⸩

def b1 : Program := ⸨prog|
pi_natlist__elem:
  movq %rbx, %rdi
  movl 8(%rbp), %esi
  callq ps_id
  movq 760(%r14), %rcx
  movq 768(%r14), %rsi
  subq %rcx, %rsi
  cmpq $8, %rsi
  jb cl_exhausted
  movq %rax, (%rcx)
  leaq 8(%rcx), %rsi
  movq %rsi, 760(%r14)
  addq $1, %r12
  movq %rdx, %rbx
  cmpb $32, (%rbx)
  ja pi_natlist__val_ok
  movq %rbx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx⸩

def b1a : Program := ⸨prog|
pi_natlist__val_ok:
  cmpb $44, (%rbx)
  jne pi_natlist__end
  addq $1, %rbx
  cmpb $32, (%rbx)
  ja pi_natlist__sep_ok
  movq %rbx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx⸩

def b1b : Program := ⸨prog|
pi_natlist__sep_ok:
  subq $1, 64(%r14)
  jb cl_exhausted
  jmp pi_natlist__elem⸩

def b2 : Program := ⸨prog|
pi_natlist__end:
  cmpb $93, (%rbx)
  jne cl_reject⸩

def b3 : Program := ⸨prog|
pi_natlist__close:
  movq %r12, 8(%rbp)
  leaq 1(%rbx), %rdx
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b0a ++ b1 ++ b1a ++ b1b ++ b2 ++ b3

/-- The loop's facts at `pi_natlist__elem`: the cursor `c`, the numbers read stand at the places `ps`, the fuel word `f`. -/
def Inv (x : Args) (P : Nat → Nat → Prop) (c : Nat) (ps : List Nat) (f : BitVec 64) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧ (∃ xs, Cont x.L xs c ∧ Pairs P xs ps) ∧ (∀ v ∈ ps, v < 2 ^ 64) ∧
    x.top + ps.length ≤ x.LW.length ∧ f.toNat + ps.length = x.fuel.toNat

def ValF (x : Args) (P : Nat → Nat → Prop) (c : Nat) (ps : List Nat) (f : BitVec 64) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧
    (∃ (ys : List Nat) (v : Nat) (c0 c1 : Nat), Pairs P (ys ++ [v]) ps ∧ Cont x.L ys c0 ∧
      ConLeche.Json.parseNumber (line (x.L.drop c0)) = some ((v : Int), line (x.L.drop c1)) ∧
      ConLeche.Json.skipWs (line (x.L.drop c1)) = line (x.L.drop c)) ∧ f.toNat + (ps.length - 1) = x.fuel.toNat ∧ 1 ≤ ps.length ∧
    (∀ v ∈ ps, v < 2 ^ 64) ∧ x.top + ps.length ≤ x.LW.length

def SepF (x : Args) (P : Nat → Nat → Prop) (c : Nat) (ps : List Nat) (f : BitVec 64) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧ (∃ xs, Cont x.L xs c ∧ Pairs P xs ps) ∧ (∀ v ∈ ps, v < 2 ^ 64) ∧
    x.top + ps.length ≤ x.LW.length ∧ f.toNat + ps.length = x.fuel.toNat + 1

variable [XHost]

inductive Cut
  | entry
  /-- after the opening bracket: the cursor `c` -/
  | openOk (c : Nat)
  /-- the element loop: cursor `c`, the NATs `xs` read, the fuel word `f` -/
  | elem (c : Nat) (xs : List Nat) (f : BitVec 64)
  /-- after an element and its whitespace -/
  | valOk (c : Nat) (xs : List Nat) (f : BitVec 64)
  /-- after a `,` and its whitespace -/
  | sepOk (c : Nat) (xs : List Nat) (f : BitVec 64)

/-- What every cut keeps about the kind and the reader's state. -/
def Keep (x : Args) (κ : Nat) (q : Rd) (t : MachineData) : Prop :=
  1 ≤ κ ∧ κ ≤ 3 ∧ t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 κ ∧ q.ok ∧ Spans q.cs x.p x.L ∧ q.acc x.S

def cuts (x : Args) (κ : Nat) (q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_natlist"
    | .openOk _ => "pi_natlist__open_ok"
    | .elem _ _ _ => "pi_natlist__elem"
    | .valOk _ _ _ => "pi_natlist__val_ok"
    | .sepOk _ _ _ => "pi_natlist__sep_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdx = t.regs.rdx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ idListC.args ⟨x, κ, q⟩ s ∧ idListC.acc ⟨x, κ, q⟩ s ∧
        StackAt 88 s.regs.rsp.toBitVec
    | .openOk c => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 ([] : List Nat).length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 64#64) 96 ∧ Keep x κ q t ∧ OpenF x c
    | .elem c xs f => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 xs.length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 64#64) 96 ∧ Keep x κ q t ∧ Inv x (q.stands κ) c xs f
    | .valOk c xs f => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 xs.length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 64#64) 96 ∧ Keep x κ q t ∧ ValF x (q.stands κ) c xs f
    | .sepOk c xs f => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 xs.length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 64#64) 96 ∧ Keep x κ q t ∧ SepF x (q.stands κ) c xs f
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 88) 88 ∗ (idListC.pre ⟨x, κ, q⟩ t.noMem ∗ R))
    | .openOk _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 56 ∗
        (((x.p ↦ᵣ x.L) ∗ q.cells x.S ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) t.regs.rdx.toBitVec x.LW x.top x.fuel) ∗ R))
    | .elem _ xs f => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 56 ∗
        (((x.p ↦ᵣ x.L) ∗ q.cells x.S ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) t.regs.rdx.toBitVec (put x.LW x.top xs)
          (x.top + xs.length) f) ∗ R))
    | .valOk _ xs f => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 56 ∗
        (((x.p ↦ᵣ x.L) ∗ q.cells x.S ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) t.regs.rdx.toBitVec (put x.LW x.top xs)
          (x.top + xs.length) f) ∗ R))
    | .sepOk _ xs f => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 56 ∗
        (((x.p ↦ᵣ x.L) ∗ q.cells x.S ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) t.regs.rdx.toBitVec (put x.LW x.top xs)
          (x.top + xs.length) f) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 68
    | .openOk _ => fun _ => 2 ^ 67
    | .elem _ _ f => fun _ => 4 * f.toNat + 3
    | .valOk _ _ f => fun _ => 4 * f.toNat + 2
    | .sepOk _ _ f => fun _ => 4 * f.toNat + 1

/-! ## Helpers -/

/-- The grant of 88 bytes below the entry `rsp`: three pushes, a callee's return cell, 56 bytes for `ps_id`. -/
theorem grant88 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 88) 88 =
      memRegion (r - BitVec.ofNat 64 8) 8 ∗ (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 56) 56))) := by
  rw [X86WP.region_top_split (n := 8) (by lia) (by lia), show 88 - 8 = 80 by lia,
    X86WP.region_top_split (r := r - BitVec.ofNat 64 8) (n := 8) (by lia) (by lia),
    show 80 - 8 = 72 by lia,
    X86WP.region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8) (by lia) (by lia),
    show 72 - 8 = 64 by lia,
    X86WP.region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8) (by lia) (by lia),
    show 64 - 8 = 56 by lia]

theorem pre_eq (x : Args) (κ : Nat) (q : Rd) (t : MachineData) :
    idListC.pre ⟨x, κ, q⟩ t = (x.p ↦ᵣ x.L) ∗ q.cells x.S ∗ Cells x x.d0 x.d1 x.LW x.top x.fuel := rfl

/-- A return of `pi_natlist`: what the contract's outcome asks, from the result and the memory. -/
theorem nl_ret {x : Args} {κ : Nat} {q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} (ps : List Nat) (f : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : ListRes ⟨x, κ, q⟩ st.regs.rdx.toBitVec ps f)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 88) 88 ∗
      (((x.p ↦ᵣ x.L) ∗ q.cells x.S ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) (BitVec.ofNat 64 ps.length)
        (put x.LW x.top ps) (x.top + ps.length) f) ∗ R)) :
    idListC.Outcome 88 ⟨x, κ, q⟩ R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
  simp only [idListC]
  exact X86WP.Heap.Entails.sepExists_right ps
    (X86WP.Heap.Entails.sepExists_right f (SepProp.pure_intro hres))

/-- A jump to one of the three exits: the contract's end, the caller's frame unchanged. -/
theorem nl_rej {y : ListA} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    idListC.Outcome 88 y R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-- A callee's give-up exit: the contract's end, the caller's frame unchanged. -/
theorem nl_end {y : ListA} {R : SepProp} {ra : Int64} {t c st : MachineData} {a : Int64} {F : SepProp}
    (he : ConLecheX86.Prove.Exit.GiveUpAt c a st) (h14 : c.regs.r14 = t.regs.r14) (h15 : c.regs.r15 = t.regs.r15)
    (hkc : Kept t c) (hm : st.dmem ⊨ anyHeap ∗ F) (hF : anyHeap ∗ F ⊢ anyHeap ∗ R) :
    idListC.Outcome 88 y R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨he.1, he.2.1.trans h14, he.2.2.1.trans h15, he.2.2.2.1, kept_trans hkc he.2.2.2.2⟩,
    SepProp.Satisfies.mono hF hm⟩

omit [XHost] in
theorem all_next {ps : List Nat} {v : Nat} (h : ∀ w ∈ ps, w < 2 ^ 64) (hv : v < 2 ^ 64) :
    ∀ w ∈ ps ++ [v], w < 2 ^ 64 := by
  intro w hw
  rcases List.mem_append.mp hw with h' | h'
  · exact h w h'
  · rw [List.mem_singleton] at h'; rw [h']; exact hv

omit [XHost] in
/-- The kind's word, loaded and widened. -/
theorem kind_word {w : BitVec 64} {κ : Nat} (hκ : κ ≤ 3) (h : w.setWidth 32 = BitVec.ofNat 32 κ) :
    (w.setWidth 32).setWidth 64 = BitVec.ofNat 64 κ := by
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : Args) (κ : Nat) (q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x κ q R ra t).Region (idListC.Outcome 88 ⟨x, κ, q⟩ R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdx, hsaved, hdf, hkept, hal, ⟨hdi, hLI, hsi, hS, htop, hLW, hK1, hK3, hKw, hqok, hqs⟩, ⟨hacc, hqa⟩, hsr, hsw⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  replace hLI : LineInv x.L := hLI
  replace hdi : s.regs.rdi.toBitVec = x.p := hdi
  replace hsi : s.regs.rsi.toBitVec = x.d := hsi
  replace hS : s.regs.r14.toBitVec = x.S := hS
  replace htop : x.top ≤ x.LW.length := htop
  replace hLW : 8 * x.LW.length < 2 ^ 64 := hLW
  rw [← hS] at hw760 hr768 hw64
  rw [← hsi] at hwd
  rw [← hdi] at hrL
  have hK : Keep x κ q t := ⟨hK1, hK3, hdx ▸ hKw, hqok, hqs, hqa⟩
  rw [pre_eq, Cells, grant88, ← hS, ← hsi, ← hdi]
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; lia
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have e0 : wordOfBytes Width.W8 (List.take 1 x.L) = x.L.getD 0 0#8 := Key.load8 x.L 0 (by lia)
  xrun hk
  · xend
    exact nl_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept
  rename_i h91
  rw [e0] at h91
  have hnolf1 : 0x0A#8 ∉ x.L.take 1 := nolf_one hL1 (by rw [h91]; decide)
  have h0 : line x.L = 0x5B :: line (x.L.drop 1) := line_open (by lia) h91
  have hL2 : 1 < x.L.length := lt_of_nolf hLI hnolf1
  have hr1 : X86WP.RdOK (s.regs.rdi.toBitVec + 1#64) (x.L.length - 1) := rd_from hrL rfl (by lia) (by lia)
  refine wpS_rd (a := s.regs.rdi.toBitVec) (L := x.L) 1 (addr := s.regs.rdi.toBitVec + 1#64) (by xent) hL2
    rfl (fun r1 => ?_)
  have hb1' : x.L[1] = x.L.getD 1 0#8 := (getD_at hL2).symm
  generalize hb1 : x.L.getD 1 0#8 = b1 at r1 hb1'
  xrun hk
  ·
    rename_i hja
    have hgt : 32 < (x.L[1]).toNat := by rw [hb1']; exact gt32_of_ult hja
    xcut (.openOk 1)
    · refine ⟨by rw [← hsp] <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia,
        by rw [hdi], hsi, rfl, hsaved.2.2.2.1, hsaved.2.2.2.2.1,
        hsaved.2.2.2.2.2, hdf, hkept, hS, hLI, htop, hLW,
        ⟨hdi ▸ hrL, hsi ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hK, ?_⟩
      exact ⟨by lia, hnolf1, h0, skipWs_gt32 hL2 hgt⟩
    · simp only [Cells]
      rw [← hS, ← hsi, ← hdi, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hdx]
      xnormt
      xsep hm
  ·
    rw [ro_split s.regs.rdi.toBitVec x.L (c := 1) (by lia)]
    xcallHe hws with (⟨s.regs.rdi.toBitVec + 1#64, x.L.drop 1⟩ : LineArgs) (frame := f1)
    case hd => lia
    case hmem =>
      simp only [SkipWs.skipWsC, memRegion_zero]
      xnormt
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    case hdf => exact hdf
    case hargs => exact ⟨rfl, lineInv_drop hLI hnolf1⟩
    case hacc =>
      show X86WP.RdOK (s.regs.rdi.toBitVec + 1#64) (x.L.drop 1).length
      rw [List.length_drop]
      exact rd_from hrL rfl hL1 (by decide)
    case hstk =>
      show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64)
      exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨j, hj, hrdx, hrax, hnolf, hwsd⟩ := hres
      simp only [X86WP.afterCall] at hrdx hrax hj hnolf hwsd
      simp only [List.length_drop] at hj
      have hnolfj : 0x0A#8 ∉ x.L.take (1 + j) := nolf_add hnolf1 hnolf
      have hws' : ConLeche.Json.skipWs (line (x.L.drop 1)) = line (x.L.drop (1 + j)) := by
        rw [← hwsd, line_drop_eq (by simp only [List.length_drop]; lia) hnolf, drop_drop']
      xrun hk
      xcut (.openOk (1 + j))
      · refine ⟨by rw [← hsp] <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia,
          by rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc], hsi, rfl, hsaved.2.2.2.1, hsaved.2.2.2.2.1,
          hsaved.2.2.2.2.2, rfl, hkept, hS, hLI, htop, hLW,
          ⟨hdi ▸ hrL, hsi ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hK, ?_⟩
        exact ⟨by lia, hnolfj, h0, hws'⟩
      · simp only [SkipWs.skipWsC] at hm
        simp only [Cells]
        rw [← hS, ← hsi, ← hdi, ro_split s.regs.rdi.toBitVec x.L (c := 1) (by lia), ← hsaved.1,
          ← hsaved.2.1, ← hsaved.2.2.1, ← hdx]
        xnormt
        xsep hm

theorem r_open {k : Nat} (hk : XInfixAt code k)
    (x : Args) (κ : Nat) (q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) :
    (cuts x κ q R ra t).Region (idListC.Outcome 88 ⟨x, κ, q⟩ R ra t) (.openOk c) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hK, hop⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  obtain ⟨hcL, hnolfc, h0, hws'⟩ := hop
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hc1 : c < x.L.length := lt_of_nolf hLI hnolfc
  have hrc : X86WP.RdOK s.regs.rbx.toBitVec (x.L.length - c) := rd_from hrL hbx hcL (by lia)
  rw [← hS] at hw760 hr768 hw64
  rw [← hbp] at hwd
  rw [Cells, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
  refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) 0 (addr := s.regs.rbx.toBitVec) (by xent)
    (by simp only [List.length_drop]; lia) (by simp) (fun r0 => ?_)
  have hb' : x.L[c] = (x.L.drop c).getD 0 0#8 := (getD_drop0 hc1).symm
  generalize hb : (x.L.drop c).getD 0 0#8 = b at r0 hb'
  xrun hk
  ·
    rename_i h93
    xcut (.elem c [] x.fuel)
    · refine ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW,
        ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, hK, ?_⟩
      exact ⟨hcL, hnolfc, ⟨[], cont_open h0 hws' (line_ne_cons (c := 93#8) hc1 hb' (by simpa using h93)), .nil⟩, by simp,
        by simp only [List.length_nil, Nat.add_zero]; lia, by simp⟩
    · simp only [Cells, put_nil, List.length_nil, Nat.add_zero]
      rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
      xnormt
      xsep hm
    · show 4 * x.fuel.toNat + 3 < 2 ^ 67
      have := x.fuel.isLt
      lia
  ·
    rename_i h93
    xend
    have hnolf2 : 0x0A#8 ∉ x.L.take (c + 1) := nolf_succ hnolfc hc1 (by rw [hb', h93]; decide)
    refine nl_ret [] x.fuel (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ?_ ?_
    · refine ⟨c + 1, [], ?_, by show c + 1 ≤ x.L.length; lia, hnolf2, ?_, .nil, by simp, by simp only [List.length_nil, Nat.add_zero]; lia,
        by simp⟩
      · show s.regs.rbx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (c + 1)
        rw [hbx, ofNat_add2]
      · rw [line_drop_eq (by lia) hnolf2]
        exact value_empty h0 hws' (by rw [line_cons_of hc1 hb' (by rw [h93]; decide), h93]; rfl)
    · rw [hsp, grant88, ← h12]
      simp only [Cells, put_nil, List.length_nil, Nat.add_zero]
      rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
      xnormt
      xsep hm

theorem r_elem {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hn : opIdC.Meets 56 (Kraken.Labels.label! "ps_id"))
    (x : Args) (κ : Nat) (q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (xs : List Nat) (f : BitVec 64) :
    (cuts x κ q R ra t).Region (idListC.Outcome 88 ⟨x, κ, q⟩ R ra t) (.elem c xs f) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hK, hinv⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  obtain ⟨hcL, hnolfc, ⟨ys, hcont, hst⟩, hxs, hroom, hfuel⟩ := hinv
  obtain ⟨hK1, hK3, hKw, hqok, hqs, hqa⟩ := id hK
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  rw [← hS] at hw760 hr768 hw64
  rw [← hbp] at hwd
  have hrc : X86WP.RdOK s.regs.rbx.toBitVec (x.L.length - c) := rd_from hrL hbx hcL (by lia)
  rw [Cells, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
  xrun hk
  xcallHe hn with (⟨⟨s.regs.rbx.toBitVec, x.L.drop c⟩, κ, q⟩ : OpA) (frame := f1)
  case hd => lia
  case hmem =>
    simp only [opIdC]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨rfl, lineInv_drop hLI hnolfc, hK1, hK3, kind_word hK3 hKw, hqok, ?_⟩
    show Spans q.cs s.regs.rbx.toBitVec (x.L.drop c)
    rw [hbx]
    exact hqs.drop hcL
  case hacc =>
    refine ⟨?_, ?_⟩
    · show X86WP.RdOK _ (x.L.drop c).length
      rw [List.length_drop]; exact hrc
    · show q.acc s.regs.r14.toBitVec
      rw [hS]; exact hqa
  case hstk =>
    show X86WP.Mech.StackAt 56 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨X86WP.RdOK.within_wr hsw (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (nl_end (st := s') hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s' hres
    obtain ⟨⟨n, v, hrdx, hsv, hnL, hnolf, hparse⟩, -⟩ := hres
    simp only [X86WP.afterCall] at hrdx hsv hnL hnolf hparse
    simp only [List.length_drop] at hnL
    simp only [opIdC]
    have hv : s'.regs.rax.toBitVec.toNat < 2 ^ 64 := s'.regs.rax.toBitVec.isLt
    have hrax : s'.regs.rax.toBitVec = BitVec.ofNat 64 s'.regs.rax.toBitVec.toNat := by simp
    generalize s'.regs.rax.toBitVec.toNat = p at hv hrax hsv
    xrun hk
    ·
      xend
      exact nl_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
    rename_i hult
    have hroom' : x.top + xs.length < x.LW.length := by
      have h := hult
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
      lia
    have hwc : X86WP.WrOK (x.lb + BitVec.ofNat 64 (8 * (x.top + xs.length))) 8 :=
      hwlb.within (by rw [off_toNat (by lia)]; lia)
    rw [words_at x.lb (put x.LW x.top xs) (x.top + xs.length) (by rw [put_length hroom]; lia)]
    have hnolfcn : 0x0A#8 ∉ x.L.take (c + n) := nolf_add hnolfc hnolf
    have hcn : c + n < x.L.length := lt_of_nolf hLI hnolfcn
    have hrdn : X86WP.RdOK s'.regs.rdx.toBitVec (x.L.length - (c + n)) :=
      rd_from hrL (by rw [hrdx, hbx, ofNat_add2]) (by lia) (by lia)
    have hnum : ConLeche.Json.parseNumber (line (x.L.drop c)) = some ((v : Int), line (x.L.drop (c + n))) := by
      rw [hparse, line_drop_eq (by simp only [List.length_drop]; lia) hnolf, drop_drop']
    xrun hk
    refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) n (addr := s'.regs.rdx.toBitVec)
      (by xent) (by simp only [List.length_drop]; lia) hrdx (fun r2 => ?_)
    have hb2' : x.L[c + n] = (x.L.drop c).getD n 0#8 := (getD_dropk hcn).symm
    generalize hb2 : (x.L.drop c).getD n 0#8 = b2 at r2 hb2'
    xrun hk
    ·
      rename_i hja
      have hgt : 32 < (x.L[c + n]).toNat := by rw [hb2']; exact gt32_of_ult hja
      xcut (.valOk (c + n) (xs ++ [p]) f)
      · refine ⟨hsp, hal, ?_, hbp, by rw [len_next, ← h12], h13, h14, h15, rfl, hkept, hS, hLI, htop, hLW,
          ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, hK, ?_⟩
        · show s'.regs.rdx.toBitVec = _
          rw [hrdx, hbx, ofNat_add2]
        · exact ⟨by lia, hnolfcn, ⟨ys, v, c, c + n, hst.snoc hsv, hcont, hnum, skipWs_gt32 hcn hgt⟩, by simpa using hfuel, by simp,
            all_next hxs hv, by simp only [List.length_append, List.length_singleton]; lia⟩
      · rw [hrax] at hm
        simp only [Cells]
        rw [put_snoc_split x.lb p hroom', top_next, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
        xnormt
        xsep hm
      · show 4 * f.toNat + 2 < 4 * f.toNat + 3
        lia
    ·
      rw [ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := n) (by rw [List.length_drop]; exact hnL), drop_drop']
      xcallHe hws with (⟨s.regs.rbx.toBitVec + BitVec.ofNat 64 n, x.L.drop (c + n)⟩ : LineArgs) (frame := f2)
      case hd => lia
      case hmem =>
        simp only [SkipWs.skipWsC, memRegion_zero]
        xnormt
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs => exact ⟨hrdx, lineInv_drop hLI hnolfcn⟩
      case hacc =>
        show X86WP.RdOK _ (x.L.drop (c + n)).length
        rw [List.length_drop, show x.L.length - (c + n) = x.L.length - c - n by lia]
        exact rd_from hrc rfl (by lia) (by lia)
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨X86WP.RdOK.within_wr hsw (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s'' hres2
        obtain ⟨k2, hk2, hrdx2, hrax2, hnolf2, hws2⟩ := hres2
        simp only [X86WP.afterCall] at hrdx2 hrax2 hk2 hnolf2 hws2
        simp only [List.length_drop] at hk2
        have hws1 : ConLeche.Json.skipWs (line (x.L.drop (c + n))) = line (x.L.drop (c + n + k2)) := by
          rw [← hws2, line_drop_eq (by simp only [List.length_drop]; lia) hnolf2, drop_drop']
        xrun hk
        xcut (.valOk (c + n + k2) (xs ++ [p]) f)
        · refine ⟨hsp, hal, ?_, hbp, by rw [len_next, ← h12], h13, h14, h15, rfl, hkept, hS, hLI, htop, hLW,
            ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, hK, ?_⟩
          · show s''.regs.rdx.toBitVec = _
            rw [hrdx2, hbx, ofNat_add2, ofNat_add2, show c + (n + k2) = c + n + k2 by lia]
          · exact ⟨by lia, nolf_add hnolfcn hnolf2, ⟨ys, v, c, c + n, hst.snoc hsv, hcont, hnum, hws1⟩, by simpa using hfuel, by simp,
              all_next hxs hv, by simp only [List.length_append, List.length_singleton]; lia⟩
        · simp only [SkipWs.skipWsC] at hm
          rw [hrax] at hm
          simp only [Cells]
          rw [put_snoc_split x.lb p hroom', top_next, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx,
            ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := n) (by rw [List.length_drop]; exact hnL), drop_drop']
          xnormt
          xsep hm
        · show 4 * f.toNat + 2 < 4 * f.toNat + 3
          lia

theorem r_val {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : Args) (κ : Nat) (q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (xs : List Nat) (f : BitVec 64) :
    (cuts x κ q R ra t).Region (idListC.Outcome 88 ⟨x, κ, q⟩ R ra t) (.valOk c xs f) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hK, hval⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  obtain ⟨hcL, hnolfc, ⟨ys, v, c0, c1, hst, hcont, hnum, hws1⟩, hfuel, hpos, hxs, hroom⟩ := hval
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hc1 : c < x.L.length := lt_of_nolf hLI hnolfc
  have hrc : X86WP.RdOK s.regs.rbx.toBitVec (x.L.length - c) := rd_from hrL hbx hcL (by lia)
  rw [← hS] at hw760 hr768 hw64
  rw [← hbp] at hwd
  rw [Cells, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
  refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) 0 (addr := s.regs.rbx.toBitVec) (by xent)
    (by simp only [List.length_drop]; lia) (by simp) (fun r0 => ?_)
  have hb' : x.L[c] = (x.L.drop c).getD 0 0#8 := (getD_drop0 hc1).symm
  generalize hb : (x.L.drop c).getD 0 0#8 = b at r0 hb'
  xrun hk
  ·
    rename_i h44
    have hnolf1 : 0x0A#8 ∉ x.L.take (c + 1) := nolf_succ hnolfc hc1 (by rw [hb', h44]; decide)
    have hc2 : c + 1 < x.L.length := lt_of_nolf hLI hnolf1
    have hr1 : X86WP.RdOK (s.regs.rbx.toBitVec + 1#64) (x.L.length - (c + 1)) :=
      rd_from hrL (by rw [hbx, ofNat_add2]) (by lia) (by lia)
    have hcomma : line (x.L.drop c) = 0x2C :: line (x.L.drop (c + 1)) := by
      rw [line_cons_of hc1 hb' (by rw [h44]; decide), h44]; rfl
    refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) 1 (addr := s.regs.rbx.toBitVec + 1#64) (by xent)
      (by simp only [List.length_drop]; lia) rfl (fun r1 => ?_)
    have hb1' : x.L[c + 1] = (x.L.drop c).getD 1 0#8 := (getD_dropk hc2).symm
    generalize hb1 : (x.L.drop c).getD 1 0#8 = b1 at r1 hb1'
    xrun hk
    ·
      rename_i hja
      have hgt : 32 < (x.L[c + 1]).toNat := by rw [hb1']; exact gt32_of_ult hja
      xcut (.sepOk (c + 1) xs f)
      · refine ⟨hsp, hal, ?_, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW,
          ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, hK, ?_⟩
        · show s.regs.rbx.toBitVec + 1#64 = _
          rw [hbx, ofNat_add2]
        · refine ⟨by lia, hnolf1, ⟨_, cont_step hcont hnum hws1 hcomma (skipWs_gt32 hc2 hgt), hst⟩, hxs, hroom, ?_⟩
          lia
      · simp only [Cells]
        rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
        xnormt
        xsep hm
      · show 4 * f.toNat + 1 < 4 * f.toNat + 2
        lia
    ·
      rw [ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := 1) (by simp only [List.length_drop]; lia),
        drop_drop']
      xcallHe hws with (⟨s.regs.rbx.toBitVec + BitVec.ofNat 64 1, x.L.drop (c + 1)⟩ : LineArgs) (frame := f1)
      case hd => lia
      case hmem =>
        simp only [SkipWs.skipWsC, memRegion_zero]
        xnormt
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hargs => exact ⟨rfl, lineInv_drop hLI hnolf1⟩
      case hacc =>
        show X86WP.RdOK _ (x.L.drop (c + 1)).length
        rw [List.length_drop]
        exact rd_from hrL (by rw [hbx, ofNat_add2]) (by lia) (by lia)
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨X86WP.RdOK.within_wr hsw (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s3 hres3
        obtain ⟨k3, hk3, hrdx3, hrax3, hnolf5, hws3⟩ := hres3
        simp only [X86WP.afterCall] at hrdx3 hrax3 hk3 hnolf5 hws3
        simp only [List.length_drop] at hk3
        have hws4 : ConLeche.Json.skipWs (line (x.L.drop (c + 1))) = line (x.L.drop (c + 1 + k3)) := by
          rw [← hws3, line_drop_eq (by simp only [List.length_drop]; lia) hnolf5, drop_drop']
        xrun hk
        xcut (.sepOk (c + 1 + k3) xs f)
        · refine ⟨hsp, hal, ?_, hbp, h12, h13, h14, h15, rfl, hkept, hS, hLI, htop, hLW,
            ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, hK, ?_⟩
          · show s3.regs.rdx.toBitVec = _
            rw [hrdx3, hbx, ofNat_add2, ofNat_add2, show c + (1 + k3) = c + 1 + k3 by lia]
          · refine ⟨by lia, nolf_add hnolf1 hnolf5, ⟨_, cont_step hcont hnum hws1 hcomma hws4, hst⟩, hxs, hroom, ?_⟩
            lia
        · simp only [SkipWs.skipWsC] at hm
          simp only [Cells]
          rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx,
            ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := 1) (by simp only [List.length_drop]; lia),
            drop_drop']
          xnormt
          xsep hm
        · show 4 * f.toNat + 1 < 4 * f.toNat + 2
          lia
  ·
    xend
    exact nl_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  ·
    rename_i _ h93
    xend
    have hN : 0x0A#8 ∉ x.L.take (c + 1) := nolf_succ hnolfc hc1 (by rw [hb', h93]; decide)
    have hcl : line (x.L.drop c) = 0x5D :: line (x.L.drop (c + 1)) := by
      rw [line_cons_of hc1 hb' (by rw [h93]; decide), h93]; rfl
    refine nl_ret xs f (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ?_ ?_
    · refine ⟨c + 1, ys ++ [v], ?_, by show c + 1 ≤ x.L.length; lia, hN, ?_, hst, hxs, hroom, hfuel⟩
      · show s.regs.rbx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (c + 1)
        rw [hbx, ofNat_add2]
      · rw [line_drop_eq (by lia) hN]
        exact value_end hcont hnum hws1 hcl
    · rw [hsp, grant88, ← h12]
      simp only [Cells]
      rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
      xnormt
      xsep hm

theorem r_sep {k : Nat} (hk : XInfixAt code k)
    (x : Args) (κ : Nat) (q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (xs : List Nat) (f : BitVec 64) :
    (cuts x κ q R ra t).Region (idListC.Outcome 88 ⟨x, κ, q⟩ R ra t) (.sepOk c xs f) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hK, hsep⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  obtain ⟨hcL, hnolfc, hcont, hxs, hroom, hfuel⟩ := hsep
  rw [← hS] at hw760 hr768 hw64
  rw [← hbp] at hwd
  rw [Cells, ← hS, ← hbp]
  xrun hk
  ·
    xend
    exact nl_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  rename_i hfl
  have hf1 : 1 ≤ f.toNat := by
    have h := hfl
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h
    lia
  have hfm : (f - 1#64).toNat = f.toNat - 1 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xcut (.elem c xs (f - 1#64))
  · refine ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW,
      ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, hK, ?_⟩
    exact ⟨hcL, hnolfc, hcont, hxs, hroom, by lia⟩
  · simp only [Cells]
    rw [← hS, ← hbp]
    xnormt
    xsep hm
  · show 4 * (f - 1#64).toNat + 3 < 4 * f.toNat + 1
    lia

/-- **`pi_natlist` meets its contract** for these blocks, placed anywhere in any host program, from the contracts of `ps_skip_ws` and of `ps_id` at an operand. -/
theorem natList_meets_code {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hn : opIdC.Meets 56 (Kraken.Labels.label! "ps_id")) :
    idListC.Meets 88 (Kraken.Labels.label! "pi_natlist") := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨x, κ, q⟩ := y
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x κ q R ra t).runs_label (fun
      | .entry => r_entry hk hws x κ q R ra t
      | .openOk c => r_open hk x κ q R ra t c
      | .elem c xs f => r_elem hk hws hn x κ q R ra t c xs f
      | .valOk c xs f => r_val hk hws x κ q R ra t c xs f
      | .sepOk c xs f => r_sep hk x κ q R ra t c xs f)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.NatListId
