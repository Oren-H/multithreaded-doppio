import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.NatList

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.F1.NatListSkip

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.NatList (Args put Cells Res AccX natListC Inv Cont ro_split rd_from lineInv_drop wpS_rd
  nolf_one put_nil getD_zero line_cons_of line_ne_cons line_open grant32 nl_ret any_frame nl_rej words_at put_length
  put_snoc_split nl_end getD_dropk top_next len_next all_next ofNat_add2 pre_eq line_drop_eq nolf_add nolf_succ
  drop_drop' cont_open value_empty cont_step value_end)

def b0 : Program := ⸨prog|
pi_natlist:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  xorl %r12d, %r12d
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
  callq ps_nat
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

/-- The facts at `pi_natlist__open_ok`: the cursor `c` after the opening bracket and the whitespace after it. -/
def OpenF (x : Args) (c : Nat) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧ line x.L = 0x5B :: line (x.L.drop 1) ∧
    ConLeche.Json.skipWs (line (x.L.drop 1)) = line (x.L.drop c)

def ValF (x : Args) (c : Nat) (xs : List Nat) (f : BitVec 64) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧
    (∃ (ys : List Nat) (v : Nat) (c0 c1 : Nat), xs = ys ++ [v] ∧ Cont x.L ys c0 ∧
      ConLeche.Json.parseNumber (line (x.L.drop c0)) = some ((v : Int), line (x.L.drop c1)) ∧
      ConLeche.Json.skipWs (line (x.L.drop c1)) = line (x.L.drop c) ∧ f.toNat + ys.length = x.fuel.toNat) ∧
    (∀ v ∈ xs, v < 10 ^ 19) ∧ x.top + xs.length ≤ x.LW.length

def SepF (x : Args) (c : Nat) (xs : List Nat) (f : BitVec 64) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧ Cont x.L xs c ∧ (∀ v ∈ xs, v < 10 ^ 19) ∧
    x.top + xs.length ≤ x.LW.length ∧ f.toNat + xs.length = x.fuel.toNat + 1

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

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_natlist"
    | .openOk _ => "pi_natlist__open_ok"
    | .elem _ _ _ => "pi_natlist__elem"
    | .valOk _ _ _ => "pi_natlist__val_ok"
    | .sepOk _ _ _ => "pi_natlist__sep_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ natListC.args x s ∧ natListC.acc x s ∧
        StackAt 32 s.regs.rsp.toBitVec
    | .openOk c => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 ([] : List Nat).length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ OpenF x c
    | .elem c xs f => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 xs.length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ Inv x c xs f
    | .valOk c xs f => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 xs.length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ ValF x c xs f
    | .sepOk c xs f => fun s =>
        t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
        s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.d ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 xs.length ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ x.top ≤ x.LW.length ∧
        8 * x.LW.length < 2 ^ 64 ∧ AccX x ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ SepF x c xs f
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗ (natListC.pre x t.noMem ∗ R))
    | .openOk _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((x.p ↦ᵣ x.L) ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) x.d1 x.LW x.top x.fuel) ∗ R))
    | .elem _ xs f => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((x.p ↦ᵣ x.L) ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) x.d1 (put x.LW x.top xs)
          (x.top + xs.length) f) ∗ R))
    | .valOk _ xs f => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((x.p ↦ᵣ x.L) ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) x.d1 (put x.LW x.top xs)
          (x.top + xs.length) f) ∗ R))
    | .sepOk _ xs f => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((x.p ↦ᵣ x.L) ∗ Cells x (x.lb + BitVec.ofNat 64 (8 * x.top)) x.d1 (put x.LW x.top xs)
          (x.top + xs.length) f) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 68
    | .openOk _ => fun _ => 2 ^ 67
    | .elem _ _ f => fun _ => 4 * f.toNat + 3
    | .valOk _ _ f => fun _ => 4 * f.toNat + 2
    | .sepOk _ _ f => fun _ => 4 * f.toNat + 1

/-! ## Helpers -/

omit [XHost] in
theorem getD_at {L : List (BitVec 8)} {k : Nat} (h : k < L.length) : L.getD k 0#8 = L[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
theorem getD_drop0 {L : List (BitVec 8)} {c : Nat} (h : c < L.length) : (L.drop c).getD 0 0#8 = L[c] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
/-- No LF before the cursor: the cursor is inside the bytes (the line's LF comes at or after it). -/
theorem lt_of_nolf {L : List (BitVec 8)} {c : Nat} (hL : LineInv L) (h : 0x0A#8 ∉ L.take c) :
    c < L.length := by
  obtain ⟨⟨e, -, hlen⟩, -⟩ := lineInv_drop hL h
  simp only [List.length_drop] at hlen
  omega

omit [XHost] in
/-- A byte above `0x20` is no JSON whitespace byte and no LF. -/
theorem gt32_ws {b : BitVec 8} (h : 32 < b.toNat) : ¬ SkipWs.IsWsB b ∧ b ≠ 0x0A#8 := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl) <;> exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)

omit [XHost] in
/-- At a byte above `0x20`, con-leche's `skipWs` leaves the line as it is. -/
theorem skipWs_gt32 {L : List (BitVec 8)} {c : Nat} (hc : c < L.length) (h : 32 < (L[c]).toNat) :
    ConLeche.Json.skipWs (line (L.drop c)) = line (L.drop c) := by
  obtain ⟨hnot, hlf⟩ := gt32_ws h
  rw [ConLeche.Json.skipWs, line_of_ne hc hlf, List.dropWhile_cons, SkipWs.not_isWs_json_of hnot hlf]
  first | rfl | simp

omit [XHost] in
/-- The taken `ja` after `cmpb $32`: the byte is above `0x20`. -/
theorem gt32_of_ult {b : BitVec 8} (h : (32#8).ult b = true) : 32 < b.toNat := by
  simpa [BitVec.ult] using h

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natListC.Outcome 32 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hLI, hsi, hS, htop, hLW⟩, hacc, hsr, hsw⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  rw [← hS] at hw760 hr768 hw64
  rw [← hsi] at hwd
  rw [← hdi] at hrL
  rw [pre_eq, Cells, ← hS, ← hsi, ← hdi]
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; omega
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  xrun hk
  refine wpS_rd (a := s.regs.rdi.toBitVec) (L := x.L) 0 (addr := s.regs.rdi.toBitVec) (by xent) (by omega)
    (by simp) (fun r0 => ?_)
  generalize hb0 : x.L.getD 0 0#8 = b0 at r0
  xrun hk
  · xend
    exact nl_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept
  rename_i h91
  have hnolf1 : 0x0A#8 ∉ x.L.take 1 := nolf_one hL1 (by rw [hb0, h91]; decide)
  have h0 : line x.L = 0x5B :: line (x.L.drop 1) := line_open (by omega) (by rw [hb0, h91])
  have hL2 : 1 < x.L.length := lt_of_nolf hLI hnolf1
  have hr1 : X86WP.RdOK (s.regs.rdi.toBitVec + 1#64) (x.L.length - 1) := rd_from hrL rfl (by omega) (by omega)
  refine wpS_rd (a := s.regs.rdi.toBitVec) (L := x.L) 1 (addr := s.regs.rdi.toBitVec + 1#64) (by xent) hL2
    rfl (fun r1 => ?_)
  have hb1' : x.L[1] = x.L.getD 1 0#8 := (getD_at hL2).symm
  generalize hb1 : x.L.getD 1 0#8 = b1 at r1 hb1'
  xrun hk
  ·
    rename_i hja
    have hgt : 32 < (x.L[1]).toNat := by rw [hb1']; exact gt32_of_ult hja
    xcut (.openOk 1)
    · refine ⟨by rw [← hsp] <;> bv_omega, by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
        by rw [hdi], hsi, rfl, hsaved.2.2.2.1, hsaved.2.2.2.2.1,
        hsaved.2.2.2.2.2, hdf, hkept, hS, hLI, htop, hLW,
        ⟨hdi ▸ hrL, hsi ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw.within (by bv_omega), ?_⟩
      exact ⟨by omega, hnolf1, h0, skipWs_gt32 hL2 hgt⟩
    · simp only [Cells]
      rw [← hS, ← hsi, ← hdi, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1]
      xnormt
      xsep hm
  ·
    rw [ro_split s.regs.rdi.toBitVec x.L (c := 1) (by omega)]
    xcallHe hws with (⟨s.regs.rdi.toBitVec + 1#64, x.L.drop 1⟩ : LineArgs) (frame := f1)
    case hd => omega
    case hmem =>
      simp only [SkipWs.skipWsC, memRegion_zero]
      xnormt
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case hdf => exact hdf
    case hargs => exact ⟨rfl, lineInv_drop hLI hnolf1⟩
    case hacc =>
      show X86WP.RdOK (s.regs.rdi.toBitVec + 1#64) (x.L.drop 1).length
      rw [List.length_drop]
      exact rd_from hrL rfl hL1 (by decide)
    case hstk =>
      show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64)
      exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨j, hj, hrdx, hrax, hnolf, hwsd⟩ := hres
      simp only [X86WP.afterCall] at hrdx hrax hj hnolf hwsd
      simp only [List.length_drop] at hj
      have hnolfj : 0x0A#8 ∉ x.L.take (1 + j) := nolf_add hnolf1 hnolf
      have hws' : ConLeche.Json.skipWs (line (x.L.drop 1)) = line (x.L.drop (1 + j)) := by
        rw [← hwsd, line_drop_eq (by simp only [List.length_drop]; omega) hnolf, drop_drop']
      xrun hk
      xcut (.openOk (1 + j))
      · refine ⟨by rw [← hsp] <;> bv_omega, by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
          by rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc], hsi, rfl, hsaved.2.2.2.1, hsaved.2.2.2.2.1,
          hsaved.2.2.2.2.2, rfl, hkept, hS, hLI, htop, hLW,
          ⟨hdi ▸ hrL, hsi ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw.within (by bv_omega), ?_⟩
        exact ⟨by omega, hnolfj, h0, hws'⟩
      · simp only [SkipWs.skipWsC] at hm
        simp only [Cells]
        rw [← hS, ← hsi, ← hdi, ro_split s.regs.rdi.toBitVec x.L (c := 1) (by omega), ← hsaved.1,
          ← hsaved.2.1, ← hsaved.2.2.1]
        xnormt
        xsep hm

theorem r_open {k : Nat} (hk : XInfixAt code k)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) :
    (cuts x R ra t).Region (natListC.Outcome 32 x R ra t) (.openOk c) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hop⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  obtain ⟨hcL, hnolfc, h0, hws'⟩ := hop
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hc1 : c < x.L.length := lt_of_nolf hLI hnolfc
  have hrc : X86WP.RdOK s.regs.rbx.toBitVec (x.L.length - c) := rd_from hrL hbx hcL (by omega)
  rw [← hS] at hw760 hr768 hw64
  rw [← hbp] at hwd
  rw [Cells, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
  refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) 0 (addr := s.regs.rbx.toBitVec) (by xent)
    (by simp only [List.length_drop]; omega) (by simp) (fun r0 => ?_)
  have hb' : x.L[c] = (x.L.drop c).getD 0 0#8 := (getD_drop0 hc1).symm
  generalize hb : (x.L.drop c).getD 0 0#8 = b at r0 hb'
  xrun hk
  ·
    rename_i h93
    xcut (.elem c [] x.fuel)
    · refine ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW,
        ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, ?_⟩
      exact ⟨hcL, hnolfc, cont_open h0 hws' (line_ne_cons (c := 93#8) hc1 hb' (by simpa using h93)), by simp,
        by simp only [List.length_nil, Nat.add_zero]; omega, by simp⟩
    · simp only [Cells, put_nil, List.length_nil, Nat.add_zero]
      rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
      xnormt
      xsep hm
    · show 4 * x.fuel.toNat + 3 < 2 ^ 67
      have := x.fuel.isLt
      omega
  ·
    rename_i h93
    xend
    have hnolf2 : 0x0A#8 ∉ x.L.take (c + 1) := nolf_succ hnolfc hc1 (by rw [hb', h93]; decide)
    refine nl_ret [] x.fuel (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; bv_omega) hdf
      ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ?_ ?_
    · refine ⟨c + 1, ?_, by omega, hnolf2, ?_, by simp, by simp only [List.length_nil, Nat.add_zero]; omega,
        by simp⟩
      · show s.regs.rbx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (c + 1)
        rw [hbx, ofNat_add2]
      · rw [line_drop_eq (by omega) hnolf2]
        exact value_empty h0 hws' (by rw [line_cons_of hc1 hb' (by rw [h93]; decide), h93]; rfl)
    · rw [hsp, grant32, ← h12]
      simp only [Cells, put_nil, List.length_nil, Nat.add_zero]
      rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
      xnormt
      xsep hm

theorem r_elem {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hn : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (xs : List Nat) (f : BitVec 64) :
    (cuts x R ra t).Region (natListC.Outcome 32 x R ra t) (.elem c xs f) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hinv⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  obtain ⟨hcL, hnolfc, hcont, hxs, hroom, hfuel⟩ := hinv
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  rw [← hS] at hw760 hr768 hw64
  rw [← hbp] at hwd
  have hrc : X86WP.RdOK s.regs.rbx.toBitVec (x.L.length - c) := rd_from hrL hbx hcL (by omega)
  rw [Cells, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
  xrun hk
  xcallHe hn with (⟨s.regs.rbx.toBitVec, x.L.drop c⟩ : LineArgs) (frame := f1)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, memRegion_zero]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨rfl, lineInv_drop hLI hnolfc⟩
  case hacc =>
    show X86WP.RdOK _ (x.L.drop c).length
    rw [List.length_drop]; exact hrc
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨X86WP.RdOK.within_wr hsw (by bv_omega), hsw.within (by bv_omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (nl_end (st := s') hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s' hres
    obtain ⟨⟨n, v, hrdx, hrax, hv, hnL, hnolf, hparse⟩, -⟩ := hres
    simp only [X86WP.afterCall] at hrdx hrax hnL hnolf hparse
    simp only [List.length_drop] at hnL
    xrun hk
    ·
      xend
      exact nl_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
    rename_i hult
    have hroom' : x.top + xs.length < x.LW.length := by
      have h := hult
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
      omega
    have hwc : X86WP.WrOK (x.lb + BitVec.ofNat 64 (8 * (x.top + xs.length))) 8 :=
      hwlb.within (by rw [off_toNat (by omega)]; omega)
    rw [words_at x.lb (put x.LW x.top xs) (x.top + xs.length) (by rw [put_length hroom]; omega)]
    have hnolfcn : 0x0A#8 ∉ x.L.take (c + n) := nolf_add hnolfc hnolf
    have hcn : c + n < x.L.length := lt_of_nolf hLI hnolfcn
    have hrdn : X86WP.RdOK s'.regs.rdx.toBitVec (x.L.length - (c + n)) :=
      rd_from hrL (by rw [hrdx, hbx, ofNat_add2]) (by omega) (by omega)
    have hnum : ConLeche.Json.parseNumber (line (x.L.drop c)) = some ((v : Int), line (x.L.drop (c + n))) := by
      rw [hparse, line_drop_eq (by simp only [List.length_drop]; omega) hnolf, drop_drop']
    xrun hk
    refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) n (addr := s'.regs.rdx.toBitVec)
      (by simp only [PsNat.psNatC]; xent) (by simp only [List.length_drop]; omega) hrdx (fun r2 => ?_)
    have hb2' : x.L[c + n] = (x.L.drop c).getD n 0#8 := (getD_dropk hcn).symm
    generalize hb2 : (x.L.drop c).getD n 0#8 = b2 at r2 hb2'
    xrun hk
    ·
      rename_i hja
      have hgt : 32 < (x.L[c + n]).toNat := by rw [hb2']; exact gt32_of_ult hja
      xcut (.valOk (c + n) (xs ++ [v]) f)
      · refine ⟨hsp, hal, ?_, hbp, by rw [len_next, ← h12], h13, h14, h15, rfl, hkept, hS, hLI, htop, hLW,
          ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, ?_⟩
        · show s'.regs.rdx.toBitVec = _
          rw [hrdx, hbx, ofNat_add2]
        · exact ⟨by omega, hnolfcn, ⟨xs, v, c, c + n, rfl, hcont, hnum, skipWs_gt32 hcn hgt, hfuel⟩,
            all_next hxs hv, by simp only [List.length_append, List.length_singleton]; omega⟩
      · simp only [PsNat.psNatC] at hm
        rw [hrax] at hm
        simp only [Cells]
        rw [put_snoc_split x.lb v hroom', top_next, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
        xnormt
        xsep hm
      · show 4 * f.toNat + 2 < 4 * f.toNat + 3
        omega
    ·
      simp only [PsNat.psNatC]
      rw [ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := n) (by rw [List.length_drop]; exact hnL), drop_drop']
      xcallHe hws with (⟨s.regs.rbx.toBitVec + BitVec.ofNat 64 n, x.L.drop (c + n)⟩ : LineArgs) (frame := f2)
      case hd => omega
      case hmem =>
        simp only [SkipWs.skipWsC, memRegion_zero]
        xnormt
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs => exact ⟨hrdx, lineInv_drop hLI hnolfcn⟩
      case hacc =>
        show X86WP.RdOK _ (x.L.drop (c + n)).length
        rw [List.length_drop, show x.L.length - (c + n) = x.L.length - c - n by omega]
        exact rd_from hrc rfl (by omega) (by omega)
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨X86WP.RdOK.within_wr hsw (by bv_omega), hsw.within (by bv_omega)⟩
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s'' hres2
        obtain ⟨k2, hk2, hrdx2, hrax2, hnolf2, hws2⟩ := hres2
        simp only [X86WP.afterCall] at hrdx2 hrax2 hk2 hnolf2 hws2
        simp only [List.length_drop] at hk2
        have hws1 : ConLeche.Json.skipWs (line (x.L.drop (c + n))) = line (x.L.drop (c + n + k2)) := by
          rw [← hws2, line_drop_eq (by simp only [List.length_drop]; omega) hnolf2, drop_drop']
        xrun hk
        xcut (.valOk (c + n + k2) (xs ++ [v]) f)
        · refine ⟨hsp, hal, ?_, hbp, by rw [len_next, ← h12], h13, h14, h15, rfl, hkept, hS, hLI, htop, hLW,
            ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, ?_⟩
          · show s''.regs.rdx.toBitVec = _
            rw [hrdx2, hbx, ofNat_add2, ofNat_add2, show c + (n + k2) = c + n + k2 by omega]
          · exact ⟨by omega, nolf_add hnolfcn hnolf2, ⟨xs, v, c, c + n, rfl, hcont, hnum, hws1, hfuel⟩,
              all_next hxs hv, by simp only [List.length_append, List.length_singleton]; omega⟩
        · simp only [SkipWs.skipWsC] at hm
          rw [hrax] at hm
          simp only [Cells]
          rw [put_snoc_split x.lb v hroom', top_next, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx,
            ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := n) (by rw [List.length_drop]; exact hnL), drop_drop']
          xnormt
          xsep hm
        · show 4 * f.toNat + 2 < 4 * f.toNat + 3
          omega

theorem r_val {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (xs : List Nat) (f : BitVec 64) :
    (cuts x R ra t).Region (natListC.Outcome 32 x R ra t) (.valOk c xs f) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hval⟩ := hpre
  obtain ⟨hrL, hwd, hwlb, hw760, hr768, hw64⟩ := hacc
  obtain ⟨hcL, hnolfc, ⟨ys, v, c0, c1, rfl, hcont, hnum, hws1, hfuel⟩, hxs, hroom⟩ := hval
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hc1 : c < x.L.length := lt_of_nolf hLI hnolfc
  have hrc : X86WP.RdOK s.regs.rbx.toBitVec (x.L.length - c) := rd_from hrL hbx hcL (by omega)
  rw [← hS] at hw760 hr768 hw64
  rw [← hbp] at hwd
  rw [Cells, ← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
  refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) 0 (addr := s.regs.rbx.toBitVec) (by xent)
    (by simp only [List.length_drop]; omega) (by simp) (fun r0 => ?_)
  have hb' : x.L[c] = (x.L.drop c).getD 0 0#8 := (getD_drop0 hc1).symm
  generalize hb : (x.L.drop c).getD 0 0#8 = b at r0 hb'
  xrun hk
  ·
    rename_i h44
    have hnolf1 : 0x0A#8 ∉ x.L.take (c + 1) := nolf_succ hnolfc hc1 (by rw [hb', h44]; decide)
    have hc2 : c + 1 < x.L.length := lt_of_nolf hLI hnolf1
    have hr1 : X86WP.RdOK (s.regs.rbx.toBitVec + 1#64) (x.L.length - (c + 1)) :=
      rd_from hrL (by rw [hbx, ofNat_add2]) (by omega) (by omega)
    have hcomma : line (x.L.drop c) = 0x2C :: line (x.L.drop (c + 1)) := by
      rw [line_cons_of hc1 hb' (by rw [h44]; decide), h44]; rfl
    refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L.drop c) 1 (addr := s.regs.rbx.toBitVec + 1#64) (by xent)
      (by simp only [List.length_drop]; omega) rfl (fun r1 => ?_)
    have hb1' : x.L[c + 1] = (x.L.drop c).getD 1 0#8 := (getD_dropk hc2).symm
    generalize hb1 : (x.L.drop c).getD 1 0#8 = b1 at r1 hb1'
    xrun hk
    ·
      rename_i hja
      have hgt : 32 < (x.L[c + 1]).toNat := by rw [hb1']; exact gt32_of_ult hja
      xcut (.sepOk (c + 1) (ys ++ [v]) f)
      · refine ⟨hsp, hal, ?_, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW,
          ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, ?_⟩
        · show s.regs.rbx.toBitVec + 1#64 = _
          rw [hbx, ofNat_add2]
        · refine ⟨by omega, hnolf1, cont_step hcont hnum hws1 hcomma (skipWs_gt32 hc2 hgt), hxs, hroom, ?_⟩
          simp only [List.length_append, List.length_singleton]
          omega
      · simp only [Cells]
        rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
        xnormt
        xsep hm
      · show 4 * f.toNat + 1 < 4 * f.toNat + 2
        omega
    ·
      rw [ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := 1) (by simp only [List.length_drop]; omega),
        drop_drop']
      xcallHe hws with (⟨s.regs.rbx.toBitVec + BitVec.ofNat 64 1, x.L.drop (c + 1)⟩ : LineArgs) (frame := f1)
      case hd => omega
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
        exact rd_from hrL (by rw [hbx, ofNat_add2]) (by omega) (by omega)
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨X86WP.RdOK.within_wr hsw (by bv_omega), hsw.within (by bv_omega)⟩
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s3 hres3
        obtain ⟨k3, hk3, hrdx3, hrax3, hnolf5, hws3⟩ := hres3
        simp only [X86WP.afterCall] at hrdx3 hrax3 hk3 hnolf5 hws3
        simp only [List.length_drop] at hk3
        have hws4 : ConLeche.Json.skipWs (line (x.L.drop (c + 1))) = line (x.L.drop (c + 1 + k3)) := by
          rw [← hws3, line_drop_eq (by simp only [List.length_drop]; omega) hnolf5, drop_drop']
        xrun hk
        xcut (.sepOk (c + 1 + k3) (ys ++ [v]) f)
        · refine ⟨hsp, hal, ?_, hbp, h12, h13, h14, h15, rfl, hkept, hS, hLI, htop, hLW,
            ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, ?_⟩
          · show s3.regs.rdx.toBitVec = _
            rw [hrdx3, hbx, ofNat_add2, ofNat_add2, show c + (1 + k3) = c + 1 + k3 by omega]
          · refine ⟨by omega, nolf_add hnolf1 hnolf5, cont_step hcont hnum hws1 hcomma hws4, hxs, hroom, ?_⟩
            simp only [List.length_append, List.length_singleton]
            omega
        · simp only [SkipWs.skipWsC] at hm
          simp only [Cells]
          rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx,
            ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := 1) (by simp only [List.length_drop]; omega),
            drop_drop']
          xnormt
          xsep hm
        · show 4 * f.toNat + 1 < 4 * f.toNat + 2
          omega
  ·
    xend
    exact nl_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  ·
    rename_i _ h93
    xend
    have hN : 0x0A#8 ∉ x.L.take (c + 1) := nolf_succ hnolfc hc1 (by rw [hb', h93]; decide)
    have hcl : line (x.L.drop c) = 0x5D :: line (x.L.drop (c + 1)) := by
      rw [line_cons_of hc1 hb' (by rw [h93]; decide), h93]; rfl
    refine nl_ret (ys ++ [v]) f (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; bv_omega) hdf
      ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ?_ ?_
    · refine ⟨c + 1, ?_, by omega, hN, ?_, hxs, hroom, ?_⟩
      · show s.regs.rbx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (c + 1)
        rw [hbx, ofNat_add2]
      · rw [line_drop_eq (by omega) hN]
        exact value_end hcont hnum hws1 hcl
      · simp only [List.length_append, List.length_singleton]
        omega
    · rw [hsp, grant32, ← h12]
      simp only [Cells]
      rw [← hS, ← hbp, ro_split x.p x.L hcL, ← hbx]
      xnormt
      xsep hm

theorem r_sep {k : Nat} (hk : XInfixAt code k)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (xs : List Nat) (f : BitVec 64) :
    (cuts x R ra t).Region (natListC.Outcome 32 x R ra t) (.sepOk c xs f) := by
  xenter hk
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW, hacc, hsw, hsep⟩ := hpre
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
    omega
  have hfm : (f - 1#64).toNat = f.toNat - 1 := by bv_omega
  xcut (.elem c xs (f - 1#64))
  · refine ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hLI, htop, hLW,
      ⟨hrL, hbp ▸ hwd, hwlb, hS ▸ hw760, hS ▸ hr768, hS ▸ hw64⟩, hsw, ?_⟩
    exact ⟨hcL, hnolfc, hcont, hxs, hroom, by omega⟩
  · simp only [Cells]
    rw [← hS, ← hbp]
    xnormt
    xsep hm
  · show 4 * (f - 1#64).toNat + 3 < 4 * f.toNat + 1
    omega

/-- **`pi_natlist` meets its contract** for the hand-written blocks, placed anywhere in any host program, from
the contracts of `ps_skip_ws` and `ps_nat`. -/
theorem natList_meets_code {k : Nat} (hk : XInfixAt code k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hn : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat")) :
    natListC.Meets 32 (Kraken.Labels.label! "pi_natlist") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk hws x R ra t
      | .openOk c => r_open hk x R ra t c
      | .elem c xs f => r_elem hk hws hn x R ra t c xs f
      | .valOk c xs f => r_val hk hws x R ra t c xs f
      | .sepOk c xs f => r_sep hk x R ra t c xs f)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pi_natlist := by rfl

theorem pi_natlist_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pi_natlist k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hn : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat")) :
    natListC.Meets 32 (Kraken.Labels.label! "pi_natlist") :=
  natList_meets_code (code_eq_text ▸ hk) hws hn

end ConLecheX86.Hand.Prove.F1.NatListSkip
