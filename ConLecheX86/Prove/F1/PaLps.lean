import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F1.Look
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.F2.Prove.F1.MaskTab
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem Bnd below_of word_ne)
open ConLecheX86.F2.Prove.F1.Masks (NTab Own TabCells tab_key tab_bit tab_ok hash_lt step_place)

namespace ConLecheX86.Prove.F1.PaLps

open ConLecheX86.Prove.F1.Apply

/-- `pa_lps:` the head (17 instructions). -/
def b0 : Program := ⸨prog|
pa_lps:
  movq %rsi, %rax
  shrq $32, %rax
  jne cl_decline
  movq 1120(%r14), %rax
  leaq 2(%rsi), %rcx
  shrq %rcx
  addq %rax, %rcx
  cmpq 1128(%r14), %rcx
  ja cl_exhausted
  movq %rcx, 1120(%r14)
  movq 1112(%r14), %rdx
  leaq (%rdx,%rax,8), %rdx
  movl %esi, (%rdx)
  movq 1072(%r14), %r8
  movq 1024(%r14), %r9
  xorl %ecx, %ecx
  movl %ecx, 4040(%r14)⸩

/-- `pa_lps__loop:` the loop: the handle is written, its hash is the first place. -/
def b1 : Program := ⸨prog|
pa_lps__loop:
  cmpq %rsi, %rcx
  jae pa_lps__done
  movq (%rdi,%rcx,8), %r10
  cmpq %r8, %r10
  jae cl_reject
  movl (%r9,%r10,4), %r10d
  testl %r10d, %r10d
  je cl_reject
  movl %r10d, 4(%rdx,%rcx,4)
  imull $-1640531535, %r10d, %r11d
  shrl $24, %r11d⸩

/-- `pa_lps__look:` the look for the name's place. -/
def b2 : Program := ⸨prog|
pa_lps__look:
  cmpl %r10d, 3133440(%r14,%r11,8)
  je pa_lps__found
  cmpl $0, 3133440(%r14,%r11,8)
  je pa_lps__next
  addl $1, %r11d
  andl $255, %r11d
  jmp pa_lps__look⸩

/-- `pa_lps__found:` the place's bits are own. -/
def b3 : Program := ⸨prog|
pa_lps__found:
  movl 3133444(%r14,%r11,8), %r11d
  orl %r11d, 4040(%r14)⸩

/-- `pa_lps__next:` on to the next name. -/
def b4 : Program := ⸨prog|
pa_lps__next:
  addq $1, %rcx
  jmp pa_lps__loop⸩

/-- `pa_lps__done:` the return. -/
def b5 : Program := ⸨prog|
pa_lps__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-- The ghost value of a call: the id maps, the declaration area, the k ids at `rdi`, the model's NAME map. -/
structure Args where
  m : IdImg
  d : DeclImg
  ids : List (BitVec 64)
  names : Array Handle

/-- The words of `L` (`lpsWords`, DeclView): `ceil((k + 1) / 2)`. -/
abbrev wN (x : Args) : Nat := lpsWords x.ids.length

/-- The u32 slot `j` of a word list set to `v` (slot `2 i` is the low half of word `i`). -/
def setU32 (ws : List (BitVec 64)) (j : Nat) (v : BitVec 32) : List (BitVec 64) :=
  ws.set (j / 2) (putW (ws.getD (j / 2) 0#64) (4 * (j % 2)) .W32 v)

/-- The u32 slots `j, j + 1, ...` set to `vs`, in order. -/
def fillU32 : List (BitVec 64) → Nat → List (BitVec 32) → List (BitVec 64)
  | ws, _, [] => ws
  | ws, j, v :: vs => fillU32 (setU32 ws j v) (j + 1) vs

/-- The first `i` handles of the list (NAMEMAP's cells at the ids). -/
def vals (x : Args) (i : Nat) : List (BitVec 32) :=
  (x.ids.take i).map (fun id => x.m.nm.cells.getD id.toNat 0#32)

/-- The first `i` names of the list. -/
abbrev Ps (x : Args) (i : Nat) : List Handle := (vals x i).map BitVec.toNat

/-- The words of BLOCK that `L` takes, before the call. -/
def area0 (x : Args) : List (BitVec 64) := (x.d.bw.drop x.d.top).take (wN x)

/-- Those words after the count and the first `i` handles are written. -/
def area (x : Args) (i : Nat) : List (BitVec 64) :=
  fillU32 (area0 x) 0 (BitVec.ofNat 32 x.ids.length :: vals x i)

/-- BLOCK after the call. -/
def lpsOut (x : Args) : List (BitVec 64) :=
  x.d.bw.take x.d.top ++ area x x.ids.length ++ x.d.bw.drop (x.d.top + wN x)

/-- The declaration area after the call. -/
def lpsD (x : Args) : DeclImg := { x.d with bw := lpsOut x, top := x.d.top + wN x }

variable [XHost]

/-- **The contract of `pa_lps`.** -/
def lpsC : Contract Args where
  pre x t := IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec x.d ∗
    ((t.regs.rdi.toBitVec ↦₆₄* x.ids) ∗ memRegion (t.regs.r14.toBitVec + 4040#64) 4)
  args x t := t.regs.rsi.toBitVec.toNat = x.ids.length ∧ x.m.cap ≤ x.m.nm.cells.length ∧
    x.d.bw.length = x.d.bcap ∧ x.d.top ≤ x.d.bcap ∧ x.d.bcap ≤ 2 ^ 32 ∧ x.m.cap ≤ 2 ^ 32 ∧ x.m.tab.OK
  post x t s := ∃∗ own : BitVec 32, ⌜Own x.m.tab own (Ps x x.ids.length) ∧ s.regs.rax.toBitVec.toNat = x.d.top ∧ x.ids.length < 2 ^ 32 ∧
      x.d.top + wN x ≤ x.d.bcap ∧ ∀ i (hi : i < x.ids.length), Bnd x.m.nm.cells x.m.cap (x.ids[i]).toNat⌝ ∗
    IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec (lpsD x) ∗
      ((t.regs.rdi.toBitVec ↦₆₄* x.ids) ∗ ((t.regs.r14.toBitVec + 4040#64) ↦₃₂ own))
  ends _ t a s := GiveUpAt t a s
  acc x t := DeclAcc t.regs.r14.toBitVec x.d ∧ RdOK x.m.nm.base (4 * x.m.cap) ∧
    RdOK t.regs.rdi.toBitVec (8 * x.ids.length) ∧ NamAcc t.regs.r14.toBitVec

omit [XHost] in
theorem setU32_length (ws : List (BitVec 64)) (j : Nat) (v : BitVec 32) : (setU32 ws j v).length = ws.length := by
  simp [setU32]

omit [XHost] in
theorem fillU32_length (ws : List (BitVec 64)) (j : Nat) (vs : List (BitVec 32)) :
    (fillU32 ws j vs).length = ws.length := by
  induction vs generalizing ws j with
  | nil => rfl
  | cons v vs ih => simp only [fillU32]; rw [ih, setU32_length]

omit [XHost] in
theorem fillU32_append (ws : List (BitVec 64)) (j : Nat) (l : List (BitVec 32)) (v : BitVec 32) :
    fillU32 ws j (l ++ [v]) = setU32 (fillU32 ws j l) (j + l.length) v := by
  induction l generalizing ws j with
  | nil => rfl
  | cons w l ih =>
    simp only [List.cons_append, fillU32, ih, List.length_cons]
    rw [show j + 1 + l.length = j + (l.length + 1) by omega]

omit [XHost] in
theorem area_zero (x : Args) : area x 0 = setU32 (area0 x) 0 (BitVec.ofNat 32 x.ids.length) := by
  simp [area, vals, fillU32]

omit [XHost] in
theorem area_succ (x : Args) {i : Nat} (hi : i < x.ids.length) :
    area x (i + 1) = setU32 (area x i) (i + 1) (x.m.nm.cells.getD (x.ids.getD i 0#64).toNat 0#32) := by
  have hv : vals x (i + 1) = vals x i ++ [x.m.nm.cells.getD (x.ids.getD i 0#64).toNat 0#32] := by
    simp only [vals]
    rw [List.take_add_one, List.map_append]
    congr 1
    rw [List.getElem?_eq_getElem hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hl : (vals x i).length = i := by simp [vals]; omega
  simp only [area]
  rw [hv, ← List.cons_append, fillU32_append, List.length_cons, hl]
  congr 1; omega

omit [XHost] in
theorem area0_length (x : Args) (h : x.d.top + wN x ≤ x.d.bw.length) : (area0 x).length = wN x := by
  simp only [area0, List.length_take, List.length_drop]; omega

omit [XHost] in
/-- BLOCK as the words before `top`, the words of `L`, the rest. -/
theorem words_split3 (bb : BitVec 64) (ws : List (BitVec 64)) (o w : Nat) (h : o ≤ ws.length) :
    (bb ↦₆₄* ws) = (bb ↦₆₄* ws.take o) ∗ ((bb + BitVec.ofNat 64 o * 8#64) ↦₆₄* (ws.drop o).take w) ∗
      ((bb + BitVec.ofNat 64 o * 8#64 + BitVec.ofNat 64 (8 * ((ws.drop o).take w).length)) ↦₆₄* ws.drop (o + w)) := by
  conv => lhs; rw [← List.take_append_drop o ws, ← List.take_append_drop w (ws.drop o)]
  rw [WordList.words_append, WordList.words_append, List.drop_drop, List.length_take, Nat.min_eq_left h,
    WordList.ofNat_mul8]

omit [XHost] in
/-- The same three parts joined, with a middle part of the same length. -/
theorem words_join3 (bb : BitVec 64) (A B C : List (BitVec 64)) (o : Nat) (hA : A.length = o) :
    (bb ↦₆₄* A) ∗ ((bb + BitVec.ofNat 64 o * 8#64) ↦₆₄* B) ∗
      ((bb + BitVec.ofNat 64 o * 8#64 + BitVec.ofNat 64 (8 * B.length)) ↦₆₄* C) = (bb ↦₆₄* (A ++ B ++ C)) := by
  rw [List.append_assoc, WordList.words_append, WordList.words_append, hA, WordList.ofNat_mul8]

/-- A return of `pa_lps`: what the contract's outcome asks, from the result and the memory. -/
theorem lps_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {own : BitVec 32}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : Own x.m.tab own (Ps x x.ids.length) ∧ st.regs.rax.toBitVec.toNat = x.d.top ∧ x.ids.length < 2 ^ 32 ∧
      x.d.top + wN x ≤ x.d.bcap ∧ ∀ i (hi : i < x.ids.length), Bnd x.m.nm.cells x.m.cap (x.ids[i]).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec (lpsD x) ∗
        ((t.regs.rdi.toBitVec ↦₆₄* x.ids) ∗ ((t.regs.r14.toBitVec + 4040#64) ↦₃₂ own))) ∗ R)) :
    lpsC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [lpsC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨own, SepProp.pure_intro hres h hp⟩

omit [XHost] in
theorem mul4_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 62) : (v * 4#64).toNat = 4 * v.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

inductive Cut | entry | loop (own : BitVec 32) | look (own : BitVec 32)

def LoopMem (x : Args) (t s : MachineData) (i : Nat) (own : BitVec 32) : SepProp :=
  ((t.regs.r14.toBitVec + 1024#64) ↦₆₄ x.m.nm.base) ∗ ((t.regs.r14.toBitVec + 1032#64) ↦₆₄ x.m.lv.base) ∗
  ((t.regs.r14.toBitVec + 1040#64) ↦₆₄ x.m.ex.base) ∗ ((t.regs.r14.toBitVec + 1048#64) ↦₆₄ BitVec.ofNat 64 x.m.nn) ∗
  ((t.regs.r14.toBitVec + 1056#64) ↦₆₄ BitVec.ofNat 64 x.m.nl) ∗
  ((t.regs.r14.toBitVec + 1064#64) ↦₆₄ BitVec.ofNat 64 x.m.ne) ∗
  ((t.regs.r14.toBitVec + 1072#64) ↦₆₄ BitVec.ofNat 64 x.m.cap) ∗
  ConLecheX86.Prove.Store.pointsToWords32 s.regs.r9.toBitVec x.m.nm.cells ∗
  ConLecheX86.Prove.Store.pointsToWords32 x.m.lv.base x.m.lv.cells ∗
  ConLecheX86.Prove.Store.pointsToWords32 x.m.ex.base x.m.ex.cells ∗ MaskCells t.regs.r14.toBitVec x.m.ex.base x.m.exm x.m.lvm x.m.tab x.m.xl ∗
  ((t.regs.r14.toBitVec + 1080#64) ↦₆₄ x.d.db) ∗ ((t.regs.r14.toBitVec + 1088#64) ↦₆₄ BitVec.ofNat 64 x.d.n) ∗
  ((t.regs.r14.toBitVec + 1096#64) ↦₆₄ BitVec.ofNat 64 x.d.cap) ∗ ((t.regs.r14.toBitVec + 1112#64) ↦₆₄ x.d.bb) ∗
  ((t.regs.r14.toBitVec + 1120#64) ↦₆₄ BitVec.ofNat 64 (x.d.top + wN x)) ∗
  ((t.regs.r14.toBitVec + 1128#64) ↦₆₄ BitVec.ofNat 64 x.d.bcap) ∗
  (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw.take x.d.top) ∗
  (s.regs.rdx.toBitVec ↦₆₄* area x i) ∗
  ((x.d.bb + BitVec.ofNat 64 x.d.top * 8#64 + BitVec.ofNat 64 (8 * (area0 x).length)) ↦₆₄*
    x.d.bw.drop (x.d.top + wN x)) ∗
  (s.regs.rdi.toBitVec ↦₆₄* x.ids) ∗ ((t.regs.r14.toBitVec + 4040#64) ↦₃₂ own)

/-- The registers at the loop's head and at the look: `n` names are bound. -/
def LoopRegs (x : Args) (t s : MachineData) (n : Nat) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    lpsC.args x s ∧ lpsC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 x.d.top ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.cap ∧
    s.regs.r9.toBitVec = x.m.nm.base ∧ s.regs.rdx.toBitVec = x.d.bb + BitVec.ofNat 64 x.d.top * 8#64 ∧
    n ≤ x.ids.length ∧ x.ids.length < 2 ^ 32 ∧ x.d.top + wN x ≤ x.d.bcap ∧
    ∀ i, i < n → Bnd x.m.nm.cells x.m.cap (x.ids.getD i 0#64).toNat

/-- The cut table; `z`: an empty place of the names' table. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) : Cuts Cut where
  lab | .entry => "pa_lps" | .loop _ => "pa_lps__loop" | .look _ => "pa_lps__look"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        lpsC.args x s ∧ lpsC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop own => fun s => LoopRegs x t s s.regs.rcx.toBitVec.toNat ∧ Own x.m.tab own (Ps x s.regs.rcx.toBitVec.toNat)
    | .look own => fun s => LoopRegs x t s (s.regs.rcx.toBitVec.toNat + 1) ∧ Own x.m.tab own (Ps x s.regs.rcx.toBitVec.toNat) ∧ s.regs.r11.toBitVec.toNat < 256 ∧
        BitVec.setWidth 32 s.regs.r10.toBitVec = x.m.nm.cells.getD (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat 0#32
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (lpsC.pre x t.noMem ∗ R))
    | .loop own => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LoopMem x t s s.regs.rcx.toBitVec.toNat own ∗ R))
    | .look own => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LoopMem x t s (s.regs.rcx.toBitVec.toNat + 1) own ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ => fun s => 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + 299
    | .look _ => fun s => 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + (z + 256 - s.regs.r11.toBitVec.toNat) % 256

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) :
    (cuts x R ra t z).Region (lpsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hbl, htle, hb32, hc32, hTok⟩,
    ⟨⟨hS, hDB, hBB⟩, hNM, hID, hTR⟩, hrS⟩ := hpre
  simp only [lpsC, DeclCells, IdCells]
  rw [← h14, ← hdi, words_split3 x.d.bb x.d.bw x.d.top (wN x) (by omega)]
  xstep 13
  · xend
    exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_mem hm⟩
  · xend
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_mem hm⟩
  · have h1 : s.regs.rsi.toBitVec >>> 32 = 0#64 := by assumption
    have h2 : (BitVec.ofNat 64 x.d.bcap).ult (BitVec.ofNat 64 x.d.top + (s.regs.rsi.toBitVec + 2#64) >>> 1) = false := by
      assumption
    have hk32 : x.ids.length < 2 ^ 32 := by
      have := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] at this
      rw [← hlen]; rw [Nat.shiftRight_eq_div_pow] at this; omega
    have hroom : x.d.top + wN x ≤ x.d.bcap := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h2
      simp only [wN, lpsWords]; rw [← hlen]; omega
    have ha0 : (area0 x).length = wN x := area0_length x (by omega)
    have hw : (List.take (wN x) (List.drop x.d.top x.d.bw)).length = (x.ids.length + 2) / 2 := ha0
    have hwN : wN x = (x.ids.length + 2) / 2 := rfl
    xrun hk
    xcut (.loop 0#32)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hbl, htle, hb32, hc32, hTok⟩,
        ⟨⟨hS, hDB, hBB⟩, hNM, hID, hTR⟩, hrS, rfl, rfl, rfl, rfl, by simp, hk32, hroom,
        fun i hi => by simp at hi⟩, .zero _ _⟩
    · have e1 : BitVec.ofNat 64 x.d.top + (s.regs.rsi.toBitVec + 2#64) >>> 1 = BitVec.ofNat 64 (x.d.top + wN x) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rw [hlen, hwN]; omega
      have e2 : BitVec.setWidth 32 s.regs.rsi.toBitVec = BitVec.ofNat 32 x.ids.length := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rw [hlen]
      rw [e1, e2, h14] at hm
      simp only [LoopMem]
      simp only [area_zero, setU32, area0, Nat.zero_div, Nat.zero_mod, Nat.mul_zero]
      xsep hm
    · show 300 * (x.ids.length - 0) + 299 < 2 ^ 64
      omega

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) (own : BitVec 32) :
    (cuts x R ra t z).Region (lpsC.Outcome 0 x R ra t) (.loop own) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hbl, htle, hb32, hc32, hTok⟩,
    ⟨⟨hS, hDB, hBB⟩, hNM, hID, hTR⟩, hrS, hax, hr8, hr9, hrdx, hcle, hk32, hroom, hpref⟩, hown⟩ := hpre
  simp only [LoopMem]
  have hwN : wN x = (x.ids.length + 2) / 2 := rfl
  have hal : (area x s.regs.rcx.toBitVec.toNat).length = (x.ids.length + 2) / 2 := by
    rw [area, fillU32_length]; exact area0_length x (by omega)
  have hNM' : RdOK s.regs.r9.toBitVec (4 * x.m.cap) := hr9 ▸ hNM
  have hBA : WrOK s.regs.rdx.toBitVec (8 * ((x.ids.length + 2) / 2)) := by
    rw [hrdx, WordList.ofNat_mul8]; exact hBB.sub _ _ (by rw [hbl]; omega)
  have hcl : x.m.cap ≤ x.m.nm.cells.length := hmap
  xrun hk
  · have hlt : s.regs.rcx.toBitVec.ult s.regs.rsi.toBitVec = true := by assumption
    have hi : s.regs.rcx.toBitVec.toNat < x.ids.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
    have he : (BitVec.toNat (s.regs.rcx.toBitVec * 8#64)) / 8 = s.regs.rcx.toBitVec.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    xstep 3
    · xend
      exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_mem hm⟩
    · have hult : (x.ids.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64).ult s.regs.r8.toBitVec = true := by
        assumption
      have hid : (x.ids.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64).toNat < x.m.cap := below_of hc32 (hr8 ▸ hult)
      have hid4 : (x.ids.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64 * 4#64).toNat =
          4 * (x.ids.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64).toNat := by
        exact mul4_toNat (by omega)
      rw [he] at hid hid4 ⊢
      xrun hk
      · xend
        exact Or.inr ⟨⟨GiveUp.reject, h14, h15, hdf, hkept⟩, end_mem hm⟩
      have hne := word_ne ‹(_ == 0#32) = false›
      rw [hid4, Nat.mul_div_cancel_left _ (by decide)] at hne
      xcut (.look own)
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hbl, htle, hb32, hc32, hTok⟩,
          ⟨⟨hS, hDB, hBB⟩, hNM, hID, hTR⟩, hrS, hax, hr8, hr9, hrdx, hi, hk32, hroom, ?_⟩, hown, hash_lt _, ?_⟩
        · intro i hi'
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h | h
          · exact hpref i h
          · subst h; exact ⟨hid, hne⟩
        · rw [hid4, Nat.mul_div_cancel_left _ (by decide)]
      · simp only [LoopMem]
        rw [area_succ x hi]
        simp only [setU32]
        simp only [mul4_toNat (v := s.regs.rcx.toBitVec) (by omega),
          mul4_toNat (v := x.ids.getD s.regs.rcx.toBitVec.toNat 0#64) (by omega)] at hm
        have q1 : (4 * s.regs.rcx.toBitVec.toNat + 4) / 8 = (s.regs.rcx.toBitVec.toNat + 1) / 2 := by omega
        have q2 : (4 * s.regs.rcx.toBitVec.toNat + 4) % 8 = 4 * ((s.regs.rcx.toBitVec.toNat + 1) % 2) := by omega
        have q3 : 4 * (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat / 4 =
            (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat := by omega
        rw [q1, q2, q3] at hm
        xsep hm
      · show 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + _ % 256 < 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + 299
        have := Nat.mod_lt (z + 256 - (BitVec.setWidth 64 ((x.m.nm.cells.getD ((x.ids.getD s.regs.rcx.toBitVec.toNat 0#64 * 4#64).toNat / 4) 0#32 * 2654435761#32) >>> 24)).toNat) (show 0 < 256 by decide)
        omega
  · have hge : s.regs.rcx.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    have hik : s.regs.rcx.toBitVec.toNat = x.ids.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; omega
    xend
    rw [hik] at hown
    rw [hik, hrdx, hr9, hsp, hdi] at hm
    refine lps_ret (own := own) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨hown, ?_, hk32, hroom, ?_⟩ ?_
    · rw [hax, BitVec.toNat_ofNat]; omega
    · intro i hi
      have := hpref i (by omega)
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using this
    · show m ⊨ _
      have hB : (area x x.ids.length).length = (area0 x).length := fillU32_length _ _ _
      simp only [IdCells, DeclCells, lpsD, lpsOut]
      rw [← words_join3 x.d.bb _ _ _ x.d.top (by simp; omega), hB]
      xsep hm

omit [XHost] in
/-- The name that is written at the place `i` is one of the first `i + 1`. -/
theorem mem_Ps (x : Args) {i : Nat} (hi : i < x.ids.length) : (x.m.nm.cells.getD (x.ids.getD i 0#64).toNat 0#32).toNat ∈ Ps x (i + 1) := by
  refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x.ids.getD i 0#64, ?_, rfl⟩, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩

omit [XHost] in
theorem Ps_mono (x : Args) (i : Nat) : ∀ h ∈ Ps x i, h ∈ Ps x (i + 1) := by
  intro h hh
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hh
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨u, ?_, rfl⟩, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hu
  exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩

set_option maxHeartbeats 200000 in
theorem r_look {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) (hz : z < 256) (hz0 : x.m.tab.key z = 0#32) (own : BitVec 32) :
    (cuts x R ra t z).Region (lpsC.Outcome 0 x R ra t) (.look own) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hbl, htle, hb32, hc32, hTok⟩,
    ⟨⟨hS, hDB, hBB⟩, hNM, hID, hTR⟩, hrS, hax, hr8, hr9, hrdx, hcle, hk32, hroom, hpref⟩, hown, hr11, hr10⟩ := hpre
  have hne := (hpref s.regs.rcx.toBitVec.toNat (Nat.lt_succ_self _)).2
  have hrc1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR : LoopRegs x t s (s.regs.rcx.toBitVec.toNat + 1) := ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hbl, htle, hb32, hc32, hTok⟩,
    ⟨⟨hS, hDB, hBB⟩, hNM, hID, hTR⟩, hrS, hax, hr8, hr9, hrdx, hcle, hk32, hroom, hpref⟩
  have hxr : ∀ j ∈ Ps x s.regs.rcx.toBitVec.toNat, j ∈ Ps x (s.regs.rcx.toBitVec.toNat + 1) := Ps_mono x _
  have hin := mem_Ps x (Nat.lt_of_succ_le hcle)
  simp only [LoopMem]
  rw [← h14]
  have hP : ∀ F' : SepProp, F' = ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LoopMem x s s (s.regs.rcx.toBitVec.toNat + 1) own ∗ R)) → ∃ G, F' ⊢ TabCells s.regs.r14.toBitVec x.m.tab ∗ G := by
    intro F' e; rw [e]; simp only [LoopMem, MaskCells, TabCells]; exact ⟨_, by xent⟩
  simp only [LoopMem] at hP
  have K : Unit → _ := fun _ => hP _ rfl
  clear hP
  obtain ⟨k1, k2⟩ := tab_ok (RdOK.of_wr hTR.1) hr11
  have hnext : ∀ (w : BitVec 32) (s2 : MachineData), Own x.m.tab w (Ps x (s.regs.rcx.toBitVec.toNat + 1)) → s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx → s2.regs.rbp = s.regs.rbp →
      s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.df = false → Kept s s2 → s2.regs.rdi = s.regs.rdi → s2.regs.rsi = s.regs.rsi →
      s2.regs.rax = s.regs.rax → s2.regs.r8 = s.regs.r8 → s2.regs.r9 = s.regs.r9 → s2.regs.rdx = s.regs.rdx → s2.regs.rcx.toBitVec = s.regs.rcx.toBitVec + 1#64 →
      LoopRegs x t s2 s2.regs.rcx.toBitVec.toNat ∧ Own x.m.tab w (Ps x s2.regs.rcx.toBitVec.toNat) := by
    intro w s2 ho a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7
    rw [b7, hrc1]
    refine ⟨⟨a1.trans hsp, ⟨a2.trans hbx, a3.trans hbp, a4.trans h12, a5.trans h13, a6.trans h14, a7.trans h15⟩, a8, Kept.intro, b1.trans hdi, b2.trans hsi,
      ⟨by rw [b2]; exact hlen, hmap, hbl, htle, hb32, hc32, hTok⟩, ⟨⟨by rw [a6]; exact hS, hDB, hBB⟩, hNM, by rw [b1]; exact hID, by rw [a6]; exact hTR⟩, by rw [a1]; exact hrS, by rw [b3]; exact hax,
      by rw [b4]; exact hr8, by rw [b5]; exact hr9, by rw [b6]; exact hrdx, hcle, hk32, hroom, hpref⟩, ho⟩
  have K2 : Unit → _ := fun _ => k2
  clear k2
  obtain ⟨G, hG⟩ := K ()
  have m1 := tab_key hTok hG hr11
  have M2 : Unit → _ := fun _ => tab_bit hTok hG hr11
  xstep 3
  ·
    rename_i he
    clear m1 k1
    have m2 := M2 ()
    have k2 := K2 ()
    clear M2 K2
    xrun hk
    xcut (.loop (own ||| x.m.tab.bit s.regs.r11.toBitVec.toNat))
    · refine hnext _ _ ((hown.mono hxr).or (x := (x.m.nm.cells.getD (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat 0#32).toNat) ⟨?_, ?_⟩ hin) rfl rfl rfl rfl rfl rfl rfl hdf Kept.intro rfl rfl rfl rfl rfl rfl rfl
      · rw [he, hr10]; exact hne
      · rw [he, hr10]
    · simp only [LoopMem]
      rw [hrc1, ← h14]
      xsep hm
    · show 300 * (x.ids.length - (s.regs.rcx.toBitVec + 1#64).toNat) + 299 < 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + _
      rw [hrc1]; omega
  · rename_i hn
    clear M2 K2
    xstep 2
    ·
      xrun hk
      xcut (.loop own)
      · exact hnext _ _ (hown.mono hxr) rfl rfl rfl rfl rfl rfl rfl hdf Kept.intro rfl rfl rfl rfl rfl rfl rfl
      · simp only [LoopMem]
        rw [hrc1, ← h14]
        xsep hm
      · show 300 * (x.ids.length - (s.regs.rcx.toBitVec + 1#64).toNat) + 299 < 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + _
        rw [hrc1]; omega
    ·
      rename_i h0
      xrun hk
      have hcz : s.regs.r11.toBitVec.toNat ≠ z := fun e => by rw [e, hz0] at h0; exact absurd h0 (by decide)
      xcut (.look own)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hbl, htle, hb32, hc32, hTok⟩,
          ⟨⟨hS, hDB, hBB⟩, hNM, hID, hTR⟩, hrS, hax, hr8, hr9, hrdx, hcle, hk32, hroom, hpref⟩, hown, by rw [step_place]; exact Nat.mod_lt _ (by decide), hr10⟩
      · simp only [LoopMem]
        rw [← h14]
        xsep hm
      · show 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + _ % 256 < 300 * (x.ids.length - s.regs.rcx.toBitVec.toNat) + _ % 256
        rw [step_place]; omega

theorem pa_lps_meets_code {k : Nat} (hk : XInfixAt code k) :
    lpsC.Meets 0 (Kraken.Labels.label! "pa_lps") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨z, hz, hz0⟩ := hargs.2.2.2.2.2.2.room
  exact (cuts x R ra t z).runs_label (fun | .entry => r_entry hk x R ra t z | .loop own => r_loop hk x R ra t z own | .look own => r_look hk x R ra t z hz hz0 own)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.Prove.F1.PaLps
