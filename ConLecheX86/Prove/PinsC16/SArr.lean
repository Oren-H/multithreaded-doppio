import ConLecheX86.Prove.PinsC16.StrSpec
import ConLecheX86.Prove.PinsC16.Str
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.PinsC16.SArr
open ConLecheX86.Prove.Pins ConLecheX86.Prove.Pins.SArr

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsStr ConLecheX86.Prove.PinsC16.Str

def b0 : Program := ⸨prog|
pn_sarr:
  subq $8, %rsp
  cmpb $91, (%rdi)
  jne cl_exhausted
  addq $1, %rdi
  cmpb $93, (%rdi)
  je pn_sarr__close⸩

def b1 : Program := ⸨prog|
pn_sarr__item:
  callq pn_str
  cmpb $44, (%rdx)
  jne pn_sarr__last
  leaq 1(%rdx), %rdi
  jmp pn_sarr__item⸩

def b2 : Program := ⸨prog|
pn_sarr__last:
  movq %rdx, %rdi
  cmpb $93, (%rdi)
  jne cl_exhausted⸩

def b3 : Program := ⸨prog|
pn_sarr__close:
  leaq 1(%rdi), %rax
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

set_option maxRecDepth 8192 in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Checker3C16.fn.pn_sarr := by rfl

/-! ## The line -/

/-- The bytes from the cursor `c` on split off. -/
theorem ro_split (p : BitVec 64) (L : List (BitVec 8)) {c : Nat} (hc : c ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c) ↦ᵣ L.drop c) := by
  conv => lhs; rw [← List.take_append_drop c L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hc]

/-- The line invariant from the cursor `c` on, when no LF comes before it. -/
theorem lineInv_drop {L : List (BitVec 8)} {c : Nat} (h : LineInv L) (hno : 0x0A#8 ∉ L.take c) :
    LineInv (L.drop c) := by
  obtain ⟨⟨e, he, hlen⟩, h64⟩ := h
  have hce : c ≤ e := by
    rcases Nat.lt_or_ge e c with h' | h'
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨e, by simp only [List.getElem?_take, h', ↓reduceIte, he]⟩
    · exact h'
  refine ⟨⟨e - c, ?_, by simp; omega⟩, by simp; omega⟩
  rw [List.getElem?_drop, show c + (e - c) = e by omega, he]

/-- A byte of the line is not a LF. -/
theorem ne_lf_of_lt_line {X : List (BitVec 8)} {j : Nat} (hj : j < (line X).length) :
    X[j]'(by have := line_length_le X; omega) ≠ 0x0A#8 := by
  intro hc
  have hjX : j < X.length := by have := line_length_le X; omega
  have hj' : j < ((bytesU X).takeWhile (· != 10)).length := hj
  have hmem : ((bytesU X).takeWhile (· != 10))[j] ∈ (bytesU X).takeWhile (· != 10) := List.getElem_mem hj'
  have hp := List.all_eq_true.mp List.all_takeWhile _ hmem
  rw [(List.takeWhile_prefix (l := bytesU X) (· != 10)).getElem hj', bytesU_getElem hjX, hc] at hp
  exact absurd hp (by decide)

/-- The line ends at or before every LF. -/
theorem line_le_lf {X : List (BitVec 8)} {e : Nat} (he : X[e]? = some 0x0A#8) : (line X).length ≤ e := by
  rcases Nat.lt_or_ge e (line X).length with h | h
  · exfalso
    have hel : e < X.length := by have := line_length_le X; omega
    apply ne_lf_of_lt_line h
    rw [List.getElem?_eq_getElem hel] at he
    exact Option.some.inj he
  · exact h

/-- No LF among the first `n` bytes when `n` is at most the line's length. -/
theorem nolf_of_le_line {X : List (BitVec 8)} {n : Nat} (h : n ≤ (line X).length) : 0x0A#8 ∉ X.take n := by
  intro hm
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hm
  simp only [List.length_take] at hj
  rw [List.getElem_take] at hje
  exact ne_lf_of_lt_line (j := j) (by omega) hje

/-- One more byte that is not a LF. -/
theorem nolf_succ {L : List (BitVec 8)} {i n : Nat} (hi : 0x0A#8 ∉ L.take i) (hn : 0x0A#8 ∉ (L.drop i).take n)
    (hlt : n < (L.drop i).length) (hb : (L.drop i)[n] ≠ 0x0A#8) : 0x0A#8 ∉ L.take (i + (n + 1)) := by
  rw [List.take_add, List.mem_append, not_or]
  refine ⟨hi, ?_⟩
  rw [List.take_add_one, List.mem_append, not_or, List.getElem?_eq_getElem hlt]
  exact ⟨hn, by simp only [Option.toList_some, List.mem_singleton]; exact fun e => hb e.symm⟩

/-- The byte `cmpb $c` compared. -/
theorem byte_eq_at {L : List (BitVec 8)} {off c : Nat} (h : off < L.length)
    (he : wordOfBytes .W8 ((L.drop off).take 1) = BitVec.ofNat 8 c) : L[off] = BitVec.ofNat 8 c := by
  have e := congrArg BitVec.toNat he
  rw [wob8_at h, BitVec.toNat_ofNat] at e
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_ofNat]

theorem byte_ne_lf {L : List (BitVec 8)} {off c : Nat} (h : off < L.length) (hc : c < 256) (hc10 : c ≠ 10)
    (he : wordOfBytes .W8 ((L.drop off).take 1) = BitVec.ofNat 8 c) : L[off] ≠ 0x0A#8 := by
  rw [byte_eq_at h he]
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The region of the stack below the entry's return cell (`r` the loop's `rsp`, the entry's `r + 8`): pn_str's
grant, the call's return cell, the alignment slot. -/
theorem grant32 (r : BitVec 64) :
    memRegion (r + 8#64 - 32#64) 32 = memRegion (r - 24#64) 16 ∗ memRegion (r - 8#64) 8 ∗ memRegion r 8 := by
  have e0 : r + 8#64 - 32#64 = r - 24#64 := by bv_omega
  rw [e0, show (32 : Nat) = 16 + 16 from rfl, memRegion_split (r - 24#64) 16 16 (by decide),
    show r - 24#64 + BitVec.ofNat 64 16 = r - 8#64 by bv_omega, show (16 : Nat) = 8 + 8 from rfl,
    memRegion_split (r - 8#64) 8 8 (by decide), show r - 8#64 + BitVec.ofNat 64 8 = r by bv_omega]

/-- The entry's grant (`r` the entry's `rsp`), as the item loop holds it. -/
theorem grant32' (r : BitVec 64) :
    memRegion (r - 32#64) 32 = memRegion (r - 32#64) 16 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (32 : Nat) = 16 + 16 from rfl, memRegion_split (r - 32#64) 16 16 (by decide),
    show r - 32#64 + BitVec.ofNat 64 16 = r - 16#64 by bv_omega, show (16 : Nat) = 8 + 8 from rfl,
    memRegion_split (r - 16#64) 8 8 (by decide), show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]

theorem nolf_one {L : List (BitVec 8)} (h1 : 1 ≤ L.length) (h0 : L[0] ≠ 0x0A#8) : 0x0A#8 ∉ L.take 1 := by
  match L, h1 with
  | a :: rest, _ =>
    simp only [List.getElem_cons_zero] at h0
    simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false]
    exact fun e => h0 e.symm

theorem nolf_two {L : List (BitVec 8)} (h2 : 2 ≤ L.length) (h0 : L[0] ≠ 0x0A#8) (h1 : L[1] ≠ 0x0A#8) :
    0x0A#8 ∉ L.take 2 := by
  match L, h2 with
  | a :: b :: rest, _ =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => h0 e.symm, fun e => h1 e.symm⟩

theorem off_add (p : BitVec 64) (i n : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 n + 1#64 = p + BitVec.ofNat 64 (i + (n + 1)) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

variable [XHost]

/-! ## The two ways out -/

/-- A return of `pn_sarr`: what the contract's outcome asks, from the result and the memory. -/
theorem sarr_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {w0 w1 : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : pnSArrC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗
      (Str.cells x w0 w1 x.buf ∗ R)) :
    pnSArrC.Outcome (Str.D + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  exact hm.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
    (SepProp.entails_trans (SepProp.sepExists_intro (P := fun w1' => Str.cells x w0 w1' x.buf) w1)
      (SepProp.sepExists_intro (P := fun w0' => ∃∗ w1' : BitVec 64, Str.cells x w0' w1' x.buf) w0)))))

/-- A load of byte `off` of a read-only byte list, stated at the goal (the memory assertion taken from it). -/
theorem wpS_rd8 {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) {addr : BitVec 64}
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off < L.length) (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W8 (wordOfBytes .W8 ((L.drop off).take 1)) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  k (rd_at off .W8 h (by simp only [Width.bytes]; omega) haddr)

/-! ## The cuts -/

inductive Cut
  | entry
  /-- the item loop: the cursor `p + i`, the slot's words `w0 w1` -/
  | item (i : Nat) (w0 w1 : BitVec 64)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pn_sarr" | .item _ _ _ => "pn_sarr__item"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnSArrC.args x s ∧ pnSArrC.acc x s ∧ StackAt 32 s.regs.rsp.toBitVec
    | .item i _ _ => fun s => t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
        s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.r14.toBitVec = x.S ∧ LineInv x.L ∧ (x.buf.length = x.cap ∧ x.cap ≤ 2 ^ 28 ∧ 0 < x.cap) ∧ pnStrC.acc x s ∧
        X86WP.RdOK (s.regs.rsp.toBitVec - 24#64) 40 ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 24#64) 40 ∧
        s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 i ∧ i ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take i
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 32 ∗ (Str.cells x x.w0 x.w1 x.buf ∗ R))
    | .item _ w0 w1 => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 24#64) 16 ∗ (Str.cells x w0 w1 x.buf ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .item i _ _ => fun _ => x.L.length - i

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pnSArrC.Outcome (Str.D + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hS, hLI, hbl⟩, ⟨hrL, hrc, hrb, hws, hwb⟩, hsr, hsw⟩ := hpre
  have hL8 : 8 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; omega
  simp only [Str.cells] at hmem ⊢
  have r0 := rd_at (Q := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 32 ∗
      (((x.p ↦ᵣ x.L) ∗ (PsStrC16.clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
        ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ ((x.S + 864#64) ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (a := x.p) (L := x.L) (addr := s.regs.rdi.toBitVec) 0 .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdi]; simp)
  have r1 := rd_at (Q := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 32 ∗
      (((x.p ↦ᵣ x.L) ∗ (PsStrC16.clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
        ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ ((x.S + 864#64) ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (a := x.p) (L := x.L) (addr := s.regs.rdi.toBitVec + 1#64) 1 .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdi])
  have hrL' : X86WP.RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hrL
  have hL64 := hLI.2
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨Or.inr (Or.inr rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, hm.mono drop3⟩
  ·
    rename_i h91 _
    have h0 : x.L[0] ≠ 0x0A#8 := byte_ne_lf (by omega) (by decide) (by decide) h91
    xcut (.item 1 x.w0 x.w1)
    · refine ⟨?_, ?_, hsaved, hdf, hkept, hS, hLI, hbl, ⟨hrL, hrc, hrb, hws, hwb⟩, hsr.within (by bv_omega),
        hsw.within (by bv_omega), ?_, by omega, nolf_one (by omega) h0⟩
      · rw [hsp]
      · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        bv_omega
      · show s.regs.rdi.toBitVec + 1#64 = x.p + BitVec.ofNat 64 1
        rw [hdi]
    · rw [grant32'] at hm
      simp only [Str.cells]
      xsep hm
    · show x.L.length - 1 < 2 ^ 64
      omega
  ·
    rename_i h91 h93
    have h0 : x.L[0] ≠ 0x0A#8 := byte_ne_lf (by omega) (by decide) (by decide) h91
    have h1 : x.L[1] ≠ 0x0A#8 := byte_ne_lf (by omega) (by decide) (by decide) h93
    xend
    refine sarr_ret (w0 := x.w0) (w1 := x.w1) (by rw [← hsp]) hdf hsaved hkept
      ⟨2, le_line (nolf_two (by omega) h0 h1) (by omega), ?_⟩ ?_
    · show s.regs.rdi.toBitVec + 2#64 = x.p + BitVec.ofNat 64 2
      rw [hdi]
    · rw [← hsp]
      simp only [Str.cells]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_item {k : Nat} (hk : XInfixAt code k) (hstr : pnStrC.Meets Str.D (Kraken.Labels.label! "pn_str"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (w0 w1 : BitVec 64) :
    (cuts x R ra t).Region (pnSArrC.Outcome (Str.D + 16) x R ra t) (.item i w0 w1) := by
  xenter hk
  obtain ⟨htsp, hal, hsaved, hdf, hkept, hS, hLI, hbl, ⟨hrL, hrc, hrb, hws, hwb⟩, hsr, hsw, hdi, hiL, hnl⟩ := hpre
  have hL64 := hLI.2
  have hLIi := lineInv_drop hLI hnl
  simp only [Str.cells] at hmem ⊢
  have hws' : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hsw.within (by bv_omega)
  xrun hk
  rw [ro_split x.p x.L hiL]
  xcallHe hstr with (⟨⟨x.p + BitVec.ofNat 64 i, x.L.drop i, x.S, w0, w1, x.base, x.buf⟩, x.cap⟩ : Args) (frame := F)
  case hd => decide
  case hmem =>
    simp only [pnStrC, Str.cells, Str.D]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, hS, hLIi, hbl⟩
  case hacc =>
    refine ⟨?_, hrc, hrb, hws, hwb⟩
    show X86WP.RdOK (x.p + BitVec.ofNat 64 i) (x.L.drop i).length
    rw [List.length_drop]
    exact hrL.within (by rw [X86WP.bv_add_sub_cancel_left]; simp; omega)
  case hstk =>
    show X86WP.Mech.StackAt 16 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans hsaved.2.2.2.2.1,
      hends.2.2.1.trans hsaved.2.2.2.2.2, hends.2.2.2.1, kept_trans (s := s) hkept hends.2.2.2.2⟩,
      hm'.mono any_frame3⟩))
  case hret =>
    intro s' hres
    obtain ⟨n, str, hrd, hnL, hlfn, hdx, hax, hby⟩ := hres
    change s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 i + BitVec.ofNat 64 n at hdx
    change 0x0A#8 ∉ (x.L.drop i).take n at hlfn
    have hnlt : n < (x.L.drop i).length := by
      obtain ⟨⟨e, he, hlen⟩, -⟩ := hLIi
      have hne : n ≤ e := by
        rcases Nat.lt_or_ge e n with h' | h'
        · exfalso; apply hlfn
          rw [List.mem_iff_getElem?]
          exact ⟨e, by simp only [List.getElem?_take, h', ↓reduceIte, he]⟩
        · exact h'
      omega
    have hnlt' : i + n < x.L.length := by rw [List.length_drop] at hnlt; omega
    have hrdx : X86WP.RdOK s'.regs.rdx.toBitVec 1 := hrL.within (by
      rw [hdx, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      have := Nat.mod_le (i % 2 ^ 64 + n % 2 ^ 64) (2 ^ 64)
      have := Nat.mod_le i (2 ^ 64)
      have := Nat.mod_le n (2 ^ 64)
      omega)
    simp only [pnStrC, Str.cells, Str.D]
    xnormt
    refine wpS_rd8 (a := x.p + BitVec.ofNat 64 i) (L := x.L.drop i) n (addr := s'.regs.rdx.toBitVec) (by xent)
      hnlt hdx (fun r0 => ?_)
    xrun hk
    ·
      rename_i h44
      have hb : (x.L.drop i)[n] ≠ 0x0A#8 := byte_ne_lf hnlt (by decide) (by decide) h44
      xcut (.item (i + (n + 1)) (x.p + BitVec.ofNat 64 i + 1#64) s'.regs.rax.toBitVec)
      · refine ⟨htsp, hal, hsaved, rfl, hkept, hS, hLI, hbl, ⟨hrL, hrc, hrb, hws, hwb⟩, hsr, hsw, ?_, by omega,
          nolf_succ hnl hlfn hnlt hb⟩
        show s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (i + (n + 1))
        rw [hdx, off_add]
      · simp only [Str.cells]
        rw [ro_split x.p x.L hiL]
        xsep hm
      · show x.L.length - (i + (n + 1)) < x.L.length - i
        omega
    ·
      xend
      exact Or.inr ⟨⟨Or.inr (Or.inr rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩, any_of (by xent) hm⟩
    ·
      rename_i _ h93
      have hb : (x.L.drop i)[n] ≠ 0x0A#8 := byte_ne_lf hnlt (by decide) (by decide) h93
      xend
      refine sarr_ret (w0 := x.p + BitVec.ofNat 64 i + 1#64) (w1 := s'.regs.rax.toBitVec) ?_ rfl hsaved hkept
        ⟨i + (n + 1), le_line (nolf_succ hnl hlfn hnlt hb) (by omega), ?_⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp, BitVec.add_assoc]
        rfl
      · show s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (i + (n + 1))
        rw [hdx, off_add]
      · rw [htsp, grant32]
        simp only [Str.cells]
        rw [ro_split x.p x.L hiL]
        xsep hm

/-- **`pn_sarr` meets `pnSArrC`** on every host that holds its code, at every placement `k`, when the code at
`pn_str` meets `pnStrC` with a stack of `Str.D` bytes. -/
theorem pn_sarr_meets_code {k : Nat} (hk : XInfixAt code k)
    (hstr : pnStrC.Meets Str.D (Kraken.Labels.label! "pn_str")) :
    pnSArrC.Meets (Str.D + 16) (Kraken.Labels.label! "pn_sarr") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .item i w0 w1 => r_item hk hstr x R ra t i w0 w1)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`pn_sarr`, the pinned text.** The code the reader reads from the pinned text of `pn_sarr`,
placed anywhere in any host program whose code at `pn_str` meets `pnStrC` (`Str.pn_str_meets` proves it of the
pinned text of `pn_str`), meets `pnSArrC` with a stack of 32 bytes below its return cell: for every cursor `p` with
the line's bytes `L` (line invariant), `r14 = S`, the slot at `S + 864`, STRBUF's base word at `S + 1616` and
STRBUF (`cap` bytes, `cap ≤ 2^28`, its size word at `S + 2176`), every caller's frame and return address, the call either returns (System V registers kept,
the line, the table, the base word and STRBUF unchanged, the slot's two words free) with `rax = p + n` for
some `n` at most the line's length; or it ends at a give-up with `r14`, `r15`, DF and the machine constants as at
the call (`F1.GiveUpAt`). -/
theorem pn_sarr_meets {k : Nat} (hstr : pnStrC.Meets Str.D (Kraken.Labels.label! "pn_str"))
    (hk : XInfixAt ConLecheX86.Text.Checker3C16.fn.pn_sarr k) : pnSArrC.Meets (Str.D + 16) (Kraken.Labels.label! "pn_sarr") :=
  pn_sarr_meets_code (code_eq_text ▸ hk) hstr

end ConLecheX86.Prove.PinsC16.SArr
