import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Blk.MemberCounts
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Tag2
import X86WP.Mech.Contract
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32)

/-! ## The text -/

namespace ConLecheX86.F2.Prove.F11.Blk.MC

open Kraken.X64.Parser

def b0 : Program := ⸨prog|
ib_member_counts:
  movq 48(%rdi), %r8
  movl 0(%rdi), %r9d
  xorl %r10d, %r10d
  movq 40(%rdi), %rax
  movq (%rax), %rax
  shrq $16, %rax
  movzwl %ax, %r11d
  addq %r9, %r11⸩

def b1 : Program := ⸨prog|
ib_member_counts__loop:
  cmpq %r9, %r10
  jae ib_member_counts__done
  movl 4(%r8), %eax
  xorl %ecx, %ecx⸩

def b2 : Program := ⸨prog|
ib_member_counts__pis:
  cmpb $7, 0(%r15,%rax,4)
  jne ib_member_counts__pis_end
  movl 8(%r15,%rax,4), %eax
  addq $1, %rcx
  jmp ib_member_counts__pis⸩

def b3 : Program := ⸨prog|
ib_member_counts__pis_end:
  cmpb $3, 0(%r15,%rax,4)
  jne ib_member_counts__byrec
  movl 12(%rdi), %edx
  subq %rdx, %rcx
  jb cl_reject
  movl %ecx, 12(%r8)
  jmp ib_member_counts__next⸩

def b4 : Program := ⸨prog|
ib_member_counts__byrec:
  movq 64(%rdi), %rsi
  movl 8(%rdi), %edx⸩

def b5 : Program := ⸨prog|
ib_member_counts__find:
  testq %rdx, %rdx
  je cl_reject
  cmpl %r10d, 16(%rsi)
  je ib_member_counts__found
  addq $48, %rsi
  subq $1, %rdx
  jmp ib_member_counts__find⸩

def b6 : Program := ⸨prog|
ib_member_counts__found:
  movl 12(%rsi), %ecx
  movl 8(%rsi), %eax
  cmpq %r11, %rcx
  jb cl_reject
  cmpq %rcx, %rax
  jb cl_reject
  subq %rcx, %rax
  movq %rcx, %rdx
  subq %r11, %rdx
  movl 12(%rdi), %esi
  cmpq %rsi, %rdx
  je ib_member_counts__set
  movl 8(%rdi), %edx
  cmpq %rdx, %r9
  jae cl_reject
  addq %rdx, %rsi
  addq %r11, %rsi
  subq %r9, %rsi
  cmpq %rcx, %rsi
  ja cl_reject⸩

def b7 : Program := ⸨prog|
ib_member_counts__set:
  movl %eax, 12(%r8)⸩

def b8 : Program := ⸨prog|
ib_member_counts__next:
  addq $40, %r8
  addq $1, %r10
  jmp ib_member_counts__loop⸩

def b9 : Program := ⸨prog|
ib_member_counts__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_member_counts := by rfl

end ConLecheX86.F2.Prove.F11.Blk.MC

/-! ## The machine: the cut table -/

namespace ConLecheX86.F2.Prove.F11.Blk.MC

open Kraken.X64.Parser X86WP.Loop
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.MC

set_option linter.unusedVariables false

variable {σ : Type} [IndCtx σ]

/-- The type handle of member `m` (`MS_TYPE`, the high half of word `5 m`). -/
abbrev hT (x : MCArgs σ) (m : Nat) : Nat := (hi32 x.ms (5 * m)).toNat

/-- The model's invariant at member `m` with the values `ns` of the members before it. -/
def InvM (x : MCArgs σ) (m : Nat) (ns : List Nat) : Prop :=
  ∀ ns', blockMemberCounts x.nPd x.k x.nC x.names x.rsM m (x.cvTs.drop m) x.s = .ok (.ok ns', x.s) →
    blockMemberCounts x.nPd x.k x.nC x.names x.rsM 0 x.cvTs x.s = .ok (.ok (ns ++ ns'), x.s)

variable [XHost]

inductive Cut | entry | loop (m : Nat) (ns : List Nat) | pis (m : Nat) (ns : List Nat) (cur n : Nat)
  | find (m : Nat) (ns : List Nat) (j : Nat)

/-- What every cut after the entry keeps: the call's registers, the ghosts' facts, the access facts, `r9 = k`,
`r11 = nC + k`. -/
def Com (x : MCArgs σ) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi = t.regs.rdi ∧ s.regs.rdi.toBitVec = x.p ∧ MCOK x ∧
  RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK s.regs.rdi.toBitVec 72 ∧
  RdOK x.rsA (8 * x.rs.length) ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.r9.toBitVec.toNat = x.k ∧ s.regs.r11.toBitVec.toNat = x.nC + x.k

def LoopP (x : MCArgs σ) (t : MachineData) (m : Nat) (ns : List Nat) (s : MachineData) : Prop :=
  Com x t s ∧ s.regs.r10.toBitVec.toNat = m ∧ m ≤ x.k ∧ ns.length = m ∧
  s.regs.r8.toBitVec = x.msA + BitVec.ofNat 64 (40 * m) ∧
  RdOK s.regs.r8.toBitVec (8 * (x.ms.length - 5 * m)) ∧ WrOK s.regs.r8.toBitVec (8 * (x.ms.length - 5 * m)) ∧
  InvM x m ns

def PisP (x : MCArgs σ) (t : MachineData) (m : Nat) (ns : List Nat) (cur n : Nat) (s : MachineData) : Prop :=
  LoopP x t m ns s ∧ m < x.k ∧ s.regs.rax.toBitVec.toNat = cur ∧ s.regs.rcx.toBitVec.toNat = n ∧
  ((IndCtx.store x.s).viewE? cur).isSome ∧ n + cur ≤ hT x m ∧
  (piBindP (IndCtx.store x.s) (hT x m)).1.length = n + (piBindP (IndCtx.store x.s) cur).1.length ∧
  (piBindP (IndCtx.store x.s) (hT x m)).2 = (piBindP (IndCtx.store x.s) cur).2

def FindP (x : MCArgs σ) (t : MachineData) (m : Nat) (ns : List Nat) (j : Nat) (s : MachineData) : Prop :=
  LoopP x t m ns s ∧ m < x.k ∧
  (∃ w, (IndCtx.store x.s).viewE? (piBindP (IndCtx.store x.s) (hT x m)).2 = some w ∧ ∀ u, w ≠ .sort u) ∧
  s.regs.rsi.toBitVec = x.rsA + BitVec.ofNat 64 (48 * j) ∧ s.regs.rdx.toBitVec.toNat = x.nR - j ∧ j ≤ x.nR ∧
  RdOK s.regs.rsi.toBitVec (8 * (x.rs.length - 6 * j)) ∧
  (∀ i, i < j → (lo32 x.rs (6 * i + 2)).toNat ≠ m)

def cuts (x : MCArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_member_counts"
    | .loop .. => "ib_member_counts__loop"
    | .pis .. => "ib_member_counts__pis"
    | .find .. => "ib_member_counts__find"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ (memberCountsC σ).args x s ∧ (memberCountsC σ).acc x s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .loop m ns => fun s => LoopP x t m ns s
    | .pis m ns cur n => fun s => PisP x t m ns cur n s
    | .find m ns j => fun s => FindP x t m ns j s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((memberCountsC σ).pre x t.noMem ∗ R))
    | .loop m ns | .pis m ns _ _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ (s.regs.rdi.toBitVec ↦₆₄* x.hdr) ∗
          ((x.msA ↦₆₄* (msW x.ms ns).take (5 * m)) ∗ (s.regs.r8.toBitVec ↦₆₄* (msW x.ms ns).drop (5 * m))) ∗
          (x.rsA ↦₆₄* x.rs) ∗ (x.blkA ↦₆₄ᵣ x.bw)) ∗ R))
    | .find m ns j => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ (s.regs.rdi.toBitVec ↦₆₄* x.hdr) ∗
          ((x.msA ↦₆₄* (msW x.ms ns).take (5 * m)) ∗ (s.regs.r8.toBitVec ↦₆₄* (msW x.ms ns).drop (5 * m))) ∗
          ((x.rsA ↦₆₄* x.rs.take (6 * j)) ∗ (s.regs.rsi.toBitVec ↦₆₄* x.rs.drop (6 * j))) ∗
          (x.blkA ↦₆₄ᵣ x.bw)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop m _ => fun _ => (x.k - m) * (4 * T)
    | .pis m _ cur _ => fun _ => (x.k - m - 1) * (4 * T) + 2 * T + cur
    | .find m _ j => fun _ => (x.k - m - 1) * (4 * T) + 1 + (x.nR - j)

/-- A return of `ib_member_counts`: what the contract's outcome asks. -/
theorem mc_ret {x : MCArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : st.regs.rdi = t.regs.rdi)
    {ns : List Nat}
    (hmodel : blockMemberCounts x.nPd x.k x.nC x.names x.rsM 0 x.cvTs x.s = .ok (.ok ns, x.s))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (MCCells x t.regs.r15.toBitVec (msSetNIdx x.ms ns) ∗ R)) :
    (memberCountsC σ).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [memberCountsC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj, MachineData.noMem]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right ns (by rw [pure_sepConj_of_true hmodel]; exact SepProp.entails_refl _)

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : MCArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((memberCountsC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨hp, hok⟩, ⟨hr15, hrp, hrms, hwms, hrrs, hrblk⟩, hrS⟩ := hpre
  simp only [memberCountsC, MCCells, MachineData.noMem] at hmem ⊢
  rw [← hsaved.2.2.2.2.2] at hmem ⊢
  rw [← hp] at hmem hrp ⊢
  have hhl := hok.hdr_len
  have hk16 := hok.k_lt
  xrun hk
  xcut (.loop 0 [])
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, ?_, ?_⟩, rfl, Nat.zero_le _, rfl, ?_,
      ?_, ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64))).toNat = (lo32 x.hdr 0).toNat
      simp only [lo32, BitVec.toNat_setWidth]
      omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.bw >>> 16)))).toNat = x.nC + x.k
      have h1 : (lo32 x.hdr 0).toNat < 2 ^ 32 := BitVec.isLt _
      simp only [MCArgs.nC, MCArgs.k, lo32, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow] at h1 ⊢
      omega
    · show x.hdr.getD 6 0#64 = x.hdr.getD 6 0 + BitVec.ofNat 64 (40 * 0)
      simp
    · show RdOK (x.hdr.getD 6 0#64) (8 * (x.ms.length - 5 * 0))
      simpa using hrms
    · show WrOK (x.hdr.getD 6 0#64) (8 * (x.ms.length - 5 * 0))
      simpa using hwms
    · intro ns' h; simpa using h
  · simp only [msW_nil, Nat.mul_zero, List.take_zero, List.drop_zero, pointsToWords64_nil, SepProp.emp_sepConj]
    xsep hm
  · show (x.k - 0) * (4 * T) < 2 ^ 64
    simp only [T]; omega

set_option maxHeartbeats 2000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : MCArgs σ) (R : SepProp) (ra : Int64) (t : MachineData)
    (mi : Nat) (ns : List Nat) :
    (cuts x R ra t).Region ((memberCountsC σ).Outcome 0 x R ra t) (.loop mi ns) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, hr10, hmk, hnsl, hr8, hr8r,
    hr8w, hinv⟩ := hpre
  have hmsl := hok.ms_len
  have hk16 := hok.k_lt
  have hdl : ((msW x.ms ns).drop (5 * mi)).length = x.ms.length - 5 * mi := by
    rw [List.length_drop, msW_length]
  xrun hk
  ·
    have hlt : s.regs.r10.toBitVec.ult s.regs.r9.toBitVec = true := by assumption
    have hmlt : mi < x.k := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.lt_def, hr10, hr9] at hlt; exact hlt
    have hmi : mi < x.cvTs.length := by rw [hok.cvTs_len]; exact hmlt
    obtain ⟨hty, hview⟩ := hok.types mi hmi
    xrun hk
    xcut (.pis mi ns (hT x mi) 0)
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, hr10, hmk, hnsl, hr8, hr8r,
        hr8w, hinv⟩, hmlt, ?_, rfl, ?_, Nat.le_of_eq (Nat.zero_add _), by rw [Nat.zero_add], rfl⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32
          ((List.drop (5 * mi) (msW x.ms ns)).getD 0 0#64 >>> 32))).toNat = (hi32 x.ms (5 * mi)).toNat
        rw [getD_drop', Nat.add_zero, msW_getD_other (by omega)]
        simp only [hi32, BitVec.toNat_setWidth]
        omega
      · show ((IndCtx.store x.s).viewE? (hi32 x.ms (5 * mi)).toNat).isSome
        rw [hty]; exact hview
    · xsep hm
    · show (x.k - mi - 1) * (4 * T) + 2 * T + (hi32 x.ms (5 * mi)).toNat < (x.k - mi) * (4 * T)
      have := (hi32 x.ms (5 * mi)).isLt
      simp only [T] at this ⊢
      have e : (x.k - mi) * (4 * 2 ^ 34) = (x.k - mi - 1) * (4 * 2 ^ 34) + 4 * 2 ^ 34 := by
        rw [show x.k - mi = (x.k - mi - 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      omega
  ·
    have hge : s.regs.r10.toBitVec.ult s.regs.r9.toBitVec = false := by assumption
    have hmk' : mi = x.k := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.lt_def, hr10, hr9] at hge; omega
    subst hmk'
    xend
    rw [hr8, show 40 * x.k = 8 * (5 * x.k) by omega,
      words_join _ _ _ (by rw [msW_length]; omega), msW_full (by omega)] at hm
    rw [hp, hsaved.2.2.2.2.2, hsp] at hm
    refine mc_ret (ns := ns) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hdi ?_ ?_
    · have hd : x.cvTs.drop x.k = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hok.cvTs_len)
      have := hinv [] (by rw [hd, blockMemberCounts.eq_1]; rfl)
      simpa using this
    · simp only [MCCells]; xsep hm

omit [XHost] in
/-- The tag byte of a 32-bit unit. -/
theorem tag_byte32 (w : BitVec 32) : (BitVec.setWidth 8 w).toNat = w.toNat % 256 := by
  simp [BitVec.toNat_setWidth]

omit [XHost] in
/-- A node of the arena (second form): its tag byte (the low byte of unit `h`), its fields, its place. -/
theorem node_facts {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) :
    (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK2 us h (.e v) ∧
      1 ≤ h ∧ h + 3 ≤ us.length ∧ us.length ≤ 2 ^ 32 := by
  have hsp := ConLecheX86.F2.Prove.F11.viewE_span hwf har hv
  have h3 := ConLecheX86.Prove.F11.Blk.MC.words_e_ge v
  have hu := Node.words_le_units (Node.e v)
  have hcap := hwf.toWF.cap_le
  have hlen := har.len
  have hsp2 := hsp.2
  simp only [Handle] at *
  refine ⟨ConLecheX86.F2.Prove.F11.viewE_tag har hv, ConLecheX86.F2.Prove.F11.viewE_fields har hv, hsp.1,
    by omega, by omega⟩

theorem giveup_out {x : MCArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (memberCountsC σ).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

set_option maxHeartbeats 4000000 in
theorem r_pis {k : Nat} (hk : XInfixAt code k) (x : MCArgs σ) (R : SepProp) (ra : Int64) (t : MachineData)
    (mi : Nat) (ns : List Nat) (cur n : Nat) :
    (cuts x R ra t).Region ((memberCountsC σ).Outcome 0 x R ra t) (.pis mi ns cur n) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, hr10, hmk, hnsl, hr8, hr8r,
    hr8w, hinv⟩, hmlt, hax, hcx, hlive, hnc, hlen, hres⟩ := hpre
  have hmsl := hok.ms_len
  have hk16 := hok.k_lt
  have hdl : ((msW x.ms ns).drop (5 * mi)).length = x.ms.length - 5 * mi := by
    rw [List.length_drop, msW_length]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h1, h3, h32⟩ := node_facts hok.wf hok.arena hv
  have hax' : s.regs.rax.toBitVec.toNat < x.img.us.length := by omega
  have hax2 : s.regs.rax.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hhl := hok.hdr_len
  have hT32 : hT x mi < 2 ^ 32 := (hi32 x.ms (5 * mi)).isLt
  xrun hk
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 7#8 := by assumption
    rw [hax] at hb
    have h7 : ConLecheX86.Prove.Store.tagOf (.e v) = 7 := by
      rw [← htag]; have := congrArg BitVec.toNat hb; rw [tag_byte32] at this; exact this
    obtain ⟨ty, b, rfl⟩ := (tag_pi_iff v).mp h7
    have hw2 : x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 b := hfl.2
    obtain ⟨hlb, hb3, hty⟩ := pi_body hok.wf.toWF hv
    simp only [Handle] at hb3 hty
    xcut (.pis mi ns b (n + 1))
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, hr10, hmk, hnsl, hr8, hr8r,
        hr8w, hinv⟩, hmlt, ?_, ?_, hlb, by omega, ?_, ?_⟩
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [hax, hw2, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · show (s.regs.rcx.toBitVec + 1#64).toNat = n + 1
        rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hlen, piBindP_pi hv (lt3 hb3)]; simp only [List.length_cons]; omega
      · rw [hres, piBindP_pi hv (lt3 hb3)]
    · xsep hm
    · show (x.k - mi - 1) * (4 * T) + 2 * T + b < (x.k - mi - 1) * (4 * T) + 2 * T + cur
      omega
  ·
    xend
    exact giveup_out ConLecheX86.Prove.Exit.GiveUp.reject hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (by xanyR hm)
  ·
    have hn7 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 7#8) = false := by
      assumption
    have hn3 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 3#8) = false := by
      assumption
    rw [hax] at hn7 hn3
    have hna : ∀ ty b, v ≠ .forallE ty b := by
      rintro ty b rfl
      have h8 : BitVec.setWidth 8 (x.img.us.getD cur 0#32) = 7#8 := by
        apply BitVec.eq_of_toNat_eq; rw [tag_byte32]; exact htag
      rw [h8] at hn7; exact absurd hn7 (by decide)
    have hns : ∀ u, v ≠ .sort u := by
      rintro u rfl
      have h8 : BitVec.setWidth 8 (x.img.us.getD cur 0#32) = 3#8 := by
        apply BitVec.eq_of_toNat_eq; rw [tag_byte32]; exact htag
      rw [h8] at hn3; exact absurd hn3 (by decide)
    rw [piBindP_other hv hna] at hres
    xcut (.find mi ns 0)
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, hr10, hmk, hnsl, hr8, hr8r,
        hr8w, hinv⟩, hmlt, ⟨v, by rw [hres]; exact hv, hns⟩, ?_, ?_, Nat.zero_le _, ?_,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · show x.hdr.getD 8 0#64 = x.rsA + BitVec.ofNat 64 (48 * 0)
        simp
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64))).toNat = x.nR - 0
        simp only [MCArgs.nR, lo32, BitVec.toNat_setWidth]; omega
      · show RdOK (x.hdr.getD 8 0#64) (8 * (x.rs.length - 6 * 0))
        simpa using hrrs
    · simp only [Nat.mul_zero, List.take_zero, List.drop_zero, pointsToWords64_nil, SepProp.emp_sepConj]
      xsep hm
    · show (x.k - mi - 1) * (4 * T) + 1 + (x.nR - 0) < (x.k - mi - 1) * (4 * T) + 2 * T + cur
      have := hok.nR_lt
      simp only [T]; omega
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 3#8 := by assumption
    have hnb : s.regs.rcx.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32))) = false := by assumption
    rw [hax] at hb
    have h3' : ConLecheX86.Prove.Store.tagOf (.e v) = 3 := by
      rw [← htag]; have := congrArg BitVec.toNat hb; rw [tag_byte32] at this; exact this
    obtain ⟨u, rfl⟩ := (tag_sort_iff v).mp h3'
    have hpo := piBindP_other hv (by intro _ _ h; cases h)
    rw [hpo] at hlen hres
    simp only [List.length_nil, Nat.add_zero] at hlen
    have hnpd : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32))).toNat = x.nPd := by
      simp only [MCArgs.nPd, hi32, BitVec.toNat_setWidth]; omega
    have hle : x.nPd ≤ n := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.lt_def, hcx, hnpd] at hnb; omega
    have hmi : mi < x.cvTs.length := by rw [hok.cvTs_len]; exact hmlt
    obtain ⟨hty, hview⟩ := hok.types mi hmi
    have hcvt32 : x.cvTs[mi].type < 2 ^ 32 := by rw [← hty]; exact hT32
    have hres' : (IndCtx.store x.s).viewE? (piBindP (IndCtx.store x.s) x.cvTs[mi].type).2 = some (.sort u) := by
      rw [← hty]; show (IndCtx.store x.s).viewE? (piBindP (IndCtx.store x.s) (hT x mi)).2 = _; rw [hres]; exact hv
    have hbsn : (piBindP (IndCtx.store x.s) x.cvTs[mi].type).1.length = n := by rw [← hty]; exact hlen
    obtain ⟨q, hq⟩ := findM_ok (fun q => (do pure ((← recTargetOf x.names q.2.1 q.1.type) == mi) : AM σ Bool))
      x.s x.rsM (by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        exact ⟨_, tgt_test (hok.recs j hj).2.2⟩)
    have hinv' := bmc_step hmi hinv hq
      (bc_sort (k := x.k) (nC := x.nC) (nR := x.rsM.length) (r := q.map fun q => (q.2.1, q.2.2.1)) hok.wf.toWF
        hview hcvt32 hres' (by rw [hbsn]; exact hle))
    simp only [hbsn] at hinv'
    have hsub : (s.regs.rcx.toBitVec -
        BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32))).toNat = n - x.nPd := by
      rw [BitVec.toNat_sub, hcx, hnpd]; omega
    have hW := putW_hi ((List.drop (5 * mi) (msW x.ms ns)).getD 1 0#64)
      (BitVec.setWidth 32 (s.regs.rcx.toBitVec -
        BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32)))) (n - x.nPd)
      (by rw [BitVec.toNat_setWidth, hsub])
    xcut (.loop (mi + 1) (ns ++ [n - x.nPd]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, ?_, by omega,
        by simp [hnsl], ?_, ?_, ?_, hinv'⟩
      · show (s.regs.r10.toBitVec + 1#64).toNat = mi + 1
        rw [BitVec.toNat_add, hr10]; simp only [BitVec.toNat_ofNat]; omega
      · show s.regs.r8.toBitVec + 40#64 = x.msA + BitVec.ofNat 64 (40 * (mi + 1))
        rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show RdOK (s.regs.r8.toBitVec + BitVec.ofNat 64 40) (8 * (x.ms.length - 5 * (mi + 1)))
        exact hr8r.sub 40 _ (by omega)
      · show WrOK (s.regs.r8.toBitVec + BitVec.ofNat 64 40) (8 * (x.ms.length - 5 * (mi + 1)))
        exact hr8w.sub 40 _ (by omega)
    · rw [hW, getD_drop'] at hm
      have e := ms_step x.msA (msW x.ms ns) mi (by rw [msW_length]; omega)
        (setHi32 ((msW x.ms ns).getD (5 * mi + 1) 0#64) (n - x.nPd))
      have hs := msW_snoc (ms := x.ms) (ns := ns) (by omega) (n - x.nPd)
      rw [hnsl] at hs
      rw [hs, ← hr8] at e
      rw [← e]
      xsep hm
    · show (x.k - (mi + 1)) * (4 * T) < (x.k - mi - 1) * (4 * T) + 2 * T + cur
      rw [show x.k - (mi + 1) = x.k - mi - 1 by omega]; simp only [T]; omega

omit [XHost] in
/-- **The recursor arm of the model at member `m`**: the search finds recursor `j` (the first whose target is `m`),
`blockCounts` takes its counts, so the invariant moves on with the value `mI - rP`. -/
theorem find_model {x : MCArgs σ} (hok : MCOK x) {mi j : Nat} {ns : List Nat} (hmlt : mi < x.k)
    (hinv : InvM x mi ns) {w : NodeE}
    (hw : (IndCtx.store x.s).viewE? (piBindP (IndCtx.store x.s) (hT x mi)).snd = some w)
    (hws : ∀ u, w ≠ .sort u) (hjR : j < x.rsM.length)
    (hnot : ∀ i, i < j → (lo32 x.rs (6 * i + 2)).toNat ≠ mi) (htg : (lo32 x.rs (6 * j + 2)).toNat = mi)
    (h1 : x.nC + x.k ≤ x.rsM[j].2.2.1) (h2 : x.rsM[j].2.2.1 ≤ x.rsM[j].2.1)
    (h3 : x.rsM[j].2.2.1 - (x.nC + x.k) = x.nPd ∨ (x.k < x.nR ∧ x.nPd + x.nR + x.nC ≤ x.rsM[j].2.2.1)) :
    InvM x (mi + 1) (ns ++ [x.rsM[j].2.1 - x.rsM[j].2.2.1]) := by
  have hmi : mi < x.cvTs.length := by rw [hok.cvTs_len]; exact hmlt
  obtain ⟨hty, hview⟩ := hok.types mi hmi
  have hT32 : hT x mi < 2 ^ 32 := (hi32 x.ms (5 * mi)).isLt
  have hcvt32 : x.cvTs[mi].type < 2 ^ 32 := by rw [← hty]; exact hT32
  have hres' : (IndCtx.store x.s).viewE? (piBindP (IndCtx.store x.s) x.cvTs[mi].type).2 = some w := by
    rw [← hty]; exact hw
  have hk16 := hok.k_lt
  have hnR16 := hok.nR_lt
  have hnpdlt : x.nPd < 2 ^ 32 := (hi32 x.hdr 1).isLt
  have hnC : x.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hq := findM_first (fun q => (do pure ((← recTargetOf x.names q.2.1 q.1.type) == mi) : AM σ Bool))
    x.s x.rsM j hjR (fun i hi => (tgt_test (hok.recs i (by omega)).2.2).trans
      (by rw [show ((lo32 x.rs (6 * i + 2)).toNat == mi) = false by simpa using hnot i hi]))
    ((tgt_test (hok.recs j hjR).2.2).trans
      (by rw [show ((lo32 x.rs (6 * j + 2)).toNat == mi) = true by simpa using htg]))
  have hbc := bc_rec (k := x.k) (nC := x.nC) (nPd := x.nPd) (nR := x.rsM.length) hok.wf.toWF hview hcvt32 hres'
    hws (by omega) (by rw [hok.rsM_len]; omega) h1 h2 (by rw [hok.rsM_len]; exact h3)
  exact bmc_step hmi hinv hq hbc

set_option maxHeartbeats 4000000 in
theorem r_find {k : Nat} (hk : XInfixAt code k) (x : MCArgs σ) (R : SepProp) (ra : Int64) (t : MachineData)
    (mi : Nat) (ns : List Nat) (j : Nat) :
    (cuts x R ra t).Region ((memberCountsC σ).Outcome 0 x R ra t) (.find mi ns j) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, hr10, hmk, hnsl, hr8, hr8r,
    hr8w, hinv⟩, hmlt, ⟨w, hw, hws⟩, hrsi, hrdx, hjn, hrsr, hnot⟩ := hpre
  have hmsl := hok.ms_len
  have hk16 := hok.k_lt
  have hnR16 := hok.nR_lt
  have hrsl := hok.rs_len
  have hdl : ((msW x.ms ns).drop (5 * mi)).length = x.ms.length - 5 * mi := by
    rw [List.length_drop, msW_length]
  have hdrs : (x.rs.drop (6 * j)).length = x.rs.length - 6 * j := List.length_drop
  have hhl := hok.hdr_len
  by_cases hjn' : x.nR ≤ j
  ·
    have hz : s.regs.rdx.toBitVec = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [hrdx]; simp only [BitVec.toNat_ofNat]; omega)
    xrun hk
    all_goals first
      | xrej
      | (rename_i hb; rw [hz] at hb; exact absurd hb (by decide))
  have hjl : j < x.nR := by omega
  have hj6 : 6 * j + 6 ≤ x.rs.length := by omega
  have hjR : j < x.rsM.length := by rw [hok.rsM_len]; exact hjl
  have hrc := hok.recs j hjR
  have hrP : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32))).toNat =
      x.rsM[j].2.2.1 := by
    rw [← hrc.2.1, getD_drop']; simp only [hi32, BitVec.toNat_setWidth]; omega
  have hmI : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64))).toNat =
      x.rsM[j].2.1 := by
    rw [← hrc.1, getD_drop']; simp only [lo32, BitVec.toNat_setWidth]; omega
  have hmIlt : x.rsM[j].2.1 < 2 ^ 32 := by rw [← hrc.1]; exact BitVec.isLt _
  have hrPlt : x.rsM[j].2.2.1 < 2 ^ 32 := by rw [← hrc.2.1]; exact BitVec.isLt _
  have hnpd : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32))).toNat = x.nPd := by
    simp only [MCArgs.nPd, hi32, BitVec.toNat_setWidth]; omega
  have hnr : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64))).toNat = x.nR := by
    simp only [MCArgs.nR, lo32, BitVec.toNat_setWidth]; omega
  have hnpdlt : x.nPd < 2 ^ 32 := (hi32 x.hdr 1).isLt
  xrun hk
  all_goals try xrej
  ·
    have hb : (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 2 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    xcut (.find mi ns (j + 1))
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hp, hok, hr15, hrp, hrrs, hrS, hr9, hr11⟩, hr10, hmk, hnsl, hr8, hr8r,
        hr8w, hinv⟩, hmlt, ⟨w, hw, hws⟩, ?_, ?_, by omega, ?_, ?_⟩
      · show s.regs.rsi.toBitVec + 48#64 = x.rsA + BitVec.ofNat 64 (48 * (j + 1))
        rw [hrsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show (s.regs.rdx.toBitVec - 1#64).toNat = x.nR - (j + 1)
        rw [BitVec.toNat_sub, hrdx]; simp only [BitVec.toNat_ofNat]; omega
      · show RdOK (s.regs.rsi.toBitVec + BitVec.ofNat 64 48) (8 * (x.rs.length - 6 * (j + 1)))
        exact hrsr.sub 48 _ (by omega)
      · intro i hi
        by_cases hij : i < j
        · exact hnot i hij
        · rw [show i = j by omega]
          intro he
          have heq : BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 2 0#64) =
              BitVec.setWidth 32 s.regs.r10.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [getD_drop']
            simp only [BitVec.toNat_setWidth]
            simp only [lo32, BitVec.toNat_setWidth] at he
            omega
          rw [heq] at hb
          simp at hb
    · have e := rs_step' x.rsA x.rs j hj6
      rw [← hrsi] at e
      rw [e] at hm
      xsep hm
    · show (x.k - mi - 1) * (4 * T) + 1 + (x.nR - (j + 1)) < (x.k - mi - 1) * (4 * T) + 1 + (x.nR - j)
      omega
  ·
    have he : BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32)) -
        s.regs.r11.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32)) := by
      assumption
    have hc1 : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32))).ult
        s.regs.r11.toBitVec = false := by assumption
    have h1 : x.nC + x.k ≤ x.rsM[j].2.2.1 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hrP, hr11] at hc1; omega
    have h3 : x.rsM[j].2.2.1 - (x.nC + x.k) = x.nPd ∨ (x.k < x.nR ∧ x.nPd + x.nR + x.nC ≤ x.rsM[j].2.2.1) := by
      left; have := congrArg BitVec.toNat he; rw [BitVec.toNat_sub, hrP, hr11, hnpd] at this; omega
    xfound
  ·
    have hkk : s.regs.r9.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64))) = true := by
      assumption
    have hja : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32))).ult
        (s.regs.r11.toBitVec + (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 32))) - s.regs.r9.toBitVec) = false := by
      assumption
    have hc1 : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * j) x.rs).getD 1 0#64 >>> 32))).ult
        s.regs.r11.toBitVec = false := by assumption
    have h1 : x.nC + x.k ≤ x.rsM[j].2.2.1 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hrP, hr11] at hc1; omega
    have h3 : x.rsM[j].2.2.1 - (x.nC + x.k) = x.nPd ∨ (x.k < x.nR ∧ x.nPd + x.nR + x.nC ≤ x.rsM[j].2.2.1) := by
      right
      simp only [BitVec.ult, decide_eq_true_eq, hr9, hnr] at hkk
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, BitVec.toNat_add, hrP, hr11, hnr, hnpd,
        hr9] at hja
      omega
    xfound

end ConLecheX86.F2.Prove.F11.Blk.MC

namespace ConLecheX86.F2.Prove.F11.Blk.MC

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

variable {σ : Type} [IndCtx σ] [XHost]

/-- **`ib_member_counts` meets `memberCountsC σ`**, for the blocks `code` placed anywhere in the program. -/
theorem meets_code {k : Nat} (hk : XInfixAt code k) :
    (memberCountsC σ).Meets 0 (Kraken.Labels.label! "ib_member_counts") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .loop m ns => r_loop hk x R ra t m ns
      | .pis m ns cur n => r_pis hk x R ra t m ns cur n
      | .find m ns j => r_find hk x R ra t m ns j)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F11.Blk.MC

namespace ConLecheX86.F2.Prove.F11.Blk

variable {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ] [X86WP.XHost]

theorem ib_member_counts_meets {k : Nat}
    (hk : X86WP.XInfixAt ConLecheX86.Text.F2.fn.ib_member_counts k) :
    (ConLecheX86.F2.Prove.F11.Blk.memberCountsC σ).Meets 0 (Kraken.Labels.label! "ib_member_counts") :=
  MC.meets_code (MC.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.Blk
