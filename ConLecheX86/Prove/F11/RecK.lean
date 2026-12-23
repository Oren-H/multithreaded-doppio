import ConLecheX86.Prove.F11.Records
import ConLecheX86Text.F11G4_1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F11.RecK

open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind

def rk0 : Program := ⸨prog|
ib_rec_k_expected:
  cmpl $4294967295, 16(%rsi)
  je ib_rec_k_expected__no
  cmpl $1, 56(%rsi)
  jne ib_rec_k_expected__no
  movq 32(%rsi), %rax
  cmpl $0, 8(%rax)
  jne ib_rec_k_expected__no
  subq $8, %rsp
  xorl %esi, %esi
  callq ib_flags_at
  addq $8, %rsp
  andl $1024, %eax
  je ib_rec_k_expected__no
  movl $1, %eax
  retq⸩

def rk1 : Program := ⸨prog|
ib_rec_k_expected__no:
  xorl %eax, %eax
  retq⸩

def nb0 : Program := ⸨prog|
ib_block_nested_bit:
  movl $1, %eax
  testl %esi, %esi
  je ib_block_nested_bit__ret
  movl 0(%rdi), %r8d
  movl 8(%rdi), %edx
  movq 64(%rdi), %rcx⸩

def nb1 : Program := ⸨prog|
ib_block_nested_bit__loop:
  testq %rdx, %rdx
  je ib_block_nested_bit__no
  cmpl %r8d, 16(%rcx)
  jae ib_block_nested_bit__ret
  addq $48, %rcx
  subq $1, %rdx
  jmp ib_block_nested_bit__loop⸩

def nb2 : Program := ⸨prog|
ib_block_nested_bit__no:
  xorl %eax, %eax⸩

def nb3 : Program := ⸨prog|
ib_block_nested_bit__ret:
  retq⸩

def nbCode : Program := nb0 ++ nb1 ++ nb2 ++ nb3

def rkCode : Program := rk0 ++ rk1

/-- The file's text: `ib_rec_k_expected`'s blocks, then `ib_block_nested_bit`'s. -/
def code : Program := rk0 ++ rk1 ++ nb0 ++ nb1 ++ nb2 ++ nb3

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4_1.fn.ib_rec_k_expected := by rfl

theorem code_split : code = rkCode ++ nbCode := by
  simp only [code, rkCode, nbCode, List.append_assoc]

/-! ## The contract of `ib_block_nested_bit` -/

/-- The ghost values: the block, the field kinds the caller's bit stands for, the SHAPE's address and words, the
RS array's words (at `SH_RECS`). -/
structure NbArgs where
  p : BlockShape
  kinds : List (List (List NestFieldKind))
  a : BitVec 64
  hdr : List (BitVec 64)
  rs : List (BitVec 64)

variable [XHost]

def nbC : Contract NbArgs where
  pre x _ := (x.a ↦₆₄ᵣ* x.hdr) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs)
  args x t := t.regs.rdi.toBitVec = x.a ∧
    (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat = (nestKindsFlat x.kinds).toNat ∧
    x.hdr.length = shWords ∧ ShK x.p x.hdr ∧ ShNR x.p x.hdr ∧ RsTgt x.p x.rs
  post x _ _ := (x.a ↦₆₄ᵣ* x.hdr) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs)
  res x _ s := s.regs.rax.toBitVec.toNat = (blockNestedBit x.p x.kinds).toNat
  acc x _ := RdOK x.a (8 * x.hdr.length) ∧ RdOK (shRecs x.hdr) (8 * x.rs.length)

inductive Cut | entry | loop

abbrev jOf (x : NbArgs) (s : MachineData) : Nat := x.p.recs.length - s.regs.rdx.toBitVec.toNat

def LoopRegs (x : NbArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rax.toBitVec.toNat = 1 ∧ s.regs.r8.toBitVec.toNat = x.p.k ∧ x.p.k < 2 ^ 32 ∧
    s.regs.rdx.toBitVec.toNat ≤ x.p.recs.length ∧
    s.regs.rcx.toBitVec = shRecs x.hdr + BitVec.ofNat 64 (48 * jOf x s) ∧
    nestKindsFlat x.kinds = true ∧ x.hdr.length = shWords ∧ RsTgt x.p x.rs ∧
    (∀ i (hi : i < x.p.recs.length), i < jOf x s → (x.p.recs[i]).tgt < x.p.k) ∧
    RdOK x.a (8 * x.hdr.length) ∧ RdOK (shRecs x.hdr) (8 * x.rs.length) ∧
    RdOK s.regs.rsp.toBitVec 8

def cuts (x : NbArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_block_nested_bit" | .loop => "ib_block_nested_bit__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        nbC.args x s ∧ nbC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (nbC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.a ↦₆₄ᵣ* x.hdr) ∗ ((shRecs x.hdr ↦₆₄ᵣ* x.rs.take (6 * jOf x s)) ∗
          (s.regs.rcx.toBitVec ↦₆₄ᵣ* x.rs.drop (6 * jOf x s)))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.rdx.toBitVec.toNat

omit [XHost] in
theorem nb_true {p : BlockShape} {kinds : List (List (List NestFieldKind))} (hflat : nestKindsFlat kinds = true)
    {j : Nat} (hj : j < p.recs.length) (hge : ¬ (p.recs[j]).tgt < p.k) : blockNestedBit p kinds = true := by
  unfold blockNestedBit
  simp only [hflat, ↓reduceIte, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact ⟨_, List.getElem_mem hj, hge⟩

omit [XHost] in
theorem nb_false {p : BlockShape} {kinds : List (List (List NestFieldKind))} (hflat : nestKindsFlat kinds = true)
    (hall : ∀ i (hi : i < p.recs.length), (p.recs[i]).tgt < p.k) : blockNestedBit p kinds = false := by
  unfold blockNestedBit
  simp only [hflat, ↓reduceIte, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false,
    decide_eq_true_eq]
  intro rc hrc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrc
  simpa using hall i hi

/-- A return of `ib_block_nested_bit`: what the contract's outcome asks. -/
theorem nb_ret {x : NbArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = (blockNestedBit x.p x.kinds).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((x.a ↦₆₄ᵣ* x.hdr) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs)) ∗ R)) :
    nbC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [nbC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_loop {k : Nat} (hk : XInfixAt nbCode k) (x : NbArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (nbC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hax, hr8, hk32, hdxle, hcx, hflat, hhl, ⟨hrsl, htgt⟩, hdone, hra, hrr, hrS⟩ := hpre
  have hj6 : 6 * jOf x s ≤ x.rs.length := by simp only [jOf]; omega
  have hrc : RdOK s.regs.rcx.toBitVec (8 * (x.rs.drop (6 * jOf x s)).length) := by
    rw [hcx, List.length_drop]; exact hrr.sub _ _ (by omega)
  have hlen2 : 0 < s.regs.rdx.toBitVec.toNat → 2 < (x.rs.drop (6 * jOf x s)).length := by
    intro h; simp only [List.length_drop, jOf]; omega
  xrun hk
  ·
    have hne : (s.regs.rdx.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rdx.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rdx.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have h2 := hlen2 hpos
    have hjlt : jOf x s < x.p.recs.length := by simp only [jOf]; omega
    have hval : (BitVec.setWidth 32 ((List.drop (6 * jOf x s) x.rs).getD 2 0#64 >>> 0)).toNat =
        (x.p.recs[jOf x s]).tgt := by
      rw [BitVec.ushiftRight_zero, getD_drop']; exact htgt _ hjlt
    have hr8' : (BitVec.setWidth 32 s.regs.r8.toBitVec).toNat = x.p.k := by
      rw [BitVec.toNat_setWidth, hr8, Nat.mod_eq_of_lt hk32]
    xrun hk
    ·
      have hlt : (BitVec.setWidth 32 ((List.drop (6 * jOf x s) x.rs).getD 2 0#64 >>> 0)).ult
          (BitVec.setWidth 32 s.regs.r8.toBitVec) = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, hval, hr8'] at hlt
      have hdx1 : (s.regs.rdx.toBitVec - 1#64).toNat = s.regs.rdx.toBitVec.toNat - 1 := by
        have := s.regs.rdx.toBitVec.isLt
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      have hjs : x.p.recs.length - (s.regs.rdx.toBitVec.toNat - 1) = jOf x s + 1 := by simp only [jOf]; omega
      have h6 : 6 * jOf x s + 6 ≤ x.rs.length := by omega
      xcut .loop
      · simp only [LoopRegs, jOf, hdx1, hjs]
        refine ⟨hsp, hsaved, hdf, hkept, hax, hr8, hk32, by omega, ?_, hflat, hhl, ⟨hrsl, htgt⟩, ?_, hra, hrr, hrS⟩
        · rw [hcx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · intro i hi hij
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | h
          · exact hdone i hi h
          · subst h; exact hlt
      · simp only [jOf, hdx1, hjs]
        rw [hcx, ← rs_step _ _ _ h6]
        rw [hcx] at hm
        exact hm
      · rw [hdx1]; omega
    ·
      have hge : (BitVec.setWidth 32 ((List.drop (6 * jOf x s) x.rs).getD 2 0#64 >>> 0)).ult
          (BitVec.setWidth 32 s.regs.r8.toBitVec) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, hval, hr8'] at hge
      xend
      rw [hcx, rs_join _ _ _ hj6] at hm
      rw [hsp] at hm
      refine nb_ret (by rw [hsp]) hdf hsaved hkept ?_ hm
      rw [nb_true hflat hjlt hge]; exact hax
  ·
    have hz : s.regs.rdx.toBitVec = 0#64 := by assumption
    have hj : jOf x s = x.p.recs.length := by simp only [jOf, hz, BitVec.toNat_zero]; omega
    xend
    rw [hcx, rs_join _ _ _ hj6] at hm
    rw [hsp] at hm
    refine nb_ret (by rw [hsp]) hdf hsaved hkept ?_ hm
    rw [nb_false hflat (fun i hi => hdone i hi (by omega))]; rfl

theorem r_entry {k : Nat} (hk : XInfixAt nbCode k) (x : NbArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (nbC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hhl, hK, hNR, hrs⟩, ⟨hra, hrr⟩, hrS⟩ := hpre
  simp only [nbC] at hmem ⊢
  rw [← hdi] at hmem hra ⊢
  have hhl8 : 8 < x.hdr.length := by rw [hhl]; decide
  have hk32 : x.p.k < 2 ^ 32 := by rw [← hK]; exact BitVec.isLt _
  have hnr32 : x.p.recs.length < 2 ^ 32 := by rw [← hNR]; exact BitVec.isLt _
  xrun hk
  ·
    have hne : (BitVec.setWidth 32 s.regs.rsi.toBitVec == 0#32) = false := by assumption
    have hflat : nestKindsFlat x.kinds = true := by
      cases hfl : nestKindsFlat x.kinds
      · rw [hfl] at hsi
        exact absurd (BitVec.eq_of_toNat_eq (by simpa using hsi)) (beq_eq_false_iff_ne.1 hne)
      · rfl
    have hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0))).toNat = x.p.k := by
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hK
    have hdx : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 1 0#64 >>> 0))).toNat = x.p.recs.length := by
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hNR
    xcut .loop
    · unfold LoopRegs
      refine ⟨hsp, hsaved, hdf, hkept, rfl, hr8, hk32, by rw [hdx]; exact Nat.le_refl _, ?_, hflat, hhl, hrs, ?_,
        by rw [← hdi]; exact hra, hrr, hrS⟩
      · simp only [jOf, hdx, Nat.sub_self, Nat.mul_zero, shRecs]; simp
      · intro i _ h; simp only [jOf, hdx, Nat.sub_self] at h; exact absurd h (Nat.not_lt_zero _)
    · simp only [jOf, hdx, Nat.sub_self, Nat.mul_zero, List.take_zero, List.drop_zero, pointsToWords64RO_nil,
        SepProp.emp_sepConj]
      rw [hdi] at hm
      exact hm
    · exact BitVec.isLt _
  ·
    have hz : BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32 := by assumption
    have hflat : nestKindsFlat x.kinds = false := by
      rw [hz] at hsi; cases hfl : nestKindsFlat x.kinds
      · rfl
      · rw [hfl] at hsi; exact absurd hsi (by decide)
    xend
    rw [hdi, hsp] at hm
    refine nb_ret (by rw [hsp]) hdf hsaved hkept ?_ hm
    simp only [blockNestedBit, hflat]; rfl

/-- **`ib_block_nested_bit` meets its contract** on every host that holds the file's code, at every placement `k`. -/
theorem nb_meets_code {k : Nat} (hk : XInfixAt nbCode k) :
    nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.F11.RecK

namespace ConLecheX86.Prove.F11.RecK
variable [XHost]

/-- **`ib_block_nested_bit` meets `nbC`**, at its place in the reader's reading of the pinned file. -/
theorem ib_block_nested_bit_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11G4_1.fn.ib_rec_k_expected k) :
    nbC.Meets 0 (Kraken.Labels.label! "ib_block_nested_bit") :=
  nb_meets_code (XInfixAt.append_right (a := rkCode) (code_split ▸ code_eq_text ▸ hk))

end ConLecheX86.Prove.F11.RecK
