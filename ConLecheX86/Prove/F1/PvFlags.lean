import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend ConLecheX86.Model.Parse

namespace ConLecheX86.Prove.F1.PvFlags

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pv_flags:
  testq %rsi, %rsi
  jz pv_flags__ret
  movq (%rdi), %rcx
  andl $63488, %ecx⸩

def b1 : Program := ⸨prog|
pv_flags__loop:
  testq %rsi, %rsi
  jz pv_flags__end
  movq (%rdi), %rax
  andl $63488, %eax
  cmpl %ecx, %eax
  jnz cl_reject
  addq $160, %rdi
  subq $1, %rsi
  jmp pv_flags__loop⸩

def b2 : Program := ⸨prog|
pv_flags__end:
  testl %ecx, %ecx
  jz pv_flags__ret
  cmpl $63488, %ecx
  jnz cl_reject⸩

def b3 : Program := ⸨prog|
pv_flags__ret:
  ret⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_flags := by rfl

/-- The ghost values of a call: INDBUF (base, words), the word offset of the first TYPE block, the type records. -/
structure Args where
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  tys : List IndTypeRec

def ArgsOK (x : Args) (rdi rsi : BitVec 64) : Prop :=
  rdi = x.ib + BitVec.ofNat 64 (8 * x.o) ∧ rsi = BitVec.ofNat 64 x.tys.length ∧
  x.o + 20 * x.tys.length ≤ x.IW.length ∧ 8 * x.IW.length < 2 ^ 64 ∧
  ∀ i (hi : i < x.tys.length), wn x.IW (x.o + 20 * i) &&& 63488 = flagsMask x.tys[i]

variable [XHost]

def pvFlagsC : Contract Args where
  pre x _ := x.ib ↦₆₄* x.IW
  args x t := ArgsOK x t.regs.rdi.toBitVec t.regs.rsi.toBitVec
  acc x _ := X86WP.RdOK x.ib (8 * x.IW.length)
  post x _ _ := x.ib ↦₆₄* x.IW
  res x _ _ := flagsBad x.tys = false
  ends _ t a s := GiveUpAt t a s

inductive Cut | entry | loop | fend

omit [XHost] in
theorem and_mask_lt (a : Nat) : a &&& 63488 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

omit [XHost] in
/-- The low half of a word, masked: the word's bits 11..15, as a number. -/
theorem mask32n (w : BitVec 64) : (BitVec.setWidth 32 w &&& 63488#32).toNat = w.toNat &&& 63488 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have h1 : (63488#32).toNat = 63488 % 2 ^ 32 := rfl
  rw [h1, ← Nat.and_mod_two_pow]
  exact Nat.mod_eq_of_lt (and_mask_lt _)

omit [XHost] in
/-- The low half of `rcx` when `rcx` holds a mask. -/
theorem low_of_mask {r : BitVec 64} {m : Nat} (h : r.toNat = m &&& 63488) :
    (BitVec.setWidth 32 r).toNat = m &&& 63488 := by
  rw [BitVec.toNat_setWidth, h]
  exact Nat.mod_eq_of_lt (and_mask_lt _)

omit [XHost] in
/-- `andl $63488` on the low half of a word: the word's bits 11..15, as a number. -/
theorem mask32 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w &&& 63488#32)).toNat = w.toNat &&& 63488 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth]
  have e : w.toNat % 2 ^ 32 &&& (63488#32).toNat = w.toNat &&& 63488 := by
    have h1 : (63488#32).toNat = 63488 % 2 ^ 32 := rfl
    rw [h1, ← Nat.and_mod_two_pow]
    exact Nat.mod_eq_of_lt (and_mask_lt _)
  rw [e]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (and_mask_lt _) (by decide))

/-- The first block's mask (the code's `ecx`). -/
def m0 (x : Args) : Nat := wn x.IW x.o &&& 63488

/-- What holds at every cut after the entry. -/
def Common (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  x.o + 20 * x.tys.length ≤ x.IW.length ∧ 8 * x.IW.length < 2 ^ 64 ∧
  (∀ i (hi : i < x.tys.length), wn x.IW (x.o + 20 * i) &&& 63488 = flagsMask x.tys[i]) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ x.tys ≠ [] ∧ s.regs.rcx.toBitVec.toNat = m0 x

/-- At the loop head: `i` types done, each with the first one's mask. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  Common x t s ∧
  ∃ i, i ≤ x.tys.length ∧ s.regs.rdi.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
    s.regs.rsi.toBitVec = BitVec.ofNat 64 (x.tys.length - i) ∧
    X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
    ∀ j (hj : j < i) (hj' : j < x.tys.length), flagsMask x.tys[j] = m0 x

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pv_flags" | .loop => "pv_flags__loop" | .fend => "pv_flags__end"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pvFlagsC.args x s ∧ pvFlagsC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
    | .fend => fun s => Common x t s ∧ ∀ j (hj : j < x.tys.length), flagsMask x.tys[j] = m0 x
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((x.ib ↦₆₄* x.IW) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .loop => fun s => s.regs.rsi.toBitVec.toNat + 1
    | .fend => fun _ => 0

/-- A return of `pv_flags`: what the contract's outcome asks, from the result and the memory. -/
theorem flags_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : flagsBad x.tys = false)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((x.ib ↦₆₄* x.IW) ∗ R)) :
    pvFlagsC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by omega) (ret_mem0 hm)⟩, hkept, hres⟩

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvFlagsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hlen, h64, hfl⟩, hacc, hrs⟩ := hpre
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.IW.length - (x.o + 20 * 0))) := by
    rw [hdi]
    exact hacc.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hn64 : x.tys.length < 2 ^ 64 := by omega
  xrun hk
  · have hnz : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
    rw [hsi] at hnz
    have hne : 0 < x.tys.length := by have := bne_zero_of (by omega) hnz; omega
    have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.ib ↦₆₄* x.IW ∗ R) (by xent)
      x.o (by omega) (addr := s.regs.rdi.toBitVec) (by rw [hdi])
    xrun hk
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hlen, h64, hfl, hrs, ?_, ?_⟩, 0, Nat.zero_le _, by simpa using hdi,
        by simpa using hsi, hrd, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · intro h; rw [h] at hne; exact absurd hne (by decide)
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.IW.getD x.o 0#64) &&& 63488#32)).toNat = m0 x
        rw [mask32]; rfl
    · exact hm
    · show s.regs.rsi.toBitVec.toNat + 1 < 2 ^ 64 + 2
      have := s.regs.rsi.toBitVec.isLt
      omega
  ·
    have hz : s.regs.rsi.toBitVec = 0#64 := by assumption
    rw [hsi] at hz
    have hin : x.tys.length = 0 := eq_zero_of (by omega) hz
    xend
    refine flags_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_
      (by rw [← hsp]; exact hm)
    exact flagsBad_false 0 (fun tt ht => absurd (List.length_pos_of_mem ht) (by omega))
      (fun h => absurd (List.length_eq_zero_iff.mp hin) h)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvFlagsC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hlen, h64, hfl, hrs, hne, hcx⟩, i, hi, hdi, hsi, hrd, hdone⟩ := hpre
  have hn64 : x.tys.length < 2 ^ 64 := by omega
  xrun hk
  ·
    have hz : s.regs.rsi.toBitVec = 0#64 := by assumption
    rw [hsi] at hz
    have hin : i = x.tys.length := by have := eq_zero_of (by omega) hz; omega
    xcut .fend
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hlen, h64, hfl, hrs, hne, hcx⟩, fun j hj => hdone j (by omega) hj⟩
    · exact hm
    · show 0 < s.regs.rsi.toBitVec.toNat + 1
      omega
  · have hnz : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
    rw [hsi] at hnz
    have hlt : i < x.tys.length := by have := bne_zero_of (by omega) hnz; omega
    have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.ib ↦₆₄* x.IW ∗ R) (by xent)
      (x.o + 20 * i) (by omega) (addr := s.regs.rdi.toBitVec) (by rw [hdi])
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨Or.inr (Or.inl rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
    ·
      have heq : BitVec.setWidth 32 (x.IW.getD (x.o + 20 * i) 0#64) &&& 63488#32 =
          BitVec.setWidth 32 s.regs.rcx.toBitVec := by assumption
      have hmi : flagsMask x.tys[i] = m0 x := by
        have e := congrArg BitVec.toNat heq
        rw [mask32n, low_of_mask (m := wn x.IW x.o) hcx] at e
        rw [← hfl i hlt]
        exact e
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hlen, h64, hfl, hrs, hne, hcx⟩, i + 1, hlt, ?_, ?_, ?_, ?_⟩
        · show s.regs.rdi.toBitVec + 160#64 = _
          rw [hdi, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, addr_add,
            show 8 * (x.o + 20 * i) + 160 = 8 * (x.o + 20 * (i + 1)) by omega]
        · show s.regs.rsi.toBitVec - 1#64 = _
          rw [hsi, sub_one_ofNat (by omega) (by omega), show x.tys.length - i - 1 = x.tys.length - (i + 1) by omega]
        · exact hrd.within (by
            rw [X86WP.bv_add_sub_cancel_left, show (160#64 : BitVec 64).toNat = 160 from rfl]; omega)
        · intro j hj hj'
          rcases Nat.lt_or_ge j i with h | h
          · exact hdone j h hj'
          · have e : j = i := by omega
            subst e; exact hmi
      · exact hm
      · show (s.regs.rsi.toBitVec - 1#64).toNat + 1 < s.regs.rsi.toBitVec.toNat + 1
        rw [hsi, sub_one_ofNat (by omega) (by omega), ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
        omega

theorem r_fend {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvFlagsC.Outcome 0 x R ra t) .fend := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hlen, h64, hfl, hrs, hne, hcx⟩, hall⟩ := hpre
  have hlo := low_of_mask (m := wn x.IW x.o) hcx
  have hall' : ∀ tt ∈ x.tys, flagsMask tt = m0 x := by
    intro tt ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact hall j hj
  have hm0 : m0 x < 2 ^ 32 := and_mask_lt _
  xrun hk
  all_goals first
    |
      (have h1 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 63488#32 := by assumption
       have e : m0 x = 63488 := by
         have := congrArg BitVec.toNat h1
         rw [hlo] at this
         exact this
       xend
       exact flags_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
         (flagsBad_false (m0 x) hall' (fun _ => Or.inr e)) (by rw [← hsp]; exact hm))
    |
      (have h0 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 0#32 := by assumption
       have e : m0 x = 0 := by
         have := congrArg BitVec.toNat h0
         rw [hlo] at this
         exact this
       xend
       exact flags_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
         (flagsBad_false (m0 x) hall' (fun _ => Or.inl e)) (by rw [← hsp]; exact hm))
    |
      (xend
       exact Or.inr ⟨⟨Or.inr (Or.inl rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩)

/-- **`pv_flags` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pvFlags_meets_code {k : Nat} (hk : XInfixAt code k) :
    pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t | .fend => r_fend hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`pv_flags`, the pinned text**, placed anywhere in any host program, meets `pvFlagsC`. -/
theorem pv_flags_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_flags k) :
    pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags") :=
  pvFlags_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvFlags
