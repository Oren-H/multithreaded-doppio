import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.ApplyBI
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.GenMakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaNatVal

def b0 : Program := ⸨prog|
pa_natval:
  movq 1064(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  testq %rdx, %rdx
  je cl_reject
  cmpq $19, %rdx
  ja pa_natval__big
  xorl %eax, %eax
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
pa_natval__loop:
  cmpq %rdx, %rcx
  jae pa_natval__small
  movzbl (%rsi,%rcx), %r8d
  subl $48, %r8d
  cmpl $9, %r8d
  ja cl_reject
  imulq $10, %rax, %rax
  addq %r8, %rax
  addq $1, %rcx
  jmp pa_natval__loop⸩

def b2 : Program := ⸨prog|
pa_natval__small:
  movq %rax, %rdi
  subq $8, %rsp
  callq st_mk_natlit
  addq $8, %rsp
  jmp pa_natval__bind⸩

def b3 : Program := ⸨prog|
pa_natval__big:
  xorl %ecx, %ecx⸩

def b4 : Program := ⸨prog|
pa_natval__chk:
  cmpq %rdx, %rcx
  jae pa_natval__dec
  movzbl (%rsi,%rcx), %r8d
  subl $48, %r8d
  cmpl $9, %r8d
  ja cl_reject
  addq $1, %rcx
  jmp pa_natval__chk⸩

def b5 : Program := ⸨prog|
pa_natval__dec:
  movq %rsi, %rdi
  movq %rdx, %rsi
  subq $8, %rsp
  callq nat_from_dec
  addq $8, %rsp⸩

def b6 : Program := ⸨prog|
pa_natval__bind:
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1064(%r14)
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-! ## The model -/

/-- con-leche's value of a run of decimal digits. -/
abbrev dv (ds : List UInt8) : Nat := ConLeche.Json.digitsValue ds

/-- A non-empty run of ASCII digits (bytes 48..57). -/
def DigitsOK (ds : List UInt8) : Prop := ds ≠ [] ∧ ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57

instance (ds : List UInt8) : Decidable (DigitsOK ds) := by unfold DigitsOK; infer_instance

/-- **M5's step on a `natVal` line whose decoded digit text is `ds`**: the value con-leche reads from the text
(`digitsValue`), when the text is a non-empty run of digits; otherwise a give-up (con-leche: 'malformed natVal
literal'). -/
def natEntry (p : PState) (i : Nat) (ds : List UInt8) : Except Exit PState :=
  if DigitsOK ds then exprEntry p i (.natVal (dv ds)) else .error .exhausted

theorem dv_snoc (A : List UInt8) (d : UInt8) : dv (A ++ [d]) = 10 * dv A + (d.toNat - 48) := by
  simp only [dv, ConLeche.Json.digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem foldl_lt (A : List UInt8) (h : ∀ d ∈ A, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (n : Nat) :
    A.foldl (fun n d => 10 * n + (d.toNat - 0x30)) n < (n + 1) * 10 ^ A.length := by
  induction A generalizing n with
  | nil => simp
  | cons d A ih =>
    have hd := h d (List.mem_cons_self ..)
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (10 * n + (d.toNat - 0x30))
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have h1 : (10 * n + (d.toNat - 0x30) + 1) * 10 ^ A.length ≤ (10 * (n + 1)) * 10 ^ A.length :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (10 * (n + 1)) * 10 ^ A.length = (n + 1) * (10 ^ A.length * 10) := by
      rw [Nat.mul_comm 10 (n + 1), Nat.mul_assoc, Nat.mul_comm 10]
    omega

theorem dv_lt (A : List UInt8) (h : ∀ d ∈ A, 48 ≤ d.toNat ∧ d.toNat ≤ 57) : dv A < 10 ^ A.length := by
  have := foldl_lt A h 0
  simp only [Nat.zero_add, Nat.one_mul] at this
  exact this

def regs (ds : List UInt8) (t : MachineData) : Prop := t.regs.rdx.toBitVec.toNat = ds.length

/-- The digits as the bytes the code reads. -/
abbrev Bs (ds : List UInt8) : List (BitVec 8) := ds.map UInt8.toBitVec

variable [XHost]

/-- The caller's cells: the digit bytes at `rsi` and the word `S_LIT_RES`. -/
def buf (lr : BitVec 64) (ds : List UInt8) (t : MachineData) : SepProp :=
  (t.regs.rsi.toBitVec ↦ᵣ Bs ds) ∗ LitCell t.regs.r14.toBitVec lr

/-- The bytes are readable. -/
def bufAcc (ds : List UInt8) (t : MachineData) : Prop := RdOK t.regs.rsi.toBitVec ds.length

/-- **The contract of `pa_natval`** with the word `lr` at `S_LIT_RES`: `natEntry` on the digit text. -/
abbrev paNatValC (V : Tables) (lr : BitVec 64) : Contract (Args V (List UInt8)) :=
  applyBIC V natEntry regs (buf lr) (buf lr) bufAcc (fun p => LitResOK p.st lr)

inductive Cut | entry | loop (i : Nat) | chk (i : Nat)

/-- What the entry checked and the call's facts, kept through the loops. -/
def Fix (V : Tables) (lr : BitVec 64) (dg : Nat) (x : Args V (List UInt8)) (ds : List UInt8) (t : MachineData) :
    Prop :=
  ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ LitResOK x.p.st lr ∧
  StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧
  RdOK t.regs.rsi.toBitVec ds.length ∧ t.regs.rdx.toBitVec.toNat = ds.length ∧ x.i = x.p.exprs.size ∧ x.i < x.ids.cap ∧ ds ≠ [] ∧
  ds.length < 2 ^ 64 ∧ StackAt (dg + 16) t.regs.rsp.toBitVec ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  dg + 16 < 2 ^ 64

/-- At a loop head after `i` bytes: the registers kept from the entry and the count. -/
def LoopRegs (t : MachineData) (ds : List UInt8) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ Kept t s ∧ Kraken.X64.SysV.SavedRegs t s ∧
  s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 i ∧
  i ≤ ds.length ∧ ∀ d ∈ ds.take i, 48 ≤ d.toNat ∧ d.toNat ≤ 57

/-- The memory at every cut (`s.rsp` = the entry's): the return cell, the grant, the tables, the caller's cells. -/
def Mem (V : Tables) (lr : BitVec 64) (dg : Nat) (x : Args V (List UInt8)) (ds : List UInt8) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
    ((StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
      (IdCells t.regs.r14.toBitVec x.ids ∗ ((t.regs.rsi.toBitVec ↦ᵣ Bs ds) ∗
        LitCell t.regs.r14.toBitVec lr)))) ∗ R)

def cuts (V : Tables) (lr : BitVec 64) (dg : Nat) (x : Args V (List UInt8)) (ds : List UInt8) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_natval" | .loop _ => "pa_natval__loop" | .chk _ => "pa_natval__chk"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paNatValC V lr).args x s ∧ (paNatValC V lr).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
    | .loop i => fun s => LoopRegs t ds i s ∧ ds.length ≤ 19 ∧ s.regs.rax.toBitVec.toNat = dv (ds.take i) ∧
        Fix V lr dg x ds t
    | .chk i => fun s => LoopRegs t ds i s ∧ 19 < ds.length ∧ Fix V lr dg x ds t
  mem
    | .entry => fun s => SepProp.Satisfies (Mem V lr dg x ds R ra t s.regs.rsp.toBitVec)
    | .loop _ => fun s => SepProp.Satisfies (Mem V lr dg x ds R ra t s.regs.rsp.toBitVec)
    | .chk _ => fun s => SepProp.Satisfies (Mem V lr dg x ds R ra t s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .loop i => fun _ => ds.length - i + 1
    | .chk i => fun _ => ds.length - i + 1

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables) (lr : BitVec 64) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (x : Args V (List UInt8)) {ds : List UInt8} (hx : x.r = ds) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V lr dg x ds R ra t).Region ((paNatValC V lr).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrsi, hrdx, hal, ⟨hok, hvok, hdi, hrg, hinv⟩, ⟨hsa, hva, hia, hba⟩, hstk⟩ := hpre
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg hba
  simp only [regs] at hrg
  simp only [bufAcc] at hba
  simp only [Mem, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 3
  · rename_i hne hcp _ hz hle19 _ _
    have hle' : ds.length ≤ 19 := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hle19; rw [← hrg]; simpa using hle19
    have hne' : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hcp' : x.i < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      omega
    have hz' : ds ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hrg
      have : s.regs.rdx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrg]; rfl)
      simp [this] at hz
    xcut (.loop 0)
    · refine ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, rfl, Nat.zero_le _, by simp⟩, hle', rfl,
        ⟨hok, hvok, hinv, by rw [← h14, ← h15]; exact hsa, by rw [← h14]; exact hva, hia, by rw [← hrsi]; exact hba,
          by rw [← hrdx]; exact hrg, hne', hcp', hz', by rw [← hrg]; exact BitVec.isLt _, hsp ▸ hstk, hsp ▸ hal, hdg⟩⟩
    · show m ⊨ Mem V lr dg x ds R ra t s.regs.rsp.toBitVec
      simp only [Mem, IdCells]
      rw [h14, h15] at hm
      xsep hm
    · show ds.length - 0 + 1 < 2 ^ 64 + 2
      omega
  · rename_i hne hcp _ hz hgt _
    have hgt' : 19 < ds.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hgt; rw [← hrg]; simpa using hgt
    have hne' : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hcp' : x.i < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      omega
    have hz' : ds ≠ [] := by
      intro h0; rw [h0, List.length_nil] at hgt'; omega
    have hlt64 : ds.length < 2 ^ 64 := by rw [← hrg]; exact BitVec.isLt _
    xcut (.chk 0)
    · refine ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, rfl, Nat.zero_le _, by simp⟩, hgt',
        ⟨hok, hvok, hinv, by rw [← h14, ← h15]; exact hsa, by rw [← h14]; exact hva, hia, by rw [← hrsi]; exact hba,
          by rw [← hrdx]; exact hrg, hne', hcp', hz', hlt64, hsp ▸ hstk, hsp ▸ hal, hdg⟩⟩
    · show m ⊨ Mem V lr dg x ds R ra t s.regs.rsp.toBitVec
      simp only [Mem, IdCells]
      rw [h14, h15] at hm
      xsep hm
    · show ds.length - 0 + 1 < 2 ^ 64 + 2
      omega
  all_goals
    xend
    exact outBI_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

omit [XHost] in
/-- The byte test of the code (`subl $48`, `cmpl $9`, `ja`): not above 9 means an ASCII digit. -/
theorem digit_of_ult {v : BitVec 32} (hv : v.toNat < 256) (h : (9#32).ult (v - 48#32) = false) :
    48 ≤ v.toNat ∧ v.toNat ≤ 57 := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  bv_omega

omit [XHost] in
/-- `rax ← 10 rax + (byte - 48)` (`imulq $10`, `addq`), with no wrap below `10^18`. -/
theorem acc_step {v : BitVec 32} {a : BitVec 64} (h48 : 48 ≤ v.toNat) (h57 : v.toNat ≤ 57) (ha : a.toNat < 10 ^ 18) :
    (BitVec.setWidth 64 (v - 48#32) + a * 10#64).toNat = 10 * a.toNat + (v.toNat - 48) := by
  bv_omega

omit [XHost] in
theorem take_succ_digits {ds : List UInt8} {i : Nat} (hi : i < ds.length)
    (h : ∀ d ∈ ds.take i, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (hd : 48 ≤ ds[i].toNat ∧ ds[i].toNat ≤ 57) :
    ∀ d ∈ ds.take (i + 1), 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  intro d hd'
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h1 | h1
  · exact h d h1
  · rw [h1]; exact hd

omit [XHost] in
theorem dv_take_succ {ds : List UInt8} {i : Nat} (hi : i < ds.length) :
    dv (ds.take (i + 1)) = 10 * dv (ds.take i) + (ds[i].toNat - 48) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, dv_snoc]

omit [XHost] in
/-- The byte the code loads at `i`, as a 32-bit number: the digit text's byte. -/
theorem byte_at {ds : List UInt8} {i : Nat} (hi : i < ds.length) :
    (BitVec.setWidth 32 (wordOfBytes .W8 (((Bs ds).drop i).take 1))).toNat = ds[i].toNat := by
  rw [ConLecheX86.Prove.F1.byte32_toNat (by simpa using hi)]
  simp only [Bs, List.getElem_map]; rfl

/-- A load the proof states itself, given to the stepper as an assumption (the memory assertion as in the goal). -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

end ConLecheX86.Prove.F1.PaNatVal
