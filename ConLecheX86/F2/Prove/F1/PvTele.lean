import ConLecheX86.Prove.F1.PvTele
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvTele

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvTele (TeleRes viewE_entry tag_eq7 tag_ne7 forall_kids tele_step sort_step tele_end Cut)

def b0 : Program := ⸨prog|
pv_tele:
  xorl %eax, %eax
  movl %edi, %ecx⸩

def b1 : Program := ⸨prog|
pv_tele__loop:
  movzbl (%r15, %rcx, 4), %edx
  cmpl $7, %edx
  jnz pv_tele__end
  movl 8(%r15, %rcx, 4), %edx
  cmpq %rcx, %rdx
  jae cl_exhausted
  movq %rdx, %rcx
  addq $1, %rax
  jmp pv_tele__loop⸩

def b2 : Program := ⸨prog|
pv_tele__end:
  cmpl $3, %edx
  setz %dl
  movzx %dl, %edx
  ret⸩

def code : Program := b0 ++ b1 ++ b2

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pv_tele := by rfl

/-- The ghost values of a call: the arena (base `B`, 32-bit units `us`), the store it stands for, the handle. -/
structure Args where
  B : BitVec 64
  us : List (BitVec 32)
  st : Store
  h : Nat

/-- What the caller gives: `r15` the arena, `rdi` the handle (an expression node of a well-formed store). -/
def ArgsOK (x : Args) (s : MachineData) : Prop :=
  s.regs.r15.toBitVec = x.B ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 x.h ∧ x.h < 2 ^ 32 ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (x.st.viewE? x.h).isSome

/-! ## The store side: a live expression node inside the arena, its tag byte -/

/-- A live expression node lies inside the arena (its three units at least), the arena below `2^32` units. -/
theorem live_bound {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {e : NodeE} (hv : st.viewE? h = some e) : h + 3 ≤ us.length ∧ us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hn, he⟩ := viewE_entry hv
  have hs : (h : Nat) + ent.node.units ≤ st.top := (hwf.span h ent hn).2
  have h3 : 3 ≤ ent.node.words := by
    rw [he]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have hwu := Node.words_le_units ent.node
  have := hwf.top_le
  have := hwf.cap_le
  rw [har.len]
  omega

/-- The tag byte of unit `j` (byte 0) is the header field `HdrOK.tag` fixes, read on `hdrAt`. -/
theorem tag_byte (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  show _ = (BitVec.setWidth 64 (us.getD j 0#32)).toNat / 2 ^ 0 % 2 ^ 8
  have := (us.getD j 0#32).isLt
  simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  omega

/-- The zero-extended low byte of a live expression node's header unit is its tag (`HdrOK.tag`). -/
theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  obtain ⟨ent, hn, he⟩ := viewE_entry hv
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have ht' : (BitVec.setWidth 8 (us.getD h 0#32)).toNat = tagOf (.e e) := by rw [tag_byte]; exact ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, ht', BitVec.toNat_ofNat]
  all_goals omega

/-- The body unit of a live `forallE` node (unit `h + 2`, `FieldsOK2`), zero-extended, is its body handle. -/
theorem body_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h ty b : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (us.getD (h + 2) 0#32))).toNat = b := by
  obtain ⟨ent, hn, he⟩ := viewE_entry hv
  have hf := (har.node h ent hn).2
  rw [he] at hf
  obtain ⟨-, h2⟩ := hf
  have h2' : us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := h2
  rw [h2']
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## Machine-level helpers: loads of a unit of the arena -/

/-- `a + idx * 4 + c` is `a + (4 * n + c)` when `idx` holds `n`. -/
theorem ix4_addr (a idx : BitVec 64) (n c : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (4 * n + c) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

theorem ix4_addr0 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

/-- A load of at most 4 bytes at byte 0 of unit `j` of a unit list (the unit's low bits). -/
theorem rd_unit_low {Q F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} (h : Q ⊢ (X86WP.Heap.pointsToWords32 a us) ∗ F) (j : Nat)
    (w : Width) (hw : w.bytes ≤ 4) (hj : j < us.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (4 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((us.getD j 0#32).setWidth w.bits) := by
  subst haddr
  exact MemRd.of_words32_unit_lowU h hw hj

variable [XHost]

def pvTeleC : Contract Args where
  pre x _ := X86WP.Heap.pointsToWords32 x.B x.us
  args x t := ArgsOK x t
  acc x _ := X86WP.RdOK x.B (4 * x.us.length)
  post x _ _ := X86WP.Heap.pointsToWords32 x.B x.us
  res x _ s := TeleRes x.st x.h s.regs.rax.toBitVec s.regs.rdx.toBitVec
  ends _ t a s := GiveUpAt t a s

/-- At the loop head: `rcx` the handle `hk` of a live expression node reached after `k` binders (`rax = k`),
the two counts of `h` the counts of `hk` from `k`. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.r15.toBitVec = x.B ∧ X86WP.RdOK s.regs.r15.toBitVec (4 * x.us.length) ∧
  x.h < 2 ^ 32 ∧ x.st.WF2 ∧ ArenaOK2 x.st x.us ∧
  ∃ hk k : Nat, s.regs.rcx.toBitVec.toNat = hk ∧ s.regs.rax.toBitVec.toNat = k ∧ k + hk ≤ x.h ∧
    (x.st.viewE? hk).isSome ∧
    piTeleLenH x.st x.h 0 = piTeleLenH x.st hk k ∧ piSortTeleLenH x.st x.h 0 = piSortTeleLenH x.st hk k

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pv_tele" | .loop => "pv_tele__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pvTeleC.args x s ∧ pvTeleC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pvTeleC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rcx.toBitVec.toNat

/-- A return of `pv_tele`: what the contract's outcome asks, from the result and the memory. -/
theorem tele_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : TeleRes x.st x.h st.regs.rax.toBitVec st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ R)) :
    pvTeleC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by omega) (ret_mem0 hm)⟩, hkept, hres⟩

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvTeleC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrs, h15, hacc, h32, hwf, har, hh, i, hcx, hax, hle, hlive, he1, he2⟩ := hpre
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlive
  have hlt := live_bound hwf har hv
  have a0 : X86WP.RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64) 1 := by
    rw [ix4_addr0 _ _ hh hcx]; exact hacc.sub _ _ (by omega)
  have a1 : X86WP.RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 8#64) 4 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ix4_addr _ _ hh 8 hcx]
    exact hacc.sub _ _ (by omega)
  have r0 := rd_unit_low (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ R) (by xent) hh .W8
    (by decide) (by omega) (addr := s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64)
    (by rw [ix4_addr0 _ _ hh hcx, h15])
  have r1 := rd_unit_low (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ R) (by xent) (hh + 2) .W32
    (by decide) (by omega) (addr := s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 8#64)
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ix4_addr _ _ hh 8 hcx, h15,
      show 4 * hh + 8 = 4 * (hh + 2) by omega])
  have htag := tag_val har hv
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨Or.inr (Or.inr rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    have h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD hh 0#32)) = 7#32 := by assumption
    rw [htag] at h7
    obtain ⟨ty, b, rfl⟩ := tag_eq7 h7
    obtain ⟨hty, hbh, hlive'⟩ := forall_kids hwf.toWF hv
    have hV : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.us.getD (hh + 2) 0#32))).toNat = b :=
      body_val har hv (by omega)
    have hax' : (s.regs.rax.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hax]; simp only [BitVec.toNat_ofNat]; omega
    xcut .loop
    · exact ⟨hsp, hsaved, hdf, hkept, hrs, h15, hacc, h32, hwf, har, b, i + 1, hV, hax', by omega, hlive',
        by rw [he1, tele_step hv hbh], by rw [he2, sort_step hv hbh]⟩
    · exact hm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.us.getD (hh + 2) 0#32))).toNat <
        s.regs.rcx.toBitVec.toNat
      rw [hV, hcx]; exact hbh
  ·
    have h7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD hh 0#32)) == 7#32) = false := by assumption
    rw [htag] at h7
    xend
    refine tele_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_
      (by rw [← hsp]; exact hm)
    show TeleRes x.st x.h s.regs.rax.toBitVec (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 8 (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD hh 0#32)) == 3#32).toNat)))
    rw [htag]
    exact tele_end hv (tag_ne7 h7) hax he1 he2

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvTeleC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨h15, hdi, h32, hwf, har, hlive⟩, hacc, hrs⟩ := hpre
  have hacc' : X86WP.RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hacc
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    rw [hdi]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xrun hk
  xcut .loop
  · exact ⟨hsp, hsaved, hdf, hkept, hrs, h15, hacc', h32, hwf, har, x.h, 0, hcx, rfl, by omega, hlive, rfl, rfl⟩
  · simpa [pvTeleC] using hm
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < 2 ^ 64 + 1
    rw [hcx]; omega

theorem pvTele_meets_code {k : Nat} (hk : XInfixAt code k) :
    pvTeleC.Meets 0 (Kraken.Labels.label! "pv_tele") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

theorem pv_tele_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_tele k) :
    pvTeleC.Meets 0 (Kraken.Labels.label! "pv_tele") :=
  pvTele_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F1.PvTele
