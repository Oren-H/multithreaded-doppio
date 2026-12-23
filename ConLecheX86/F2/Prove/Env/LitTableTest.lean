import ConLecheX86.F2.Prove.Env.FindProjCall
import ConLecheX86.F2.Prove.Env.TestModel
import ConLecheX86.F2.Prove.F9.PinsC.NatShapeBase
import ConLecheX86Text.Version14
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.F2.Prove.F9.PinsC.NatShape (wpS_rd)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- The arguments of `lit_table_ok`. -/
structure TblA where
  T : Handle
  i : Nat
  c : Handle
  m : Nat

def sigTbl : ESig TblA where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.T ∧ (∃ v, x.st.node? a.T = some (.n v)) ∧
    t.regs.rsi.toBitVec.toNat = a.i ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = a.c ∧ t.regs.rcx.toBitVec.toNat % 2 ^ 32 = a.m
  need := 16

/-- `str_table_ok` and `byte_table_ok`: no argument, two name slots. -/
def sigTblAt (T c : Nat) : ESig Unit where
  regs x _ _ := (∃ v, x.st.node? (sl x T) = some (.n v)) ∧ (∃ v, x.st.node? (sl x c) = some (.n v))
  need := 16

variable [XHost]

/-- **The contract of `lit_table_ok`.** -/
def tableC : Contract (EArgs TblA) := eC sigTbl (fun x a => tableM x.st x.V a.T a.i a.c a.m)
/-- **The contract of `str_table_ok`.** -/
def strTableC : Contract (EArgs Unit) := eC (sigTblAt 16 100) (fun x _ => tableM x.st x.V (sl x 16) 1 (sl x 100) 2)
/-- **The contract of `byte_table_ok`.** -/
def byteTableC : Contract (EArgs Unit) := eC (sigTblAt 94 95) (fun x _ => tableM x.st x.V (sl x 94) 0 (sl x 95) 1)

/-! ## The code -/

def lt0 : Program := ⸨prog|
lit_table_ok:
    subq $8, %rsp
    movl %edx, %r9d
    movl %ecx, %r10d
    callq env_find_proj
    testq %rax, %rax
    je lit_table_ok__no
    cmpl 0(%rax), %r9d
    jne lit_table_ok__no
    cmpl $0, 8(%rax)
    jne lit_table_ok__no
    cmpl 4(%rax), %r10d
    jne lit_table_ok__no
    movl 12(%rdx), %r8d
    cmpl $0, (%rcx,%r8,8)
    jne lit_table_ok__no
    movl $1, %eax
    addq $8, %rsp
    retq⸩

def lt1 : Program := ⸨prog|
lit_table_ok__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq⸩

def codeTbl : Program := lt0 ++ lt1

def codeStrTbl : Program := ⸨prog|
str_table_ok:
    movl 8256(%r14), %edi
    movl $1, %esi
    movl 8592(%r14), %edx
    movl $2, %ecx
    jmp lit_table_ok⸩

def codeByteTbl : Program := ⸨prog|
byte_table_ok:
    movl 8568(%r14), %edi
    xorl %esi, %esi
    movl 8572(%r14), %edx
    movl $1, %ecx
    jmp lit_table_ok⸩

namespace Tbl

inductive Cut | entry

/-- What a test's entry knows. -/
structure Ent {α : Type} (sig : ESig α) (x : EArgs α) (t : MachineData) : Prop where
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  regs : sig.regs x.x x.a t.noMem
  rep : ERep x.x
  room : x.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  acc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.x
  area : StackArea x.x.lo t.regs.rsp.toBitVec

/-- The cut table of a test that has only its entry. -/
def cuts1 {α : Type} (l : Kraken.Label) (c : Contract (EArgs α)) (x : EArgs α) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut where
  lab | .entry => l
  pre | .entry => fun s => s = t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (c.pre x t.noMem ∗ R))
  meas | .entry => fun _ => 0

theorem meets1 {α : Type} {l : Kraken.Label} {sig : ESig α} {m : EX → α → Bool}
    (h : ∀ x R ra t, Ent sig x t → (cuts1 l (eC sig m) x R ra t).Region ((eC sig m).Outcome 0 x R ra t) .entry) :
    (eC sig m).Meets 0 (Kraken.Labels.label! l) := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hx : Ent sig x t := ⟨hal, hdf, hargs.1, hargs.2.1, hargs.2.2, hacc.1, hacc.2⟩
  exact (cuts1 l (eC sig m) x R ra t).runs_label (fun | .entry => h x R ra t hx) .entry rfl rfl hmem

end Tbl

open Tbl

omit [XHost] in
theorem addr_add {a r : BitVec 64} {q k n : Nat} (h : r = a + BitVec.ofNat 64 (8 * q)) (hg : a.toNat + 8 * n ≤ 2 ^ 64)
    (hq : 8 * q + k < 8 * n) : (r + BitVec.ofNat 64 k - a).toNat = 8 * q + k := by
  subst h
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- A register after `movl` has the low half of the source. -/
theorem sw_mod (r : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat % 2 ^ 32 = r.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]; omega

set_option maxHeartbeats 8000000 in
theorem r_tbl {k : Nat} (hk : XInfixAt codeTbl k)
    (hfp : FindProj.envFindProjKC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (x : EArgs TblA) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigTbl x t) :
    (cuts1 "lit_table_ok" tableC x R ra t).Region (tableC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨hdi, hT, hsi, hdx, hcx⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom16 : x.x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  refine ConLecheX86.F2.Prove.Env.Tests.wpS_wk (body_of_entry (sig := sigTbl) (c := x) (t := s) (by omega)) ?_
  xrun hk
  refine call_findProj hfp (by xtgt) (Entails.refl _) rfl rfl rfl hdf hal hrep hroom16 hacc harea hdi hT hsi ?_
  intro s1 hres h1di h19 h110 h111
  have h9 : s1.regs.r9.toBitVec.toNat % 2 ^ 32 = x.a.c := by
    rw [h19, ← hdx]
    exact sw_mod _
  have h10 : s1.regs.r10.toBitVec.toNat % 2 ^ 32 = x.a.m := by
    rw [h110, ← hcx]
    exact sw_mod _
  clear h1di h19 h110 h111
  have hfail : ∀ {en : ProjEntryH}, x.x.V.findProjV x.x.st x.a.T x.a.i = some en →
      (en.ctor ≠ x.a.c ∨ en.numParams ≠ 0 ∨ en.numFields ≠ x.a.m ∨ en.levelParams.length ≠ 0) →
      tableM x.x.st x.x.V x.a.T x.a.i x.a.c x.a.m = false := by
    intro en he h
    unfold tableM; rw [he]
    rcases h with h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · have : en.levelParams.isEmpty = false := by
        cases hl : en.levelParams with
        | nil => rw [hl] at h; exact absurd rfl h
        | cons _ _ => rfl
      simp [this]
  cases hfv : x.x.V.findProjV x.x.st x.a.T x.a.i with
  | none =>
    rw [hfv] at hres
    unfold Body
    xrun hk
    refine exit_end fun m hm => ret_eC (f' := x.x.f) (by omega) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ (Nat.le_refl _) ?_ hm
    show resB (tableM x.x.st x.x.V x.a.T x.a.i x.a.c x.a.m) _
    unfold tableM; rw [hfv]; rfl
  | some en =>
    rw [hfv] at hres
    obtain ⟨o, p, ⟨hcx1, hdx1, hax1, hopos, hppos, hct, hnf, hnp, hbd, hl1, hl2, -⟩⟩ := hres
    have hle := hrep.env.et_le
    have hg := hrep.env.eb_geom
    have hwE := hacc.2.1.1
    have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat (hax1.symm.trans h0)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    have e0 : (s1.regs.rax.toBitVec - x.x.e.eb).toNat = 8 * p := by
      simpa using addr_add (k := 0) hax1 hg.2 (by omega)
    have e4 : (s1.regs.rax.toBitVec + 4#64 - x.x.e.eb).toNat = 8 * p + 4 := addr_add (k := 4) hax1 hg.2 (by omega)
    have e8 : (s1.regs.rax.toBitVec + 8#64 - x.x.e.eb).toNat = 8 * p + 8 := addr_add (k := 8) hax1 hg.2 (by omega)
    have e12 : (s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat = 8 * o + 12 := addr_add (k := 12) hdx1 hg.2 (by omega)
    have ra0 : RdOK s1.regs.rax.toBitVec 4 := by
      rw [X86WP.eq_add_of_toNat e0]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have ra4 : RdOK (s1.regs.rax.toBitVec + 4#64) 4 := by
      rw [X86WP.eq_add_of_toNat e4]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have ra8 : RdOK (s1.regs.rax.toBitVec + 8#64) 4 := by
      rw [X86WP.eq_add_of_toNat e8]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have ra12 : RdOK (s1.regs.rdx.toBitVec + 12#64) 4 := by
      rw [X86WP.eq_add_of_toNat e12]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have i0 : (s1.regs.rax.toBitVec - x.x.e.eb).toNat / 8 = p := by omega
    have i4 : (s1.regs.rax.toBitVec + 4#64 - x.x.e.eb).toNat / 8 = p := by omega
    have m4 : (s1.regs.rax.toBitVec + 4#64 - x.x.e.eb).toNat % 8 = 4 := by omega
    have i8 : (s1.regs.rax.toBitVec + 8#64 - x.x.e.eb).toNat / 8 = p + 1 := by omega
    have i12 : (s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8 = o + 1 := by omega
    have m12 : (s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8 = 4 := by omega
    have hC := cmp_lo (n := en.ctor) (w := x.x.e.ews.getD ((s1.regs.rax.toBitVec - x.x.e.eb).toNat / 8) 0#64) h9 (by rw [i0]; exact hct)
    have hP := lo_zero (n := en.numParams) (w := x.x.e.ews.getD ((s1.regs.rax.toBitVec + 8#64 - x.x.e.eb).toNat / 8) 0#64) (by rw [i8]; exact hnp)
    have hN := cmp_hi (n := en.numFields) (w := x.x.e.ews.getD ((s1.regs.rax.toBitVec + 4#64 - x.x.e.eb).toNat / 8) 0#64) h10
      (by rw [i4]; exact hnf)
    have hL0 : ConLecheX86.Prove.Store.fld
        (x.x.e.ews.getD (ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32) 0#64) 0 32 =
        en.levelParams.length := by simpa [u32At] using hl2
    have hL := lo_zero hL0
    have hlw : 1 ≤ listWords en.levelParams.length := by unfold listWords; omega
    have hk4 : (s1.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8) 0#64 >>>
          (8 * ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8)))) * 8#64 - x.x.e.eb).toNat =
        8 * ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32 := by
      rw [i12, m12, hcx1]
      have := x.x.e.eb.isLt
      have := (x.x.e.ews.getD (o + 1) 0#64).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ConLecheX86.Prove.Store.fld]
      omega
    unfold Body ECells EnvCells
    refine wpS_rd (ea := s1.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8) 0#64 >>>
          (8 * ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8)))) * 8#64) (w := .W32)
      (v := (x.x.e.ews.getD (ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32) 0#64).setWidth 32) ?_
      (fun hrd4 => ?_)
    · have e8' := Nat.mul_div_cancel_left
        (ConLecheX86.Prove.Store.fld (x.x.e.ews.getD (o + 1) 0#64) 32 32) (by decide : 0 < 8)
      rw [← e8'] at hk4 ⊢
      rw [e8'] at hk4
      exact ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) (a := x.x.e.eb) (ws := x.x.e.ews)
        (by xent) hk4 (by omega) (by rw [e8']; omega)
    have hacc4 : RdOK (s1.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.x.e.ews.getD ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat / 8) 0#64 >>>
          (8 * ((s1.regs.rdx.toBitVec + 12#64 - x.x.e.eb).toNat % 8)))) * 8#64) 4 := by
      rw [X86WP.eq_add_of_toNat hk4]
      exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    xnorm_at hrd4
    xrun hk
    all_goals (try exact absurd ‹s1.regs.rax.toBitVec = 0#64› hne0)
    all_goals
      refine exit_end fun m hm => ret_eC (f' := x.x.f) (by omega) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl⟩ (Nat.le_refl _) ?_ (by unfold Body ECells EnvCells; exact hm)
      show resB (tableM x.x.st x.x.V x.a.T x.a.i x.a.c x.a.m) _
      simp only [m4, beq_eq_false_iff_ne, ne_eq, hC, hP, hN, hL] at *
      first
        | (rw [hfail hfv (.inl ‹_›)]; rfl)
        | (rw [hfail hfv (.inr (.inl ‹_›))]; rfl)
        | (rw [hfail hfv (.inr (.inr (.inl ‹_›)))]; rfl)
        | (rw [hfail hfv (.inr (.inr (.inr ‹_›)))]; rfl)
        | (have hT : tableM x.x.st x.x.V x.a.T x.a.i x.a.c x.a.m = true := by
             unfold tableM; rw [hfv]
             simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, ← List.length_eq_zero_iff]
             exact ⟨⟨⟨‹_›, ‹_›⟩, ‹_›⟩, ‹_›⟩
           rw [hT]; rfl)

/-- **`lit_table_ok` meets its contract**, given `env_find_proj`'s. -/
theorem lit_table_ok_test {k : Nat} (hk : XInfixAt codeTbl k)
    (hfp : FindProj.envFindProjKC.Meets 0 (Kraken.Labels.label! "env_find_proj")) :
    tableC.Meets 0 (Kraken.Labels.label! "lit_table_ok") :=
  meets1 fun x R ra t hx => r_tbl hk hfp x R ra t hx

omit [XHost] in
theorem slot_mod {x : EX} (i : Nat) : (BitVec.setWidth 64 (x.hs.getD i 0#32)).toNat % 2 ^ 32 = sl x i := by
  rw [sw_slot, Nat.mod_eq_of_lt (x.hs.getD i 0#32).isLt]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_str {k : Nat} (hk : XInfixAt codeStrTbl k) (ht : tableC.Meets 0 (Kraken.Labels.label! "lit_table_ok"))
    (x : EArgs Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent (sigTblAt 16 100) x t) :
    (cuts1 "str_table_ok" strTableC x R ra t).Region (strTableC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨hT, -⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom16 : x.x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := hroom
  have hH := hacc.2.2
  have hlen : x.x.hs.length = 4096 := hrep.len
  have h8256 : RdOK (s.regs.r14.toBitVec + 8256#64) 4 := slot_rd hH 8256 (by decide) (by decide)
  have h8592 : RdOK (s.regs.r14.toBitVec + 8592#64) 4 := slot_rd hH 8592 (by decide) (by decide)
  refine wpS_wk (body_of_entry (sig := sigTblAt 16 100) (c := x) (t := s) (by omega)) ?_
  unfold Body ECells HCells
  xrun hk
  refine tail_eC (sig := sigTbl) (sig' := sigTblAt 16 100)
    (m' := fun x _ => tableM x.st x.V (sl x 16) 1 (sl x 100) 2) (t := s) (f := x.x.f) ⟨sl x.x 16, 1, sl x.x 100, 2⟩ x.a ht
    (by unfold Body ECells HCells; exact Entails.refl _) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _) (by omega) hroom hacc harea
    ⟨sw_slot x.x.hs 16, hT, rfl, slot_mod (x := x.x) 100, rfl⟩ rfl ?_
  exact fun st ho => Or.inl ho

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_byte {k : Nat} (hk : XInfixAt codeByteTbl k) (ht : tableC.Meets 0 (Kraken.Labels.label! "lit_table_ok"))
    (x : EArgs Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent (sigTblAt 94 95) x t) :
    (cuts1 "byte_table_ok" byteTableC x R ra t).Region (byteTableC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨hT, -⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom16 : x.x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := hroom
  have hH := hacc.2.2
  have hlen : x.x.hs.length = 4096 := hrep.len
  have h8568 : RdOK (s.regs.r14.toBitVec + 8568#64) 4 := slot_rd hH 8568 (by decide) (by decide)
  have h8572 : RdOK (s.regs.r14.toBitVec + 8572#64) 4 := slot_rd hH 8572 (by decide) (by decide)
  refine wpS_wk (body_of_entry (sig := sigTblAt 94 95) (c := x) (t := s) (by omega)) ?_
  unfold Body ECells HCells
  xrun hk
  refine tail_eC (sig := sigTbl) (sig' := sigTblAt 94 95)
    (m' := fun x _ => tableM x.st x.V (sl x 94) 0 (sl x 95) 1) (t := s) (f := x.x.f) ⟨sl x.x 94, 0, sl x.x 95, 1⟩ x.a ht
    (by unfold Body ECells HCells; exact Entails.refl _) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _) (by omega) hroom hacc harea
    ⟨sw_slot x.x.hs 94, hT, rfl, slot_mod (x := x.x) 95, rfl⟩ rfl ?_
  exact fun st ho => Or.inl ho

/-- **`str_table_ok` meets its contract**, given `lit_table_ok`'s. -/
theorem str_table_ok_test {k : Nat} (hk : XInfixAt codeStrTbl k)
    (ht : tableC.Meets 0 (Kraken.Labels.label! "lit_table_ok")) :
    strTableC.Meets 0 (Kraken.Labels.label! "str_table_ok") :=
  meets1 fun x R ra t hx => r_str hk ht x R ra t hx

/-- **`byte_table_ok` meets its contract**, given `lit_table_ok`'s. -/
theorem byte_table_ok_test {k : Nat} (hk : XInfixAt codeByteTbl k)
    (ht : tableC.Meets 0 (Kraken.Labels.label! "lit_table_ok")) :
    byteTableC.Meets 0 (Kraken.Labels.label! "byte_table_ok") :=
  meets1 fun x R ra t hx => r_byte hk ht x R ra t hx

end ConLecheX86.F2.Prove.Env.Tests
