-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.Records
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.LargeElim
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of zclass zclass_eq_zero_iff)

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

def b0 : Program := ⸨prog|
ib_large_elim_allowed:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rdi, %rbx
  movl %esi, %ebp
  movl 20(%rdi), %edi
  callq lvl_zeroness
  testl %eax, %eax
  je ib_large_elim_allowed__yes
  testl %ebp, %ebp
  jne ib_large_elim_allowed__no
  movl 24(%rbx), %eax
  testl $1, %eax
  je ib_large_elim_allowed__no
  cmpl $1, 0(%rbx)
  jne ib_large_elim_allowed__no
  cmpl $1, 4(%rbx)
  ja ib_large_elim_allowed__no⸩

def b1 : Program := ⸨prog|
ib_large_elim_allowed__yes:
  movl $1, %eax
  jmp ib_large_elim_allowed__ret⸩

def b2 : Program := ⸨prog|
ib_large_elim_allowed__no:
  xorl %eax, %eax⸩

def b3 : Program := ⸨prog|
ib_large_elim_allowed__ret:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_large_elim_allowed := by rfl

/-! ## The value -/

/-- `isNeverZero` is the zero-ness datum's `isNever` (the form `lvl_zeroness` answers in). -/
theorem isNeverZero_eq (l : Level) : Level.isNeverZero l = (Level.zeronessOf l).isNever := by
  induction l with
  | zero => rfl
  | succ _ _ => rfl
  | max a b iha ihb =>
    simp only [Level.isNeverZero, Level.zeronessOf, iha, ihb]
    rcases Level.zeronessOf a with _ | _ <;> rcases Level.zeronessOf b with _ | _ <;> rfl
  | imax _ b _ ihb => simp only [Level.isNeverZero, Level.zeronessOf, ihb]
  | param _ => rfl

/-- The model's answer once the result sort is read. -/
def leVal (l : Level) (p : Ind.BlockShape) (nested : Bool) : Bool :=
  if Level.isNeverZero l then true
  else if nested then false else p.large && p.k == 1 && (p.numCtors == 0 || p.numCtors == 1)

theorem leVal_nested {l : Level} {p : Ind.BlockShape} (hz : Level.isNeverZero l = false) :
    leVal l p true = false := by simp [leVal, hz]

theorem leVal_shape {l : Level} {p : Ind.BlockShape} (hz : Level.isNeverZero l = false) :
    leVal l p false = (p.large && p.k == 1 && (p.numCtors == 0 || p.numCtors == 1)) := by simp [leVal, hz]

variable {σ : Type} [IndCtx σ]

theorem le_model {p : Ind.BlockShape} {nested : Bool} {s : σ} {l : Level}
    (hd : (IndCtx.store s).decodeL p.resSort = some l) :
    Ind.blockLargeElimAllowed p nested s = .ok (leVal l p nested, s) := by
  simp only [Ind.blockLargeElimAllowed, readLevelM, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind, hd, leVal]
  split <;> (try split) <;> rfl

/-! ## The contract -/

/-- The ghost values: the model state `s` (its store `st`), the state block `S`, the arena `B` and its words,
the stack area's bottom `lo`, the limit word `lim`, the result sort's level `l`, the block, the caller's bit, the
SHAPE's address and its header words. -/
structure Args (σ : Type) where
  s : σ
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  lo : BitVec 64
  lim : BitVec 64
  l : Level
  p : Ind.BlockShape
  nested : Bool
  a : BitVec 64
  hdr : List (BitVec 64)

/-- The callee's ghost values. -/
abbrev Args.z (x : Args σ) : F2.Prove.Lvl.Zeroness.Args :=
  ⟨x.S, x.B, x.st, x.us, x.lo, x.lim, x.p.resSort, x.l⟩

/-- The memory: the arena and the limit word (`lvl_zeroness`'s), the SHAPE header (read only), the stack area. -/
def Cells (x : Args σ) (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ (x.a ↦₆₄ᵣ* x.hdr) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The header facts the text reads: `SH_K`, `SH_NC`, `SH_RESSORT`, `SH_BITS`'s `SHB_LARGE`. -/
def Hdr (x : Args σ) : Prop :=
  x.hdr.length = shWords ∧ ShK x.p x.hdr ∧ ShNC x.p x.hdr ∧ ShResSort x.p x.hdr ∧ ShLarge x.p x.hdr

variable [XHost]

/-- **The contract of `ib_large_elim_allowed`** (System V, reservation 0): `rdi` the SHAPE of `p`, `esi` the
caller's `nested` as 0/1, `r14 = S`, `r15 = B`, the store of `s` in the arena and `p.resSort` a level of it; the
call returns `rax = blockLargeElimAllowed p nested` (as 0/1, the model's state unchanged) with the memory as it
was (the stack area's contents any), or gives up at `lvl_zeroness`'s guard. -/
def leC : Contract (Args σ) where
  pre x t := Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec = x.a ∧
    (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat = x.nested.toNat ∧
    IndCtx.store x.s = x.st ∧ F2.Prove.Lvl.Zeroness.Stat x.z ∧ Hdr x ∧
    x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := Cells x t.regs.rsp.toBitVec
  res x _ s := ∃ b : Bool, Ind.blockLargeElimAllowed x.p x.nested x.s = .ok (b, x.s) ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 b.toNat
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ RdOK x.a (8 * x.hdr.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## The proof -/

inductive Cut | entry

def cuts (x : Args σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_large_elim_allowed"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ leC.args x s ∧ leC.acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (leC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The return (`addq $8, %rsp; popq %rbp; popq %rbx; ret`), with the memory as the call of `lvl_zeroness` left it
(`T` the entry's `rsp`): the System V return with the stack area whole again. -/
theorem le_ret {x : Args σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) {b : Bool}
    (hb : Ind.blockLargeElimAllowed x.p x.nested x.s = .ok (b, x.s))
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 b.toNat) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (x.a ↦₆₄ᵣ* x.hdr) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ R) :
    leC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; rfl, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept,
    ⟨b, hb, hres⟩⟩
  simp only [leC, Cells, MachineData.noMem]
  have hT := t.regs.rsp.toBitVec.isLt
  rw [memRegion_zero, split24 (by omega),
    split8 (r := t.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
    show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by bv_omega]
  xsep hm

omit [XHost] in
theorem and1_eq_zero (X : BitVec 32) : (X &&& 1#32 = 0#32) ↔ X.getLsbD 0 = false := by
  have h : (X &&& 1#32).toNat = X.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have h2 : X.getLsbD 0 = decide (X.toNat % 2 = 1) := by
    simp only [BitVec.getLsbD, Nat.testBit_zero]
  rw [h2]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rw [h] at this
    simp only [BitVec.toNat_ofNat] at this
    simp [this]
  · intro he
    apply BitVec.eq_of_toNat_eq
    rw [h]
    simp only [decide_eq_false_iff_not] at he
    simp only [BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) (x : Args σ) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (leC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, hdi, hsi, hstore, hst, hhdr, hlo⟩,
    ⟨hrB, hrS, hra, hsa⟩, hstk⟩ := hpre
  obtain ⟨hwf, har, hdl, hlim⟩ := hst
  obtain ⟨hlen, hK, hNC, hRS, hLg⟩ := hhdr
  simp only [leC, Cells]
  rw [← h14, ← h15, ← hdi]
  rw [← h14] at hrS
  rw [← h15] at hrB
  rw [← hdi] at hra
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by omega)
  simp only [shWords] at hlen
  rw [← hsp, split24 (by omega)]
  rw [split8 (r := s.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
  have hrsN : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hlo9 : 2 < x.hdr.length := by omega
  have hrsort : (BitVec.setWidth 64 (hi32 x.hdr 2)).toNat % 2 ^ 32 = x.p.resSort := by
    have hy := (hi32 x.hdr 2).isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (hi32 x.hdr 2).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hy]
    exact hRS
  xrun hk
  xcallHe hz with (x.z : F2.Prove.Lvl.Zeroness.Args) (frame := F)
  case hd => decide
  case hmem =>
    simp only [F2.Prove.Lvl.Zeroness.zC, F2.Prove.Lvl.Zeroness.Cells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, ← h14, ← h15,
      show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [F2.Prove.Lvl.Zeroness.zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨h14, h15, hrsort, hwf, har, hdl, hlim⟩
  case hacc =>
    simp only [F2.Prove.Lvl.Zeroness.zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨h15 ▸ hrB, h14 ▸ hrS, ?_⟩
    have h32 := StackArea.below (n := 32) hsa (by omega)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at h32
    exact h32
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    exact ⟨hr32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      hw32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hkept, any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [F2.Prove.Lvl.Zeroness.zC, afterCall, MachineData.noMem] at hres
    simp only [F2.Prove.Lvl.Zeroness.zC, F2.Prove.Lvl.Zeroness.Cells, sepConj_assoc]
    rw [← h14, ← h15]
    have hd : (IndCtx.store x.s).decodeL x.p.resSort = some x.l := hstore ▸ hdl
    have hmod := le_model (nested := x.nested) hd
    have e2 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = zclass x.l := by
      have := ConLecheX86.Prove.Lvl.Zeroness.zclass_le x.l
      rw [hres]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hnz : zclass x.l = 0 ↔ Level.isNeverZero x.l = true := by
      rw [zclass_eq_zero_iff, isNeverZero_eq]
    have hT := t.regs.rsp.toBitVec.isLt
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    simp only [ShK, ShNC, ShLarge, lo32, hi32] at hK hNC hLg
    xrun hk
    ·
      xend
      have h0 : zclass x.l = 0 := by
        have := congrArg BitVec.toNat ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        rw [e2] at this; exact this
      have hv : leVal x.l x.p x.nested = true := by simp [leVal, hnz.mp h0]
      rw [hv] at hmod
      refine le_ret (by rw [← hsp]) rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept hmod rfl (hsp ▸ hlo) ?_
      rw [hbx, hbp, hsp, h14, h15, hdi] at hm
      xsep hm
    all_goals
      have hz : Level.isNeverZero x.l = false := by
        have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        simp only [beq_eq_false_iff_ne, ne_eq] at h1
        cases hc : Level.isNeverZero x.l
        · rfl
        · exfalso; apply h1; apply BitVec.eq_of_toNat_eq; rw [e2, hnz.mpr hc]; rfl
    ·
      xend
      have hn : x.nested = true := by
        have h1 := ‹(BitVec.setWidth 32 s.regs.rsi.toBitVec == 0#32) = false›
        simp only [beq_eq_false_iff_ne, ne_eq] at h1
        cases hc : x.nested
        · exfalso; apply h1; apply BitVec.eq_of_toNat_eq; rw [hsi, hc]; rfl
        · rfl
      have hv : leVal x.l x.p x.nested = false := by rw [hn]; exact leVal_nested hz
      rw [hv] at hmod
      refine le_ret (by rw [← hsp]) rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept hmod rfl (hsp ▸ hlo) ?_
      rw [hbx, hbp, hsp, h14, h15, hdi] at hm
      xsep hm
    all_goals
      have hn : x.nested = false := by
        have h1 := ‹BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32›
        have h2 := congrArg BitVec.toNat h1
        rw [hsi] at h2
        cases hc : x.nested
        · rfl
        · rw [hc] at h2; exact absurd h2 (by decide)
      have hv0 := leVal_shape (p := x.p) hz
      rw [← hn] at hv0
      xend
    ·
      have hl : x.p.large = false := by
        have h1 := ‹BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 = 0#32›
        rw [BitVec.ushiftRight_zero, and1_eq_zero, hLg] at h1
        exact h1
      have hv : leVal x.l x.p x.nested = false := by rw [hv0, hl]; rfl
      rw [hv] at hmod
      refine le_ret (by rw [← hsp]) rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept hmod rfl (hsp ▸ hlo) ?_
      rw [hbx, hbp, hsp, h14, h15, hdi] at hm
      xsep hm
    all_goals
      have hl : x.p.large = true := by
        have h1 := ‹(BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 == 0#32) = false›
        simp only [beq_eq_false_iff_ne, ne_eq, BitVec.ushiftRight_zero, and1_eq_zero, hLg] at h1
        simpa using h1
    ·
      have hk1 : x.p.k ≠ 1 := by
        have h1 := ‹(BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) == 1#32) = false›
        simp only [beq_eq_false_iff_ne, ne_eq, BitVec.ushiftRight_zero] at h1
        intro he; apply h1; apply BitVec.eq_of_toNat_eq; rw [hK, he]; rfl
      have hv : leVal x.l x.p x.nested = false := by simp [hv0, hl, hk1]
      rw [hv] at hmod
      refine le_ret (by rw [← hsp]) rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept hmod rfl (hsp ▸ hlo) ?_
      rw [hbx, hbp, hsp, h14, h15, hdi] at hm
      xsep hm
    all_goals
      have hk1 : x.p.k = 1 := by
        have h1 := ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 1#32›
        rw [BitVec.ushiftRight_zero] at h1
        rw [← hK, h1]; rfl
    ·
      have hc : 1 < x.p.numCtors := by
        have h1 := ‹(1#32).ult (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 32)) = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h1
        rw [hNC] at h1; simpa using h1
      have hv : leVal x.l x.p x.nested = false := by
        rw [hv0, hl, hk1]; simp only [Bool.true_and, beq_self_eq_true]
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
      rw [hv] at hmod
      refine le_ret (by rw [← hsp]) rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept hmod rfl (hsp ▸ hlo) ?_
      rw [hbx, hbp, hsp, h14, h15, hdi] at hm
      xsep hm
    ·
      have hc : x.p.numCtors ≤ 1 := by
        have h1 := ‹(1#32).ult (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 32)) = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1
        rw [hNC] at h1; simpa using h1
      have hv : leVal x.l x.p x.nested = true := by
        rw [hv0, hl, hk1]; simp only [Bool.true_and, beq_self_eq_true]
        simp only [Bool.or_eq_true, beq_iff_eq]; omega
      rw [hv] at hmod
      refine le_ret (by rw [← hsp]) rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept hmod rfl (hsp ▸ hlo) ?_
      rw [hbx, hbp, hsp, h14, h15, hdi] at hm
      xsep hm

/-- **`ib_large_elim_allowed` meets `leC`**, relative to `lvl_zeroness`'s contract `zC`, on every host that holds
the file's code, at every placement `k`. -/
theorem le_meets_code {k : Nat} (hk : XInfixAt code k)
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    (leC (σ := σ)).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hz x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`ib_large_elim_allowed` meets its contract** (`leC`), at its place in the reader's reading of the pinned
file, relative to `lvl_zeroness`'s `zC`. -/
theorem ib_large_elim_allowed_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_large_elim_allowed k)
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    (leC (σ := σ)).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed") :=
  le_meets_code (code_eq_text ▸ hk) hz

end ConLecheX86.F2.Prove.F11.LargeElim
