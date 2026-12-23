import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinListSpec
import ConLecheX86.Prove.F9.PinListPass2Spec
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.Prove.F9.PinLinkOk
import ConLecheX86.Prove.F9.BlkMember
import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Prove.F9.PinRec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreImg StoreImgOK HotCells ArenaOK StoreCells)
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F9.PinLinkOk (LAt HAt DispForm)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Exh (exh)

namespace ConLecheX86.Prove.F9.PinList

/-! ## Loads inside BLOCK and H at a register (side goals of `xstep`) -/

/-- `movq (%b)` with `b` at word `o` of a word list: word `o`. -/
@[xside] theorem MemRd.of_lat_w64 {P F : SepProp} {a ea e : BitVec 64} {ws : List (BitVec 64)} {o : Nat}
    (hk : ea = e) (hb : LAt e a o) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hjb : o < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W64 (ws.getD o 0#64) := by
  subst hk
  exact BlkMember.rd_word h hb.eq hjb

/-- `movl c(%b)` with `b` at word `o` of a word list: the u32 at index `c / 4` of the list there. -/
@[xside] theorem MemRd.of_lat_disp {P F : SepProp} {a b ea e : BitVec 64} {ws : List (BitVec 64)} {o c : Nat}
    (hk : ea = e) (hf : DispForm e b c) (hb : LAt b a o) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c % 4 = 0)
    (hjb : o + c / 4 / 2 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (BitVec.ofNat 32 (u32At ws o (c / 4))) := by
  subst hk; simp only [DispForm] at hf; subst hf
  have e : b + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (8 * (o + c / 4 / 2)) +
      BitVec.ofNat 64 (4 * (c / 4 % 2)) := by
    rw [hb.eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e, ← PinLinkOk.u32_word]
  exact MemRd.of_words64_word h (by have : Width.W32.bytes = 4 := rfl; have : c / 4 % 2 < 2 := Nat.mod_lt _ (by decide); omega) hjb

/-- `movl (%b)` with `b` at slot `o` of a u32 list: slot `o`. -/
@[xside] theorem MemRd.of_hat_base {P F : SepProp} {a ea e : BitVec 64} {vs : List (BitVec 32)} {o : Nat}
    (hk : ea = e) (hb : HAt e a o) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hjb : o < vs.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (vs.getD o 0#32) := by
  subst hk
  have e : ea = ea + BitVec.ofNat 64 0 := by simp
  rw [e]
  exact PinLinkOk.MemRd.of_hat_disp rfl rfl hb h (by decide) (by simp) hjb

/-! ## Names of the values the code reads -/

/-- Pin record `i`'s first slot. -/
def pb (x : LArgs) (i : Nat) : Nat := recBase (x.r0 + i)

/-! ## The cells -/

/-- The store's cells but the arena. -/
def SRest (S : BitVec 64) (img : StoreImg) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗
    HotCells S 128#64 136#64 144#64 152#64 160#64 img.tapp ∗
    HotCells S 192#64 200#64 208#64 216#64 224#64 img.tlam ∗
    HotCells S 256#64 264#64 272#64 280#64 288#64 img.tpi

/-- The declaration area's cells but BLOCK's base word and BLOCK. -/
def DRest (S : BitVec 64) (d : DeclImg) : SepProp :=
  ((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
    ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗
    ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗ (d.db ↦₆₄* d.dw)

/-- The cells the code and its callees read, at `S` (`r14`) and `B` (`r15`), and the rest. -/
def Main (x : LArgs) (S B : BitVec 64) : SepProp :=
  (B ↦₆₄* x.img.ws) ∗ ((S + 1112#64) ↦₆₄ x.d.bb) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
    X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs ∗ (SRest S x.img ∗ DRest S x.d)

theorem lcells_main (x : LArgs) (r : BitVec 64) :
    LCells x r = Main x x.S x.B ∗ memRegion x.lo (r.toNat - x.lo.toNat) := by
  rw [lcells_def]
  simp only [Main, SRest, DRest, StoreCells, DeclCells, LimitCell, HCells]
  ac_rfl

/-- The frame of PASS 1 at `rsp`: the map part `A` (bytes 0..23), the five fixed values, the scratch part `J`
(bytes 64..87) and the four pushed registers. -/
def FrameB (x : LArgs) (rsp : BitVec 64) (t : MachineData) (A J : SepProp) : SepProp :=
  A ∗ ((rsp + 24#64) ↦₆₄ Hb x) ∗ ((rsp + 32#64) ↦₆₄ Pb x) ∗
    ((rsp + 40#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗ ((rsp + 48#64) ↦₆₄ BitVec.ofNat 64 (nTv x)) ∗
    ((rsp + 56#64) ↦₆₄ BitVec.ofNat 64 (ntcv x)) ∗ J ∗ ((rsp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((rsp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((rsp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((rsp + 112#64) ↦₆₄ t.regs.rbx.toBitVec)

/-- The memory at a cut of PASS 1. -/
def MB (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (rsp : BitVec 64) (A J : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ FrameB x rsp t A J ∗ (LCells x rsp ∗ R)

/-- Three words of any contents. -/
def J0 (q : BitVec 64) : SepProp := memRegion (q + 64#64) 8 ∗ memRegion (q + 72#64) 8 ∗ memRegion (q + 80#64) 8

/-- The rule counter `j` in its word, the other two scratch words of any contents. -/
def Jj (q : BitVec 64) (j : Nat) : SepProp :=
  ((q + 64#64) ↦₆₄ BitVec.ofNat 64 j) ∗ memRegion (q + 72#64) 8 ∗ memRegion (q + 80#64) 8

theorem split8 (a : BitVec 64) (n : Nat) (h : n < 2 ^ 32) :
    memRegion a (n + 8) = memRegion a 8 ∗ memRegion (a + 8#64) n := by
  rw [Nat.add_comm]; exact memRegion_split a 8 n (by omega)

theorem region24 (a : BitVec 64) :
    memRegion a 24 = memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 := by
  simp only [split8 _ _ (by decide : (16 : Nat) < 2 ^ 32), split8 _ _ (by decide : (8 : Nat) < 2 ^ 32),
    BitVec.add_assoc, BitVec.reduceAdd]

theorem sat_ex3 {α β γ : Type} {P : α → β → γ → SepProp} {m : DataMem} (a : α) (b : β) (c : γ)
    (h : m ⊨ P a b c) : m ⊨ ∃∗ x : α, ∃∗ y : β, ∃∗ z : γ, P x y z := by
  obtain ⟨hh, hp, hk⟩ := h
  exact ⟨hh, ⟨a, b, c, hp⟩, hk⟩

/-! ## The cut table -/

inductive Cut | entry | m (i : Nat) | cls (i : Nat) | rl (i j : Nat) | links | out

variable [XHost]

omit [XHost] in
/-- The frame of 128 bytes below the entry's `rsp` as sixteen words. -/
theorem frame16 (a : BitVec 64) :
    memRegion a 128 = memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗
      memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8 ∗
      memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 8 ∗ memRegion (a + 64#64) 8 ∗ memRegion (a + 72#64) 8 ∗
      memRegion (a + 80#64) 8 ∗ memRegion (a + 88#64) 8 ∗ memRegion (a + 96#64) 8 ∗ memRegion (a + 104#64) 8 ∗
      memRegion (a + 112#64) 8 ∗ memRegion (a + 120#64) 8 := by
  simp only [split8 _ _ (by decide : (120 : Nat) < 2 ^ 32), split8 _ _ (by decide : (112 : Nat) < 2 ^ 32),
    split8 _ _ (by decide : (104 : Nat) < 2 ^ 32), split8 _ _ (by decide : (96 : Nat) < 2 ^ 32),
    split8 _ _ (by decide : (88 : Nat) < 2 ^ 32), split8 _ _ (by decide : (80 : Nat) < 2 ^ 32),
    split8 _ _ (by decide : (72 : Nat) < 2 ^ 32), split8 _ _ (by decide : (64 : Nat) < 2 ^ 32),
    split8 _ _ (by decide : (56 : Nat) < 2 ^ 32), split8 _ _ (by decide : (48 : Nat) < 2 ^ 32),
    split8 _ _ (by decide : (40 : Nat) < 2 ^ 32), split8 _ _ (by decide : (32 : Nat) < 2 ^ 32),
    split8 _ _ (by decide : (24 : Nat) < 2 ^ 32), split8 _ _ (by decide : (16 : Nat) < 2 ^ 32),
    split8 _ _ (by decide : (8 : Nat) < 2 ^ 32), BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
theorem subadd (r : BitVec 64) (a b c : Nat) (h : c + b = a) (ha : a < 2 ^ 64) :
    r - BitVec.ofNat 64 a + BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem frame16r (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 128) 128 = memRegion (r - 128#64) 8 ∗ memRegion (r - 120#64) 8 ∗
      memRegion (r - 112#64) 8 ∗ memRegion (r - 104#64) 8 ∗ memRegion (r - 96#64) 8 ∗ memRegion (r - 88#64) 8 ∗
      memRegion (r - 80#64) 8 ∗ memRegion (r - 72#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 56#64) 8 ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗
      memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [frame16, subadd r 128 8 120 rfl (by decide), subadd r 128 16 112 rfl (by decide),
    subadd r 128 24 104 rfl (by decide), subadd r 128 32 96 rfl (by decide), subadd r 128 40 88 rfl (by decide),
    subadd r 128 48 80 rfl (by decide), subadd r 128 56 72 rfl (by decide), subadd r 128 64 64 rfl (by decide),
    subadd r 128 72 56 rfl (by decide), subadd r 128 80 48 rfl (by decide), subadd r 128 88 40 rfl (by decide),
    subadd r 128 96 32 rfl (by decide), subadd r 128 104 24 rfl (by decide), subadd r 128 112 16 rfl (by decide),
    subadd r 128 120 8 rfl (by decide)]

omit [XHost] in
theorem zx16 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 w)) = BitVec.ofNat 64 (w.toNat % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem zx16_sh (w : BitVec 64) (k : Nat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> k))) =
      BitVec.ofNat 64 (w.toNat / 2 ^ k % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have : w.toNat / 2 ^ k % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
theorem q_add (r : BitVec 64) (k c : Nat) (h : c + k = 120) :
    r - 120#64 + BitVec.ofNat 64 k = r - BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem q_top (r : BitVec 64) : r - 120#64 + 120#64 = r := by
  rw [BitVec.sub_add_cancel]

omit [XHost] in
theorem q_ret (r : BitVec 64) : r - 120#64 - BitVec.ofNat 64 8 = r - 128#64 := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem gN_lt' {i : Nat} {x : Name} (h : gN gH i = some x) : i < cBIH := by
  refine Nat.lt_of_not_le fun hi => ?_
  have hn : ¬ i < cBIH := Nat.not_lt.mpr hi
  have e : rdS gH i = none := by delta rdS; simp only [hn, ↓reduceIte]
  have e2 : gN gH i = none := by delta gN; rw [e]
  rw [e2] at h; cases h

omit [XHost] in
theorem membersWords_take_le : ∀ (l : List CInfoH) (k : Nat), membersWords (l.take k) ≤ membersWords l
  | [], _ => by simp
  | m :: ms, 0 => by
    have e0 : membersWords [] = 0 := rfl
    simp [e0]
  | m :: ms, k + 1 => by
    have e : ∀ l, membersWords (m :: l) = ciWords m + membersWords l := fun _ => rfl
    simp only [List.take_succ_cons, e]
    have := membersWords_take_le ms k; omega

omit [XHost] in
/-- A REC pin record has at most two rules (M6's `recG`). -/
theorem pin_nr_le {st : Store} {hs : List (BitVec 32)} (hP : PinsOK st hs) {b : Nat} {c : ConstantInfo}
    (h : recG gH b = some c) (h3 : sl hs b = 3) : sl hs (b + 9) ≤ 2 := by
  delta recG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none, Option.ite_none_right_eq_some] at h
  obtain ⟨kind, hk, nm, hnm, ty, hty, p, hp, -, lps, hlps, h⟩ := h
  have hk' : sl hs b = kind := hP.raw hk
  have e3 : kind = 3 := by omega
  subst e3
  simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨mi, hmi, rp, hrp, k, hkk, nr, hnr, hle, -⟩ := h
  have e : sl hs (b + 9) = nr := hP.raw hnr
  omega

omit [XHost] in
theorem lat_idx (a : BitVec 64) (v : Nat) (hv : v < 2 ^ 32) :
    a + BitVec.setWidth 64 (BitVec.ofNat 32 v) * 8#64 = a + BitVec.ofNat 64 (8 * v) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem ofNat_add3 (a : BitVec 64) (b c : Nat) :
    a + BitVec.ofNat 64 b + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (b + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem sw_ofNat32_toNat {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem sw_toNat32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  have := v.isLt
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem sw32_ofNat (c : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 c) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem beq32 {a : Nat} {v : BitVec 32} (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a == v) = (a == v.toNat) := by
  by_cases h : a = v.toNat
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ v := by
      intro he; apply h; rw [← he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

omit [XHost] in
theorem eq32 {a : Nat} {v : BitVec 32} (ha : a < 2 ^ 32) (h : BitVec.ofNat 32 a = v) : a = v.toNat := by
  rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

omit [XHost] in
theorem isk_key (w : Nat) :
    (BitVec.ofNat 32 w &&& 256#32 == 0#32) = decide (w / 256 % 2 = 0) := by
  have e : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  rw [e, BitVec.and_twoPow, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : w / 256 % 2 = 0
  · have h' : ¬ (w / 2 ^ 8 % 2 = 1) := by omega
    simp [h, h']
  · have h' : w / 2 ^ 8 % 2 = 1 := by omega
    simp [h, h']
    decide

omit [XHost] in
/-- `xorl %eax,%eax; testl $256, (%rbx); setne %al`, read as a u32: bit 8 of the low half. -/
theorem isk_val (w : Nat) :
    BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 (!(BitVec.ofNat 32 w &&& 256#32 == 0#32)).toNat)) =
      BitVec.ofNat 32 (w / 256 % 2) := by
  rw [isk_key w]
  by_cases h : w / 256 % 2 = 0
  · rw [h]; simp only [decide_true, Bool.not_true]; rfl
  · have h1 : w / 256 % 2 = 1 := by omega
    rw [h1]; simp only [show ¬ ((1 : Nat) = 0) by decide, decide_false, Bool.not_false]; rfl

omit [XHost] in
theorem isKM_u32 (ws : List (BitVec 64)) (m : Nat) : isKM ws m = u32At ws m 0 / 256 % 2 := by
  simp only [isKM, u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

omit [XHost] in
theorem ne32 {v : BitVec 32} {c : Nat} (hc : c < 2 ^ 32) (h : (v == BitVec.ofNat 32 c) = false) : v.toNat ≠ c := by
  intro e; apply beq_eq_false_iff_ne.mp h; apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [XHost] in
theorem eqc32 {v : BitVec 32} {c : Nat} (hc : c < 2 ^ 32) (h : v = BitVec.ofNat 32 c) : v.toNat = c := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [XHost] in
theorem ofNat_succ64 (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A member that fails: `pinListM` is false. -/
theorem no_of {x : LArgs} {i : Nat} (hi : i < x.n)
    (h : memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i) = false) :
    pinListM x.st x.d.bw x.o x.hs x.r0 x.n = false := by
  have e : pinListM x.st x.d.bw x.o x.hs x.r0 x.n = ((ntcv x + cntR (hw x) == x.n &&
      (List.range x.n).all fun i => memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i)) &&
      pass2M x.st x.d.bw x.o x.hs x.r0 x.n) := rfl
  have ha : ((List.range x.n).all fun i =>
      memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i)) = false := by
    rw [Bool.eq_false_iff]; intro hall; rw [all_range_iff] at hall; rw [hall i hi] at h; cases h
  rw [e, ha]; simp

set_option hygiene false in
macro "pl_no " h:term : tactic => `(tactic| (
    xcut .out
    · exact ⟨hsp, hr14, hr15, by first | exact hdf | rfl, hkept,
        by show (0#64 : BitVec 64) = _; rw [no_of hin2 $h]; rfl⟩
    · rw [mb_open _ _ _ _ _ _ _ hq8, region24]; simp only [FrameB, J0, Main]; rw [← h14s, ← h15s]; xsep hm
    all_goals omega))

/-- The memory of a loop head, opened for stepping (`q` its `rsp`, the call's return cell split off). -/
theorem mb_open (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : BitVec 64) (A J : SepProp)
    (h : x.lo.toNat + 8 ≤ q.toNat) :
    MB x R ra t q A J = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ FrameB x q t A J ∗
      ((Main x x.S x.B ∗ (memRegion x.lo ((q - BitVec.ofNat 64 8).toNat - x.lo.toNat) ∗
        memRegion (q - BitVec.ofNat 64 8) 8)) ∗ R) := by
  rw [MB, lcells_main, stack_split x.lo q 8 h]

omit [XHost] in
theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [XHost] in
theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro he; have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact h this
    simp [h, this]

omit [XHost] in
theorem rsp_q {t s : MachineData} (h : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64)
    (hlo : 128 ≤ t.regs.rsp.toBitVec.toNat) : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 := by
  rw [h]; have := t.regs.rsp.toBitVec.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

end ConLecheX86.Prove.F9.PinList
