import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.Store.MkLamCode
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.BinRet
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.BinLemmas
import ConLecheX86.Hand.F2.HdrBin5
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenHit2
import X86WP.Loop.Tactic
import X86WP.Heap.FieldBytes

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC mkLamC bin_exh bin_ret bin_slot_facts)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat
  sw32_of_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots wrap1_toNat)

/-! ## The 64-bit compare of a probe -/

/-- Units `h+1`, `h+2` read as ONE 64-bit word (a probe's `cmpq %r9, 4(..)`, `u64At`) are the key `pack f a`
exactly when they are `f` and `a` (`f < 2 ^ 32`). -/
theorem u64At_key_iff {us : List (BitVec 32)} {h f a : Nat} (hf : f < 2 ^ 32) :
    u64At us (h + 1) = pack f a ↔
      (us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 a) := by
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · rw [← WordsU.u64At_lo us (h + 1), he, pack_loU]
    · rw [show h + 2 = h + 1 + 1 by omega, ← WordsU.u64At_hi us (h + 1), he, pack_hiU hf]
  · rintro ⟨h1, h2⟩
    exact u64At_eq_packU h1 h2 hf

/-- The 64-bit compare of a probe with the key failed: the slot's node is not `lam f a` as the compare reads it. -/
theorem notApp_of_ne64 {us : List (BitVec 32)} {h f a : Nat} {r : BitVec 64} (hr : r = pack f a)
    (hf : f < 2 ^ 32) (hne : (u64At us (h + 1) == r) = false) : NotApp us h f a := by
  rintro ⟨h1, h2⟩
  rw [(u64At_key_iff (us := us) (h := h) (a := a) hf).2 ⟨h1, h2⟩, hr] at hne
  simp at hne

/-! ## The header unit of a new binder node, as the miss block computes it -/

/-- The height class of the new header as the miss block computes it: the masked height field of the child with
the larger low half, plus one class by a 16-bit add whose carry means "saturated", then the saturation cell. -/
def hdrH3 (x y : BitVec 32) : BitVec 32 :=
  if decide (65536 ≤ 4096 + (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true then y
      else x) &&& 61440#32)).toNat) = true then 61440#32
  else BitVec.setWidth 32 ((BitVec.setWidth 64 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true then y
      else x) &&& 61440#32)).replaceLow (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true
      then y else x) &&& 61440#32) + 4096#16))

theorem hdrH3_eq (x y : BitVec 32) : hdrH3 x y = hdrC x y := by
  have hH : (61440#32).toNat = 61440 := by decide
  have ex : (x &&& 61440#32).toNat = 4096 * (x.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hp : x.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hq : y.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold hdrH3 hdrC
  rw [ConLecheX86.F2.Prove.Store.MkApp.hdrH_eq]
  dsimp only
  have hm : ∃ j, j < 16 ∧
      (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32).toNat =
        4096 * j := by
    split
    · exact ⟨_, hq, ey⟩
    · exact ⟨_, hp, ex⟩
  obtain ⟨j, hj, ej⟩ := hm
  generalize (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32
    else x &&& 61440#32) = a at ej ⊢
  have e16 : (BitVec.setWidth 16 a).toNat = 4096 * j := by
    rw [BitVec.toNat_setWidth, ej]; omega
  have ec : (a + 4096#32).toNat = 4096 * (j + 1) := by
    rw [BitVec.toNat_add, ej]; simp only [BitVec.toNat_ofNat]; omega
  rw [e16]
  by_cases h15 : j = 15
  · subst h15
    have : (61440#32).ult (a + 4096#32) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, ec, hH]; omega
    simp [this]
  · have hd : decide (65536 ≤ 4096 + 4096 * j) = false := by
      rw [decide_eq_false_iff_not]; omega
    have hn : (61440#32).ult (a + 4096#32) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, ec, hH]; omega
    rw [hd, hn]
    simp only [Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_replaceLow _ _ (by decide), ec, BitVec.toNat_add, e16]
    simp only [BitVec.toNat_setWidth, ej, X86WP.Heap.fld, BitVec.toNat_ofNat]
    have e1 : (4096 * j + 4096 % 2 ^ 16) % 2 ^ 16 = 4096 * (j + 1) := by omega
    have e2 : 4096 * j % 2 ^ 64 / 2 ^ 16 % 2 ^ (64 - 16) = 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 4096 * j < 2 ^ 64)]
      rw [Nat.div_eq_of_lt (by omega : 4096 * j < 2 ^ 16)]
    rw [e1, e2]
    omega

theorem rng3_eq (y : BitVec 32) :
    (if BitVec.ult (y - 65536#32) 4294836224#32 = false then y else y - 65536#32) =
      (if BitVec.ult y 4294901760#32 = false then y
        else if BitVec.ult y 65536#32 = true then y else y - 65536#32) := by
  have hy := y.isLt
  have hs : (y - 65536#32).toNat = (2 ^ 32 - 65536 + y.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
  by_cases h1 : y.toNat < 65536
  · have c1 : BitVec.ult (y - 65536#32) 4294836224#32 = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hs]; simp only [BitVec.toNat_ofNat]; omega
    have c2 : BitVec.ult y 4294901760#32 = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat]; omega
    have c3 : BitVec.ult y 65536#32 = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat]; omega
    rw [c1, c2, c3]; simp
  · by_cases h2 : y.toNat < 4294901760
    · have c1 : BitVec.ult (y - 65536#32) 4294836224#32 = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, hs]; simp only [BitVec.toNat_ofNat]; omega
      have c2 : BitVec.ult y 4294901760#32 = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat]; omega
      have c3 : BitVec.ult y 65536#32 = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
      rw [c1, c2, c3]; simp
    · have c1 : BitVec.ult (y - 65536#32) 4294836224#32 = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hs]; simp only [BitVec.toNat_ofNat]; omega
      have c2 : BitVec.ult y 4294901760#32 = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
      rw [c1, c2]; simp

/-- `leal -65536(%r10), %r11d` on a zero-extended 32-bit `y`: the low half of the 64-bit difference. -/
theorem lea_sub32 (y : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 y - 65536#64) = y - 65536#32 := by
  apply BitVec.eq_of_toNat_eq
  have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The second child's header unit `y` less one range step (`0x10000`) modulo `2^32`, kept as `y` when the
subtraction borrows (`y < 0x10000`: range 0) or when `y ≥ 0xFFFF0000` (range saturated): its high half is the
saturating predecessor of `y`'s range. -/
theorem predL_toNat (y : BitVec 32) :
    (if BitVec.ult y 4294901760#32 = false then y
      else if BitVec.ult y 65536#32 = true then y else y - 65536#32).toNat / 65536 =
      lbrPred (y.toNat / 65536 % 65536) := by
  have hy := y.isLt
  unfold lbrPred satLbr
  have e : y.toNat / 65536 % 65536 = y.toNat / 65536 := Nat.mod_eq_of_lt (by omega)
  rw [e]
  by_cases h1 : y.toNat < 4294901760
  · have c1 : BitVec.ult y 4294901760#32 = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    rw [c1]
    simp only [Bool.true_eq_false, ite_false]
    by_cases h2 : y.toNat < 65536
    · have c2 : BitVec.ult y 65536#32 = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
      rw [ite_eq_left c2]
      split <;> omega
    · have c2 : BitVec.ult y 65536#32 = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
      rw [c2]
      simp only [Bool.false_eq_true, ite_false]
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      split <;> omega
  · have c1 : BitVec.ult y 4294901760#32 = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    rw [ite_eq_left c1]
    split <;> omega

/-- The larger, as 32-bit words, of `P` and `x` has as high half the larger of the two high halves. -/
theorem maxL_toNat (x P : BitVec 32) :
    (if BitVec.ult P x = true then x else P).toNat / 65536 = max (x.toNat / 65536 % 65536) (P.toNat / 65536) := by
  have hx := x.isLt
  have hP := P.isLt
  have e : x.toNat / 65536 % 65536 = x.toNat / 65536 := Nat.mod_eq_of_lt (by omega)
  rw [e]
  split
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
    rw [Nat.max_def]; split <;> omega
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
    rw [Nat.max_def]; split <;> omega

/-- The range half the miss block leaves in `r11`: `max(range x, satPred(range y))`. -/
theorem rangeL_toNat (x y : BitVec 32) :
    (if BitVec.ult (if BitVec.ult y 4294901760#32 = false then y
        else if BitVec.ult y 65536#32 = true then y else y - 65536#32) x = true then x
      else if BitVec.ult y 4294901760#32 = false then y
        else if BitVec.ult y 65536#32 = true then y else y - 65536#32).toNat / 65536 =
      max (x.toNat / 65536 % 65536) (lbrPred (y.toNat / 65536 % 65536)) := by
  rw [maxL_toNat, predL_toNat]

theorem hdrL3_gen (tg : Nat) (htg : tg < 8) (x y P : BitVec 32)
    (hP : P.toNat / 65536 = max (x.toNat / 65536 % 65536) (lbrPred (y.toNat / 65536 % 65536))) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 P).replaceLow
      (BitVec.setWidth 16 (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) + BitVec.setWidth 64 (hdrH3 x y) +
        BitVec.ofNat 64 tg))) = ConLecheX86.Hand.F2.HdrBin5.hdrBin5 (BitVec.ofNat 32 tg) x y := by
  have hm : max (x.toNat / 65536 % 65536) (lbrPred (y.toNat / 65536 % 65536)) < 65536 := by
    have h1 : x.toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have h2 := lbrPred_lt (Nat.mod_lt (y.toNat / 65536) (by decide : 0 < 65536))
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat x y
  have htg' : (BitVec.ofNat 32 tg).toNat = tg := by rw [BitVec.toNat_ofNat]; omega
  have hR := ConLecheX86.Hand.F2.HdrMask5.word_toNat5 x y (hdrRB x y) (hdrC x y) (BitVec.ofNat 32 tg) (hdrRB_toNat x y) hm ec hk (by omega)
  rw [zext_toNat, htg'] at hR
  have e : ConLecheX86.Hand.F2.HdrBin5.hdrBin5 (BitVec.ofNat 32 tg) x y =
      (((x ||| y) &&& 3840#32 ||| hdrRB x y) ||| hdrC x y) ||| BitVec.ofNat 32 tg := rfl
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [hR, hdrH3_eq]
  have hF : ((x ||| y) &&& 3840#32).toNat = 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) := by
    rw [BitVec.toNat_and, BitVec.toNat_or]
    have h3840 : (3840#32).toNat = (2 ^ 4 - 1) <<< 8 := by decide
    rw [h3840, and_mask]
    omega
  have hg : (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  generalize (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4 = g at hF hg ⊢
  have hS : (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) + BitVec.setWidth 64 (hdrC x y) +
      BitVec.ofNat 64 tg).toNat = 256 * g + 4096 * k + tg := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hF, ec, BitVec.toNat_ofNat]
    omega
  have hPl := P.isLt
  rw [BitVec.toNat_setWidth, toNat_replaceLow _ _ (by decide), BitVec.toNat_setWidth, hS,
    BitVec.toNat_setWidth]
  simp only [X86WP.Heap.fld]
  have e1 : (256 * g + 4096 * k + tg) % 2 ^ 16 = 256 * g + 4096 * k + tg := Nat.mod_eq_of_lt (by omega)
  have e2 : P.toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ (64 - 16) = P.toNat / 65536 := by
    rw [Nat.mod_eq_of_lt (by omega : P.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, hP]
  omega

/-- The header unit of a new binder node with tag `tg`, in the form the symbolic run of the miss block leaves in
memory, is `hdrBin5` (mask `0xF00`). -/
theorem hdrL3_fold (tg : Nat) (htg : tg < 8) (x y : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64
      (if BitVec.ult (if BitVec.ult y 4294901760#32 = false then y
          else if BitVec.ult y 65536#32 = true then y else y - 65536#32) x = true then x
        else if BitVec.ult y 4294901760#32 = false then y
          else if BitVec.ult y 65536#32 = true then y else y - 65536#32)).replaceLow
      (BitVec.setWidth 16 (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) + BitVec.setWidth 64
        (if decide (65536 ≤ 4096 + (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult
            (BitVec.setWidth 16 y) = true then y else x) &&& 61440#32)).toNat) = true then 61440#32
          else BitVec.setWidth 32 ((BitVec.setWidth 64 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true
            then y else x) &&& 61440#32)).replaceLow (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult
            (BitVec.setWidth 16 y) = true then y else x) &&& 61440#32) + 4096#16))) +
        BitVec.ofNat 64 tg))) = ConLecheX86.Hand.F2.HdrBin5.hdrBin5 (BitVec.ofNat 32 tg) x y :=
  hdrL3_gen tg htg x y _ (rangeL_toNat x y)

theorem home_rdx_n (t : HotImg) (k : BitVec 64) (hlg : t.lg ≤ 56) :
    (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * k) * (BitVec.ofNat 64 t.n).unsigned) >>> 64)).toNat
      = t.home k := by
  rw [X86WP.mul_hi_eq]
  have hn : t.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hlg
  have hl : t.n < 2 ^ 64 := by omega
  have hk := (11400714819323198485#64 * k).isLt
  have hm : (11400714819323198485#64 * k).toNat * t.n < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_le hk (by omega) (by decide)
  have hd : (11400714819323198485#64 * k).toNat * t.n / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 hm
  have key : ∀ a : Nat, a * 2 ^ t.lg / 2 ^ 64 = a / 2 ^ (64 - t.lg) := fun a => by
    rw [show (2 : Nat) ^ 64 = 2 ^ (64 - t.lg) * 2 ^ t.lg by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hd]
  exact key _

variable [XHost]

theorem mkLamC_pre (x : Args) (t : MachineData) :
    mkLamC.pre x t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := rfl

/-- The slot the probe is at after `d` steps. -/
abbrev slotAt (x : Args) (d : Nat) : Nat := x.img.tlam.walk (x.img.tlam.home x.k) d

inductive Cut | entry | probe (d : Nat) | pn (d : Nat) | miss (d : Nat)

/-- What holds at a probe of slot `d`: every earlier probe met an occupied slot whose node is not `lam t b` as the
compare reads it (units h+1, h+2: `NotApp`). -/
def ProbeRegs (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧
  s.regs.r9.toBitVec = x.k ∧ s.regs.r8.toBitVec = x.img.tlam.base ∧
  s.regs.rdx.toBitVec.toNat = slotAt x d ∧ d < x.img.tlam.n ∧
  ∀ e, e < d → x.img.tlam.slot (slotAt x e) ≠ 0 ∧ NotApp x.img.us (x.img.tlam.slot (slotAt x e)) x.f x.a

/-- The access facts at a cut: the store's bytes at the registers `r15`/`r14`, the return cell. -/
def CutAcc (x : Args) (s : MachineData) : Prop :=
  StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "st_mk_lam" | .probe _ => "st_mk_lam__probe" | .pn _ => "st_mk_lam__pn"
      | .miss _ => "st_mk_lam__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkLamC.args x s ∧ mkLamC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe d => fun s => ProbeRegs x t d s ∧ CutAcc x s
    | .pn d => fun s => ProbeRegs x t d s ∧ d + 1 < x.img.tlam.n ∧
        (x.img.tlam.slot (slotAt x d) ≠ 0 ∧ NotApp x.img.us (x.img.tlam.slot (slotAt x d)) x.f x.a) ∧ CutAcc x s
    | .miss d => fun s => ProbeRegs x t d s ∧ x.img.tlam.slot (slotAt x d) = 0 ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkLamC.pre x t.noMem ∗ R))
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => x.img.tlam.n - d
    | .pn d => fun _ => x.img.tlam.n - (d + 1)
    | .miss _ => fun _ => 0

/-- `shlq $32, %rsi; leaq (%rsi,%rdi), %r9` is the key `pack f a`: the shifted second child has zero low bits. -/
theorem key_regs_add {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 + x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64)]
  omega

/-- The second child shifted up by 32 bits (`shlq $32, %rsi`). -/
theorem shl32_toNat {y : BitVec 64} {a : Nat} (hy : y.toNat = a) (ha : a < 2 ^ 32) :
    (y <<< 32).toNat = a * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, hy, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

/-- The second child shifted back (`shrq $32, %rsi`). -/
theorem shr32_toNat {y : BitVec 64} {a : Nat} (hy : y.toNat = a * 2 ^ 32) : (y >>> 32).toNat = a := by
  rw [BitVec.toNat_ushiftRight, hy, Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkLamC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkLamC_pre]
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  obtain ⟨-, -, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨-, -, ha32⟩ := kid_facts2 hok had
  have hkey := key_regs_add hdi hsi hf32 ha32
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  xrun hk
  xcut (.probe 0)
  · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, shl32_toNat hsi ha32, hkey, rfl, ?_, Nat.two_pow_pos _,
      fun e he => absurd he (Nat.not_lt_zero e)⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
    show (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 +
        s.regs.rdi.toBitVec)) * (BitVec.ofNat 64 x.img.tlam.n).unsigned) >>> 64)).toNat =
        x.img.tlam.walk (x.img.tlam.home x.k) 0
    rw [hkey, home_rdx_n _ _ hok.tlam.lg_le]
    unfold HotImg.walk
    rw [Nat.add_zero, Nat.mod_eq_of_lt (HotImg.home_lt _ _ hok.tlam.lg_pos hok.tlam.lg_le)]
  · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
    xsep hm
  · show x.img.tlam.n - 0 < 2 ^ 64
    omega

omit [XHost] in
/-- The probe count after an occupied slot that is not the node: the chain has an empty slot further on. -/
theorem next_lt' {x : Args} (hok : StoreImgOK2 x.st x.img) {d : Nat}
    (hprev : ∀ e, e < d → x.img.tlam.slot (slotAt x e) ≠ 0) (hnz : x.img.tlam.slot (slotAt x d) ≠ 0) :
    d + 1 < x.img.tlam.n := by
  refine Nat.lt_of_not_le fun hc => ?_
  obtain ⟨de, hde, hz⟩ := hok.tlam.exists_empty (x.img.tlam.home x.k)
  rcases Nat.lt_or_ge de d with h | h
  · exact hprev de h hz
  · have : de = d := by omega
    subst this; exact hnz hz

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := bin_slot_facts .lam hok (by omega)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tlam.n) := by rw [hr8]; exact hwL
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : slotAt x d < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tlam.slots.length = x.img.tlam.n := hok.tlam.len
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  have hi : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = slotAt x d := by
    rw [BitVec.toNat_mul, hrax]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3' : (x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hi]; exact hsl _ hwl
  generalize hv : x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = v at hv3'
  have hv3 : (BitVec.setWidth 64 v).toNat + 3 ≤ x.img.us.length := by
    rw [zext_toNat]; exact hv3'
  have hslot : x.img.tlam.slot (slotAt x d) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hi]; rfl
  xstep
  ·
    have hz : x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = 0#32 := by assumption
    rw [hv] at hz
    rw [hv]
    xrun hk
    xcut (.miss d)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, ?_, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < x.img.tlam.n - d
      omega
  ·
    have hnz : (x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false := by
      assumption
    rw [hv] at hnz
    rw [hv]
    xrun hk
    ·
      have hne : (u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
      have hnz' : x.img.tlam.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      have hne' : NotApp x.img.us (x.img.tlam.slot (slotAt x d)) x.f x.a := by
        rw [hslot]; exact notApp_of_ne64 hdx hf32 hne
      have hd1 : d + 1 < x.img.tlam.n := next_lt' hok (fun e he => (hprev e he).1) hnz'
      xcut (.pn d)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hd1, ⟨hnz', hne'⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
      · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8] at hm
        xsep hm
      · show x.img.tlam.n - (d + 1) < x.img.tlam.n - d
        omega

    ·
      have hu : u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) = s.regs.r9.toBitVec := by assumption
      have hnz' : x.img.tlam.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      xend
      rw [hdx] at hu
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
      rw [← hslot] at h1 h2
      have hv : x.st.node? (x.img.tlam.slot (slotAt x d)) = some (.e (.lam x.f x.a)) :=
        HotOK.hit_bin2 .lam hok.wf hok.arena hok.tlam hwl hnz' hf32 ha32 h1 h2
      refine bin_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow2.refl _⟩ ?_
      · show x.st.intern2 (.e (.lam x.f x.a)) =
          some ((BitVec.setWidth 64 (v)).toNat, x.st)
        rw [← hslot]; exact intern2_hit hok.wf hv
      · show m ⊨ _
        simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm
set_option maxHeartbeats 4000000 in
theorem r_pn {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamC.Outcome 0 x R ra t) (.pn d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax0, hd0, hprev0⟩, hd, hcur, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := bin_slot_facts .lam hok (by omega)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tlam.n) := by rw [hr8]; exact hwL
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl0 : slotAt x d < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tlam.slots.length = x.img.tlam.n := hok.tlam.len
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  have hprev : ∀ e, e < d + 1 →
      x.img.tlam.slot (slotAt x e) ≠ 0 ∧ NotApp x.img.us (x.img.tlam.slot (slotAt x e)) x.f x.a := by
    intro e he
    rcases Nat.lt_or_ge e d with h | h
    · exact hprev0 e h
    · have : e = d := by omega
      subst this; exact hcur
  xstep
  xstep
  have hrax : ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tlam.n - 1)).toNat = slotAt x (d + 1) := by
    show ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (2 ^ x.img.tlam.lg - 1)).toNat =
      (x.img.tlam.home x.k + (d + 1)) % x.img.tlam.n
    rw [wrap1_toNat hrax0 hwl0 hok.tlam.lg_le]
    show ((x.img.tlam.home x.k + d) % x.img.tlam.n + 1) % x.img.tlam.n = _
    rw [Nat.mod_add_mod, Nat.add_assoc]
  generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tlam.n - 1) = r at hrax ⊢
  have hwl : slotAt x (d + 1) < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hi : (r * 4#64).toNat / 4 = slotAt x (d + 1) := by
    rw [BitVec.toNat_mul, hrax]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3' : (x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hi]; exact hsl _ hwl
  generalize hv : x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32 = v at hv3'
  have hv3 : (BitVec.setWidth 64 v).toNat + 3 ≤ x.img.us.length := by
    rw [zext_toNat]; exact hv3'
  have hslot : x.img.tlam.slot (slotAt x (d + 1)) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hi]; rfl
  xstep
  ·
    have hz : x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32 = 0#32 := by assumption
    rw [hv] at hz
    rw [hv]
    xrun hk
    xcut (.miss (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, ?_, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < x.img.tlam.n - (d + 1)
      omega
  ·
    have hnz : (x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32 == 0#32) = false := by
      assumption
    rw [hv] at hnz
    rw [hv]
    xrun hk
    ·
      have hne : (u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) ==
          s.regs.r9.toBitVec) = false := by assumption
      have hnz' : x.img.tlam.slot (slotAt x (d + 1)) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      have hne' : NotApp x.img.us (x.img.tlam.slot (slotAt x (d + 1))) x.f x.a := by
        rw [hslot]; exact notApp_of_ne64 hdx hf32 hne
      have hd2 : d + 1 + 1 < x.img.tlam.n := next_lt' hok (fun e he => (hprev e he).1) hnz'
      xcut (.pn (d + 1))
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hd2, ⟨hnz', hne'⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
      · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8] at hm
        xsep hm
      · show x.img.tlam.n - (d + 1 + 1) < x.img.tlam.n - (d + 1)
        omega
    ·
      have hu : u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) =
          s.regs.r9.toBitVec := by assumption
      have hnz' : x.img.tlam.slot (slotAt x (d + 1)) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      xend
      rw [hdx] at hu
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
      rw [← hslot] at h1 h2
      have hv : x.st.node? (x.img.tlam.slot (slotAt x (d + 1))) = some (.e (.lam x.f x.a)) :=
        HotOK.hit_bin2 .lam hok.wf hok.arena hok.tlam hwl hnz' hf32 ha32 h1 h2
      refine bin_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow2.refl _⟩ ?_
      · show x.st.intern2 (.e (.lam x.f x.a)) =
          some ((BitVec.setWidth 64 (v)).toNat, x.st)
        rw [← hslot]; exact intern2_hit hok.wf hv
      · show m ⊨ _
        simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm

/-- `HotImg.n` of a record written out field by field: `2 ^ lg`. -/
theorem n_mk {b : BitVec 64} {l c m : Nat} {sl : List (BitVec 32)} : (HotImg.mk b l c m sl).n = 2 ^ l := rfl

/-- The miss block's `subq $1` on T_LAM's room word `limit - count`, when room is left: the room after the put. -/
theorem room_sub1 {L C : Nat} (h : C < L) (h2 : L < 2 ^ 64) :
    BitVec.ofNat 64 (L - C) - 1#64 = BitVec.ofNat 64 (L - (C + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The miss block's `jb` not taken: the room word `limit - count` is not zero, so `count < limit`. -/
theorem room_pos {L C : Nat} (h : (BitVec.ofNat 64 (L - C)).ult 1#64 = false) (h2 : L < 2 ^ 64) : C < L := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  have : (1#64).toNat = 1 := by decide
  omega

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hz', hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tlam.n) := by rw [hr8]; exact hwL
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : slotAt x d < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tlam.slots.length = x.img.tlam.n := hok.tlam.len
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  have hi : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = slotAt x d := by
    rw [BitVec.toNat_mul, hrax]; simp only [BitVec.toNat_ofNat]
    omega
  xstep
  xstep
  generalize hA : s.regs.rsi.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := hA ▸ shr32_toNat hsi
  clear hA
  simp only [n_mk]
  xrun hk
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact bin_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact bin_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 (x.img.tlam.limit - x.img.tlam.count)).ult 1#64 = false := by
      assumption
    have hl := hok.tlam.limit_lt
    have hlim : x.img.tlam.count < x.img.tlam.limit := room_pos hcnt (by omega)
    have hroom : (BitVec.ofNat 64 (x.img.limit - 3)).ult (BitVec.ofNat 64 x.img.top) = false := by
      assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have htop3 : x.img.top + 3 ≤ x.img.us.length := by
      have hl := hok.wf2.top_le
      have hc := hok.wf2.cap_le
      have h2 := hok.wf2.top_two
      have ht := hok.top
      have hli := hok.limit
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
      omega
    xrun hk
    xend
    have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
      rw [BitVec.toNat_ofNat]; omega
    rw [lea_sub32, rng3_eq] at hm
    rw [hdx, pack_loU, pack_hiU hf32, hdi, hA', htopN, hdrL3_fold 6 (by decide), hi,
      sw32_ofNat (show x.img.top < 2 ^ 32 by omega),
      ofNat_add_ofNat, hr8, hsp,
      hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, room_sub1 hlim (by omega)] at hm
    have hmiss := HotOK.miss_bin2 .lam hok.wf hok.arena hok.tlam hf32 ha32 hz' (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by rw [← hok.top, ← hok.limit]; omega
    obtain ⟨st', hmk, hok'⟩ := StoreImgOK2.miss_bin .lam (by decide) hok hfd had hmiss hroom' hd hz'
      (fun e he => (hprev e he).1) hlim (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_ok hok.arena hfd had)
      (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_fvr _ _ _)
    refine bin_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.missBin _ _ _ _ _ _⟩ ?_
    · show x.st.intern2 (.e (.lam x.f x.a)) = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]
      exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells, missImgBin2, Bin.setTbl2, Bin.tbl2, HotImg.put_n, put_base,
        put_lg, put_count, put_limit, put_slots, n_mk, BitVec.ofNat_eq_ofNat]
      xsep hm

/-- **`st_mk_lam` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the four regions. -/
theorem mkLam_meets_code {k : Nat} (hk : XInfixAt code k) :
    mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hdi, hsi⟩ := hargs
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .probe d => r_probe hk x R ra t d hok hfd had
         | .pn d => r_pn hk x R ra t d hok hfd had
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hfd, had, hdi, hsi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version9.fn.st_mk_lam := by rfl

/-- **`st_mk_lam` meets its contract at the text.** The code the reader reads from the text's `st_mk_lam`, placed
anywhere in any host program, meets `mkLamC`: for every store image that stands for an M1 store (`StoreImgOK2`)
and every two decodable children `t`, `b`, the call returns with the System V registers kept and `rax` = the
handle `h` with `Store.mkLam2 t b = some (h, st')`, the image of `st'` in memory (`StoreImgOK2 st' img'`, old units
kept: `Grow2`), nothing outside the arena, T_LAM and the state words changed; or it ends at `cl_exhausted` (T_LAM
at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_lam_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_lam k) :
    mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  mkLam_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.MkLam
