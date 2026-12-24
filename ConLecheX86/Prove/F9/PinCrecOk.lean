import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86.Prove.F9.PinCvLink
import ConLecheX86.Prove.F9.PinCrecLink

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinCrec

/-! ## The found CREC as four cells -/

/-- The words of a word list around the four words `o .. o+3` of a CREC. -/
def CRest (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) : SepProp :=
  (base ↦₆₄* ws.take o) ∗ ((base + BitVec.ofNat 64 (8 * (o + 4))) ↦₆₄* ws.drop (o + 4))

theorem crec_cells (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (h : o + 4 ≤ ws.length) :
    (base ↦₆₄* ws) =
      ((base + BitVec.ofNat 64 (8 * o)) ↦₆₄ ws.getD o 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 8#64) ↦₆₄ ws.getD (o + 1) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 24#64) ↦₆₄ ws.getD (o + 3) 0#64) ∗ CRest base ws o := by
  have e4 : (ws.drop o).take 4 = [ws.getD o 0#64, ws.getD (o + 1) 0#64, ws.getD (o + 2) 0#64,
      ws.getD (o + 3) 0#64] := by
    rw [List.drop_eq_getElem_cons (by omega : o < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 + 1 < ws.length)]
    simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : o < ws.length), List.getElem?_eq_getElem (by omega : o + 1 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 2 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 3 < ws.length), Option.getD_some]
  have hsplit : ws = ws.take o ++ ((ws.drop o).take 4 ++ ws.drop (o + 4)) := by
    rw [show List.drop (o + 4) ws = List.drop 4 (List.drop o ws) by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [WordList.words_append, WordList.words_append, e4, List.length_take, Nat.min_eq_left (by omega),
    pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil,
    SepProp.sepConj_emp]
  have a8 : base + BitVec.ofNat 64 (8 * o) + 8#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : base + BitVec.ofNat 64 (8 * o) + 16#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  have e5 : base + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * [ws.getD o 0#64, ws.getD (o + 1) 0#64,
      ws.getD (o + 2) 0#64, ws.getD (o + 3) 0#64].length) = base + BitVec.ofNat 64 (8 * (o + 4)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  rw [a8, a16, e5]
  simp only [CRest]
  ac_rfl

/-- The environment's eight state words. -/
def EnvState (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

section Region
variable [XHost]

/-! ## Arithmetic of the reads -/

omit [XHost] in
theorem sw_lo (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, fld]
  omega

omit [XHost] in
theorem sw_hi8 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64 = BitVec.ofNat 64 (8 * fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, fld,
    Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem kind_of {w : BitVec 64} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.setWidth 32 (BitVec.ofNat 64 k)) : fld w 0 8 = k := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  simp only [fld]
  omega

omit [XHost] in
theorem kind_ne {w : BitVec 64} {k : Nat} (hk : k < 256)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == BitVec.setWidth 32 (BitVec.ofNat 64 k)) = false) :
    fld w 0 8 ≠ k := by
  intro he
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  apply h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [fld] at he
  omega

omit [XHost] in
theorem code_lt (k : CK) : k.code < 256 := by cases k <;> decide

omit [XHost] in
theorem kind_eq' {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} {k : CK} {rdx : BitVec 64}
    (hcrec : CRecOK ws lim o c) (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD o 0#64)) = BitVec.setWidth 32 rdx) : ckOf c = k.code := by
  rw [← hcrec.kind]; subst hdx; exact kind_of (code_lt k) h

omit [XHost] in
theorem kind_ne' {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} {k : CK} {rdx : BitVec 64}
    (hcrec : CRecOK ws lim o c) (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD o 0#64)) == BitVec.setWidth 32 rdx) = false) :
    ckOf c ≠ k.code := by
  rw [← hcrec.kind]; subst hdx; exact kind_ne (code_lt k) h

omit [XHost] in
theorem k_ctor {k : CK} {rdx : BitVec 64} (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : BitVec.setWidth 32 rdx = 5#32) : k = .ctor := by
  subst hdx; cases k <;> first | rfl | (exfalso; revert h; decide)

omit [XHost] in
theorem k_recr {k : CK} {rdx : BitVec 64} (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : BitVec.setWidth 32 rdx = 6#32) : k = .recr := by
  subst hdx; cases k <;> first | rfl | (exfalso; revert h; decide)

omit [XHost] in
theorem k_not_cr {k : CK} {rdx : BitVec 64} (hdx : rdx = BitVec.ofNat 64 k.code)
    (h5 : (BitVec.setWidth 32 rdx == 5#32) = false) (h6 : (BitVec.setWidth 32 rdx == 6#32) = false) :
    ¬ (k = .ctor ∨ k = .recr) := by
  subst hdx; rintro (rfl | rfl) <;> revert h5 h6 <;> decide

omit [XHost] in
theorem c3_eq {rcx w : BitVec 64} {nP nF : Nat} (hcx : rcx = BitVec.ofNat 64 (nP + 2 ^ 32 * nF))
    (hP : nP < 2 ^ 32) (hF : nF < 2 ^ 32) (h : rcx = w) : w.toNat = nP + 2 ^ 32 * nF := by
  rw [← h, hcx, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem c3_ne {rcx w : BitVec 64} {nP nF : Nat} (hcx : rcx = BitVec.ofNat 64 (nP + 2 ^ 32 * nF))
    (hP : nP < 2 ^ 32) (hF : nF < 2 ^ 32) (h : (rcx == w) = false) : w.toNat ≠ nP + 2 ^ 32 * nF := by
  intro he
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  apply h
  rw [hcx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, he]; omega

omit [XHost] in
theorem rcx_pin (S : BitVec 64) (b : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * b) = (S + 8192#64) + BitVec.ofNat 64 (4 * b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-! ## The ends of the region -/

omit [XHost] in
/-- The frame of three pushes and a return cell, given back to the stack area. -/
theorem frame_close (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) (v1 v2 v3 : BitVec 64) :
    ((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-! ## The region -/

end Region

end ConLecheX86.Prove.F9.PinCrec
