import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota

/-- `LL.regs` and the segment's two facts: 8-aligned, shorter than 2^64 bytes. -/
def LL.regsA (live : Store → Handle → Prop) (σ : RState) (x : LL) (t : MachineData) : Prop :=
  LL.regs live σ x t ∧ x.base.toNat % 8 = 0 ∧ 8 * x.ws.length ≤ 2 ^ 64

section Forms

variable [XHost]

def sigLLA (live : Store → Handle → Prop) (nd : Nat) : ISig LL Bool where
  regs := LL.regsA live
  res := resB
  xcells x := x.base ↦₆₄* x.ws
  xacc x := RdOK x.base (8 * x.ws.length)
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := 48 + nd

variable (T : TierI)

end Forms

/-! ## The u32 read inside a word list -/

private theorem addr_at' {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

/-- A 32-bit load at a 4-aligned byte offset of a word list (either half of a word). -/
theorem MemRd.u32_of_words_aux {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hal : (ea - a).toNat % 4 = 0) (hoff : (ea - a).toNat / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32
      (((ws.getD ((ea - a).toNat / 8) 0#64) >>> (8 * ((ea - a).toNat % 8))).setWidth 32) := by
  have hw : (ea - a).toNat % 8 + Width.W32.bytes ≤ 8 := by
    show (ea - a).toNat % 8 + 4 ≤ 8; omega
  rw [addr_at' (rfl : (ea - a).toNat = (ea - a).toNat)]
  rw [words_cell a ws _ hoff, sepConj_assoc] at h
  have e : (((ws.getD ((ea - a).toNat / 8) 0#64) >>> (8 * ((ea - a).toNat % 8))).setWidth 32) =
      (((ws.getD ((a + BitVec.ofNat 64 (8 * ((ea - a).toNat / 8)) + BitVec.ofNat 64 ((ea - a).toNat % 8) -
        a).toNat / 8) 0#64) >>> (8 * ((a + BitVec.ofNat 64 (8 * ((ea - a).toNat / 8)) +
          BitVec.ofNat 64 ((ea - a).toNat % 8) - a).toNat % 8))).setWidth 32) := by
    rw [← addr_at' (rfl : (ea - a).toNat = (ea - a).toNat)]
  rw [← e, ← wordOfBytes_bytesW64 _ _ _ hw]
  exact MemRd.of_pts64_at h hw

/-- **A 32-bit load at the byte offset `off` (4-aligned) of a word list**, in the form of `WordsAt`'s loads: the
offset from a hypothesis `(ea - a).toNat = off`. -/
@[xside] theorem MemRd.u32_of_words {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth 32) := by
  subst hk; exact MemRd.u32_of_words_aux h hal hoff

/-- The value the load gives, as the list's handle. -/
theorem seg_val {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Nat} {i : Nat}
    (hseg : SegList base ws a hs) (hb8 : base.toNat % 8 = 0) (hi : i < hs.length) :
    (BitVec.setWidth 64 (((ws.getD ((a - base.toNat + 4 * i) / 8) 0#64) >>>
      (8 * ((a - base.toNat + 4 * i) % 8))).setWidth 32)).toNat = hs[i] := by
  obtain ⟨hne, hv⟩ := hseg
  obtain ⟨hba, hal, -⟩ := hne (List.ne_nil_of_length_pos (by omega))
  have hk := hv i hi
  rw [← hk]
  have e1 : (a - base.toNat + 4 * i) / 8 = ((a - base.toNat) / 4 + i) / 2 := by omega
  have e2 : 8 * ((a - base.toNat + 4 * i) % 8) = 32 * (((a - base.toNat) / 4 + i) % 2) := by omega
  rw [e1, e2]
  simp only [segU32, BitVec.toNat_setWidth]
  have := Nat.mod_lt ((ws.getD (((a - base.toNat) / 4 + i) / 2) 0#64 >>> (32 * (((a - base.toNat) / 4 + i) % 2))).toNat)
    (show 0 < 2 ^ 32 by decide)
  omega

/-- The offset of the list's cell `i` is 4-aligned. -/
theorem seg_al {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Nat} {i : Nat}
    (hseg : SegList base ws a hs) (hb8 : base.toNat % 8 = 0) (hi : i < hs.length) :
    (a - base.toNat + 4 * i) % 4 = 0 := by
  obtain ⟨hba, hal, -⟩ := hseg.1 (List.ne_nil_of_length_pos (by omega))
  omega

/-- The list's cell `i` lies in the segment. -/
theorem seg_in {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Nat} {i : Nat}
    (hseg : SegList base ws a hs) (hi : i < hs.length) : (a - base.toNat + 4 * i) / 8 < ws.length := by
  obtain ⟨hba, -, hin⟩ := hseg.1 (List.ne_nil_of_length_pos (by omega))
  omega

/-- The u32 handle of a list is below `2^32`. -/
theorem seg_lt {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Nat} {i : Nat}
    (hseg : SegList base ws a hs) (hi : i < hs.length) : hs[i] < 2 ^ 32 := by
  rw [← hseg.2 i hi]; unfold segU32; exact Nat.mod_lt _ (by decide)

/-- The address of the list's cell `i` from the segment's base (`rbx = a`, `r13 = i`). -/
theorem seg_off {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Nat} {i : Nat} {r j : BitVec 64}
    (hseg : SegList base ws a hs) (hw : 8 * ws.length ≤ 2 ^ 64) (hi : i < hs.length) (hr : r.toNat = a)
    (hj : j.toNat = i) :
    (r + j * 4#64 - base).toNat = a - base.toNat + 4 * i := by
  obtain ⟨hne, -⟩ := hseg
  obtain ⟨hba, -, hin⟩ := hne (List.ne_nil_of_length_pos (by omega))
  have hb := base.isLt
  have hrl := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr, hj]
  have h1 : i * 4 % 2 ^ 64 = 4 * i := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1]
  by_cases hc : a + 4 * i < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc]; omega
  · rw [show (a + 4 * i) % 2 ^ 64 = a + 4 * i - 2 ^ 64 by omega]; omega

end ConLecheX86.Prove.F11.Iota
