import ConLecheX86.F2.Prove.F10.PrepCutsC16
import ConLecheX86.F2.Prove.F10.PrepRCC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

/-! ## Decoding record `r` -/

omit [XHost] in
theorem rec_of {H : HoistSpec} (x : Args H) (hds : DeclsOK (x.pre ++ x.ds) x.d) (hpre5 : x.pre.size = 5)
    {r : Nat} (hr6 : 5 ≤ r) (hrN : r < x.d.n) :
    ∃ d0, x.ds.toList[r - 5]? = some d0 ∧ RecAt x.d.dw x.d.bw x.d.top r d0 := by
  have hsz := hds.size
  have hsa : (x.pre ++ x.ds).size = x.pre.size + x.ds.size := Array.size_append
  have hr : r < (x.pre ++ x.ds).size := by lia
  have h := hds.recs r hr
  rw [Array.getElem_append_right (by lia)] at h
  refine ⟨_, ?_, h⟩
  have hl : r - 5 < x.ds.toList.length := by rw [Array.length_toList]; lia
  rw [List.getElem?_eq_getElem hl]
  congr 1
  simp only [Array.getElem_toList]
  congr 1
  lia

omit [XHost] in
theorem flat_names {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {d : DeclH}
    (h : DeclAt ws top w0 w1 w2 w3 d) (ht : declTag d ≠ 6) : namesH d = [w1.toNat % 2 ^ 32] := by
  cases d with
  | axiomDecl cvF2 => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | defnDecl cvF2 v hh => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | thmDecl cvF2 v => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | opaqueDecl cvF2 v => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | quotDecl k cvF2 => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | indDecl b nP => exact absurd rfl ht

omit [XHost] in
theorem ind_block {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {d : DeclH}
    (h : DeclAt ws top w0 w1 w2 w3 d) (ht : declTag d = 6) :
    ∃ blk nP, d = .indDecl blk nP ∧ BlockAt ws top w3.toNat blk := by
  cases d with
  | indDecl b nP => exact ⟨b, nP, rfl, h.2.2.1⟩
  | _ => simp [declTag] at ht

omit [XHost] in
theorem tag_ne (w : BitVec 64) (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == 6#32) = false) :
    w.toNat % 256 ≠ 6 := by
  intro he
  have : BitVec.setWidth 32 (BitVec.setWidth 8 w) = 6#32 :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia)
  simp [this] at h

omit [XHost] in
theorem tag_eq (w : BitVec 64) (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = 6#32) : w.toNat % 256 = 6 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  lia

theorem addr4 (a : BitVec 64) (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a).toNat = 4 * n + c := by
  have e : a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a = BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem ra_flag (us : List (BitVec 32)) (n : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD (n + 5) 0#32)) &&& 31#32) =
      BitVec.ofNat 32 (nflag us n) := by
  apply BitVec.eq_of_toNat_eq
  rw [nflag_eq_text, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

omit [XHost] in
theorem ra_ja (F : Nat) (hF : F < 32) (h : (4#32).ult (BitVec.ofNat 32 F - 1#32) = false) : 1 ≤ F ∧ F ≤ 5 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h
  lia

omit [XHost] in
theorem ra_ja_t (F : Nat) (hF : F < 32) (h : (4#32).ult (BitVec.ofNat 32 F - 1#32) = true) : ¬(1 ≤ F ∧ F ≤ 5) := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h
  lia

omit [XHost] in
theorem ra_rcx (F : Nat) (h1 : 1 ≤ F) (h6 : F ≤ 5) :
    BitVec.setWidth 64 (BitVec.ofNat 32 F - 1#32) = BitVec.ofNat 64 (F - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  lia

omit [XHost] in
theorem ra_stepT_skip (cs : List (BitVec 32)) (f r : Nat) (h : ¬(1 ≤ f ∧ f ≤ 5)) : stepT cs f r = cs := by
  unfold stepT; split
  · rename_i hc; exact absurd ⟨hc.1, hc.2.1⟩ h
  · rfl

omit [XHost] in
theorem ra_stepT_full (cs : List (BitVec 32)) (f r : Nat) (h : cs.getD (f - 1) 0#32 ≠ 0#32) :
    stepT cs f r = cs := by
  unfold stepT; split
  · rename_i hc; exact absurd hc.2.2 h
  · rfl

omit [XHost] in
theorem ra_stepT_set (cs : List (BitVec 32)) (f r : Nat) (h1 : 1 ≤ f) (h6 : f ≤ 5) (h0 : cs.getD (f - 1) 0#32 = 0#32) :
    stepT cs f r = cs.set (f - 1) (BitVec.ofNat 32 (r + 1)) := by
  unfold stepT; rw [if_pos ⟨h1, h6, h0⟩]

omit [XHost] in
theorem ra_keys_len {H : HoistSpec} (x : Args H) (hpre5 : x.pre.size = 5)
    (hkeys : keysH x.pre.toList = .ok x.keys) : x.keys.length = 5 := by
  rw [rc_mapM_len _ _ _ hkeys, Array.length_toList, hpre5]

omit [XHost] in
/-- Pass A's step over a record that declares one name `n` with flag number `F`. -/
theorem ra_flat_next (keys : List Handle) (ds : List DeclH) (cs : List (BitVec 32)) (r F n : Nat) (d0 : DeclH)
    (hlen : 5 ≤ cs.length) (hr6 : 5 ≤ r) (hr : r + 1 < 2 ^ 32)
    (hd0 : ds[r - 5]? = some d0) (hnames : namesH d0 = [n]) (hkl : keys.length = 5)
    (hfl : ∀ k < 5, (F = k + 1 ↔ keys[k]? = some n))
    (hpk : ∀ k < 5, (cs.getD k 0#32).toNat = pickAt keys ds (r - 5) k) :
    ∀ k < 5, ((stepT cs F r).getD k 0#32).toNat = pickAt keys ds (r + 1 - 5) k := by
  obtain ⟨i, rfl⟩ : ∃ i, r = 5 + i := ⟨r - 5, by lia⟩
  have e1 : 5 + i - 5 = i := by lia
  have e2 : 5 + i + 1 - 5 = i + 1 := by lia
  rw [e1] at hd0 hpk; rw [e2]
  obtain ⟨hi, hdi⟩ := List.getElem?_eq_some_iff.mp hd0
  intro k hk
  have := stepT_ok keys ds i [] n cs F hlen (by lia) (fun k hk => by rw [pickIn_nil]; exact hpk k hk)
    (fun k hk => by
      rw [hfl k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]
      simp) k hk
  rw [this, List.nil_append, ← hnames, ← hdi, pickIn_done _ _ _ _ hi]

omit [XHost] in
theorem ra_hdr (h : BitVec 64) (a b c : Nat) (hh : h.toNat = a + 2 ^ 16 * b + 2 ^ 32 * c) (ha : a < 2 ^ 16)
    (hb : b < 2 ^ 16) (hc : c < 2 ^ 16) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 32))) +
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 16))) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 h)))).toNat = a + b + c := by
  have t1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 32)))).toNat = c := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hh]
    have e : (a + 2 ^ 16 * b + 2 ^ 32 * c) / 2 ^ 32 = c := by lia
    rw [e, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  have t2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 16)))).toNat = b := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hh]
    have e : (a + 2 ^ 16 * b + 2 ^ 32 * c) / 2 ^ 16 % 2 ^ 16 = b := by lia
    rw [e, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  have t3 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 h))).toNat = a := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hh]
    have e : (a + 2 ^ 16 * b + 2 ^ 32 * c) % 2 ^ 16 = a := by lia
    rw [e, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  rw [BitVec.toNat_add, BitVec.toNat_add, t1, t2, t3]
  lia

omit [XHost] in
theorem ra_rsi (bb w3 : BitVec 64) (h : w3.toNat < 2 ^ 32) :
    bb + w3 * 8#64 + 8#64 = bb + BitVec.ofNat 64 (8 * (w3.toNat + 1)) := by
  have e : BitVec.ofNat 64 (8 * (w3.toNat + 1)) = w3 * 8#64 + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  rw [e, BitVec.add_assoc]

end ConLecheX86.F2.Prove.F10.PrepareC16
