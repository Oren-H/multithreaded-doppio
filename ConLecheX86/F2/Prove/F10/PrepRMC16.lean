import ConLecheX86.F2.Prove.F10.PrepRAC16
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
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

omit [XHost] in
theorem rm_addr (rsi r12 : BitVec 64) (p c : Nat) (h : rsi = r12 + BitVec.ofNat 64 (8 * p))
    (hp : 8 * p + c < 2 ^ 64) :
    (rsi + BitVec.ofNat 64 c - r12).toNat = 8 * p + c := by
  rw [h]
  have e : r12 + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 c - r12 = BitVec.ofNat 64 (8 * p + c) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (8 * p) = D; generalize BitVec.ofNat 64 c = C; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]

omit [XHost] in
theorem rm_addr0 (rsi r12 : BitVec 64) (p : Nat) (h : rsi = r12 + BitVec.ofNat 64 (8 * p))
    (hp : 8 * p < 2 ^ 64) :
    (rsi - r12).toNat = 8 * p := by
  rw [h]
  have e : r12 + BitVec.ofNat 64 (8 * p) - r12 = BitVec.ofNat 64 (8 * p) := by
    generalize BitVec.ofNat 64 (8 * p) = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]

omit [XHost] in
theorem rm_flagBits_some (f : ConLeche.IndFlags) : flagBits (some f) = 256 + 512 * f.isImpredicative.toNat +
    1024 * f.isK.toNat + 2048 * f.hasProjections.toNat + 4096 * f.hasEta.toNat + 8192 * f.hasLargeElim.toNat :=
  rfl

omit [XHost] in
theorem rm_flagBits (f) : flagBits f % 256 = 0 := by
  cases f with
  | none => rfl
  | some f => rw [rm_flagBits_some]; lia

omit [XHost] in
theorem rm_mem_name {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    (ws.getD (p + 1) 0#64).toNat % 2 ^ 32 = m.cv.name := by
  cases m with
  | indInfo cvF2 capsF2 => exact h.2.2.1.1
  | ctorInfo cvF2 nP nF T => exact h.2.1.1
  | recInfo cvF2 major pre isK rulesF2 => exact h.2.1.1
  | _ => exact (h : False).elim

omit [XHost] in
theorem rm_mem_words {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    ciWords m = if (ws.getD p 0#64).toNat % 256 = 3 then 4 + 2 * ((ws.getD (p + 2) 0#64).toNat / 2 ^ 32)
      else 4 := by
  cases m with
  | indInfo cvF2 capsF2 =>
    have h0 := h.1; have hf := rm_flagBits capsF2.flags
    rw [if_neg (by lia)]; rfl
  | ctorInfo cvF2 nP nF T =>
    have h0 := h.1
    rw [if_neg (by lia)]; rfl
  | recInfo cvF2 major pre isK rulesF2 =>
    have h0 := h.1; have h2 := h.2.2.1
    rw [if_pos (by lia), h2]; rfl
  | _ => exact (h : False).elim

omit [XHost] in
theorem rm_nm_next (blk : List CInfoH) (nm : List Handle)
    (hnm : nm = (blk.take nm.length).map (·.cv.name)) (hlt : nm.length < blk.length) :
    nm ++ [blk[nm.length].cv.name] =
      (blk.take (nm ++ [blk[nm.length].cv.name]).length).map (·.cv.name) := by
  rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlt, List.map_append, ← hnm]
  rfl

omit [XHost] in
theorem rm_step_next (keys : List Handle) (ds : List DeclH) (cs : List (BitVec 32)) (r F n : Nat)
    (nm : List Handle) (hlen : 5 ≤ cs.length) (hr6 : 5 ≤ r) (hr : r + 1 < 2 ^ 32) (hkl : keys.length = 5)
    (hfl : ∀ k < 5, (F = k + 1 ↔ keys[k]? = some n))
    (hpk : ∀ k < 5, (cs.getD k 0#32).toNat = pickIn keys ds (r - 5) nm k) :
    ∀ k < 5, ((stepT cs F r).getD k 0#32).toNat = pickIn keys ds (r - 5) (nm ++ [n]) k := by
  obtain ⟨i, rfl⟩ : ∃ i, r = 5 + i := ⟨r - 5, by lia⟩
  have e1 : 5 + i - 5 = i := by lia
  rw [e1] at hpk ⊢
  exact stepT_ok keys ds i nm n cs F hlen (by lia) hpk (fun k hk => by
      rw [hfl k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]
      simp)

omit [XHost] in
theorem rm_done (keys : List Handle) (ds : List DeclH) (cs : List (BitVec 32)) (r : Nat) (blk : List CInfoH)
    (nP : Nat) (nm : List Handle) (hd0 : ds[r - 5]? = some (.indDecl blk nP))
    (hnm : nm = blk.map (·.cv.name)) (hr6 : 5 ≤ r)
    (hpk : ∀ k < 5, (cs.getD k 0#32).toNat = pickIn keys ds (r - 5) nm k) :
    ∀ k < 5, (cs.getD k 0#32).toNat = pickAt keys ds (r + 1 - 5) k := by
  obtain ⟨hi, hdi⟩ := List.getElem?_eq_some_iff.mp hd0
  intro k hk
  have e : r + 1 - 5 = r - 5 + 1 := by lia
  rw [hpk k hk, e, ← pickIn_done _ _ _ _ hi, hdi, hnm]
  rfl

omit [XHost] in
theorem rm_kind_eq (w : BitVec 64) (h : BitVec.setWidth 8 w = 3#8) : w.toNat % 256 = 3 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth] at this
  simpa using this

omit [XHost] in
theorem rm_kind_ne (w : BitVec 64) (h : (BitVec.setWidth 8 w == 3#8) = false) : ¬ w.toNat % 256 = 3 := by
  intro h3
  have e : BitVec.setWidth 8 w = 3#8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; simpa using h3
  rw [e] at h; simp at h

omit [XHost] in
theorem rm_rax (w2 : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w2 >>> 32)) * 2#64 + 4#64).toNat = 4 + 2 * (w2.toNat / 2 ^ 32) := by
  have hq : w2.toNat / 2 ^ 32 < 2 ^ 32 := by have := w2.isLt; lia
  have t : (BitVec.setWidth 64 (BitVec.setWidth 32 (w2 >>> 32))).toNat = w2.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by lia)]
  rw [BitVec.toNat_add, BitVec.toNat_mul, t, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem rm_dec (r : BitVec 64) (h : r.toNat ≠ 0) : (r - 1#64).toNat = r.toNat - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; lia

omit [XHost] in
theorem rm_sub (a b : BitVec 64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; have := a.isLt; have := b.isLt; lia

omit [XHost] in
theorem rm_rsi_next (rsi r12 bb rax : BitVec 64) (p W : Nat) (hrsi : rsi = r12 + BitVec.ofNat 64 (8 * p))
    (h12 : r12 = bb) (hax : rax.toNat = W) (hb : 8 * (p + W) < 2 ^ 64) :
    rsi + rax * 8#64 = bb + BitVec.ofNat 64 (8 * (p + W)) := by
  subst hrsi h12
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hax]
  lia

omit [XHost] in
theorem rm_rsi4 (rsi r12 bb : BitVec 64) (p : Nat) (hrsi : rsi = r12 + BitVec.ofNat 64 (8 * p))
    (h12 : r12 = bb) (hb : 8 * (p + 4) < 2 ^ 64) :
    rsi + 32#64 = bb + BitVec.ofNat 64 (8 * (p + 4)) := by
  subst hrsi h12
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

set_option hygiene false in
macro "rm_leaf " cs:term:max : tactic => `(tactic| (
  simp only [a0, a20, j0, j20, j20m, Nat.reduceMul] at hkind hjb ⊢
  first
  | (have hK := rm_kind_eq _ hkind
     have hWv : ciWords blk[nm.length] = 4 + 2 * ((x.d.bw.getD (p + 2) 0#64).toNat / 2 ^ 32) := by
       rw [hW, if_pos hK]
     simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, rm_rax] at hjb
     xcut (.aMem $cs blk (nm ++ [n]))
     · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
         ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, hr6, hrN, ⟨hl6, hd6⟩, hnx,
         ⟨nP, hd0⟩, hnm', ?_, ?_, hb18, ⟨p + ciWords blk[nm.length], ?_, ?_, ?_, ?_⟩⟩
       · simp only [List.length_append, List.length_singleton]; omega
       · rw [rm_dec _ hz2]; simp only [List.length_append, List.length_singleton]; omega
       · rw [hWv]; exact rm_rsi_next _ _ _ _ p _ hrsi h12 (rm_rax _) (by omega)
       · rw [hWv]; omega
       · rw [rm_sub _ _ (by rw [rm_rax]; omega), rm_rax, hWv]; omega
       · simp only [List.length_append, List.length_singleton]; exact hmems'
     · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
       rw [← h9, ← h11, ← h12]
       xnormt
       xsep hm
     · rw [rm_dec _ hz2]; omega)
  | (have hK := rm_kind_ne _ hkind
     have hWv : ciWords blk[nm.length] = 4 := by rw [hW, if_neg hK]
     xcut (.aMem $cs blk (nm ++ [n]))
     · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
         ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, hr6, hrN, ⟨hl6, hd6⟩, hnx,
         ⟨nP, hd0⟩, hnm', ?_, ?_, hb18, ⟨p + ciWords blk[nm.length], ?_, ?_, ?_, ?_⟩⟩
       · simp only [List.length_append, List.length_singleton]; omega
       · rw [rm_dec _ hz2]; simp only [List.length_append, List.length_singleton]; omega
       · rw [hWv]; exact rm_rsi4 _ _ _ p hrsi h12 (by omega)
       · rw [hWv]; omega
       · rw [rm_sub _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, hWv]; omega
       · simp only [List.length_append, List.length_singleton]; exact hmems'
     · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
       rw [← h9, ← h11, ← h12]
       xnormt
       xsep hm
     · rw [rm_dec _ hz2]; omega)))

end ConLecheX86.F2.Prove.F10.PrepareC16
