-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F10.PrepCutsC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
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

/-! ## Pass B on the model's side -/

omit [XHost] in
theorem rb_mapM_len {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → l'.length = l.length
  | [], l', h => by
    rw [List.mapM_nil] at h; cases h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => rw [hfa] at h; cases h
    | ok b =>
      cases hl : l.mapM f with
      | error e => rw [hfa, hl] at h; cases h
      | ok bs =>
        rw [hfa, hl] at h
        cases h
        simp [rb_mapM_len f l bs hl]

omit [XHost] in
theorem rb_picks_len {H : HoistSpec} (x : Args H) (hpre5 : x.pre.size = 5)
    (hkeys : keysH x.pre.toList = .ok x.keys) : (picks x).length = 5 := by
  simp only [picks, picksH, List.length_map]
  rw [rb_mapM_len _ _ _ hkeys, Array.length_toList, hpre5]

omit [XHost] in
theorem rb_cellsB_length {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (n : Nat)
    (h : 5 + (restIdx (sel x) n).length ≤ cs.length) : (cellsB x cs n).length = cs.length := by
  simp only [cellsB, restC, List.length_append, List.length_take, List.length_map, List.length_drop]; omega

omit [XHost] in
theorem rb_cellsB_skip {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (n : Nat)
    (h : (sel x).contains n = true) : cellsB x cs (n + 1) = cellsB x cs n := by
  simp only [cellsB, restC, restIdx_succ, h, ite_true, List.append_nil]

omit [XHost] in
theorem rb_cellsB_add {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (n : Nat)
    (h : (sel x).contains n = false) (hl : 5 + (restIdx (sel x) n).length < cs.length) :
    cellsB x cs (n + 1) =
      (cellsB x cs n).set (5 + (restIdx (sel x) n).length) (BitVec.ofNat 32 (5 + n)) := by
  have hd : cs.drop (5 + (restIdx (sel x) n).length) =
      cs[5 + (restIdx (sel x) n).length] :: cs.drop (5 + (restIdx (sel x) n).length + 1) :=
    List.drop_eq_getElem_cons hl
  have h6 : (cs.take 5).length = 5 := by rw [List.length_take]; omega
  have hA : (cs.take 5 ++ (restIdx (sel x) n).map (BitVec.ofNat 32)).length =
      5 + (restIdx (sel x) n).length := by
    simp only [List.length_append, h6, List.length_map]
  simp only [cellsB, restC, restIdx_succ, h, Bool.false_eq_true, ite_false, List.map_append, List.map_cons,
    List.map_nil, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  rw [hd, ← List.append_assoc, List.set_append_right _ _ (Nat.le_of_eq hA), hA, Nat.sub_self,
    List.set_cons_zero, List.append_assoc, List.singleton_append, Nat.add_assoc]

omit [XHost] in
theorem rb_picked {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hpk : PickOK x cs) {k q : Nat}
    (hk : k < 5) (h : (cs.getD k 0#32).toNat = q + 1) (hq : 5 ≤ q) : (sel x).contains (q - 5) = true := by
  have e := hpk k hk
  rw [h] at e
  cases hp : (picks x)[k]? with
  | none => rw [hp] at e; simp [enc] at e
  | some o =>
    cases o with
    | none => rw [hp] at e; simp [enc] at e
    | some i =>
      rw [hp] at e
      simp only [Option.getD_some, enc] at e
      have hi : i = q - 5 := by omega
      subst hi
      have hm : some (q - 5) ∈ picks x := List.mem_of_getElem? hp
      simp only [sel, List.contains_iff_mem, List.mem_filterMap, id]
      exact ⟨_, hm, rfl⟩

omit [XHost] in
theorem rb_notpicked {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hpk : PickOK x cs)
    (hlen5 : (picks x).length = 5) {q : Nat} (hq : 5 ≤ q) (hall : ∀ k < 5, (cs.getD k 0#32).toNat ≠ q + 1) :
    (sel x).contains (q - 5) = false := by
  cases hc : (sel x).contains (q - 5) with
  | false => rfl
  | true =>
    exfalso
    simp only [sel, List.contains_iff_mem, List.mem_filterMap, id] at hc
    obtain ⟨a, ha, hae⟩ := hc
    subst hae
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem ha
    have e := hpk k (by omega)
    rw [List.getElem?_eq_getElem hk, hkv] at e
    simp only [Option.getD_some, enc] at e
    exact hall k (by omega) (by omega)

/-! ## Machine words -/

omit [XHost] in
theorem rb_eq32 {r a : BitVec 64} {v : BitVec 32} (hr : r.toNat = v.toNat) (ha : a.toNat + 1 < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.setWidth 32 (a + 1#64)) : v.toNat = a.toNat + 1 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hr] at this
  have := v.isLt
  omega

omit [XHost] in
theorem rb_ne32 {r a : BitVec 64} {v : BitVec 32} (hr : r.toNat = v.toNat)
    (h : (BitVec.setWidth 32 r == BitVec.setWidth 32 (a + 1#64)) = false) : v.toNat ≠ a.toNat + 1 := by
  intro hv
  have : BitVec.setWidth 32 r = BitVec.setWidth 32 (a + 1#64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hr]
    have := v.isLt
    omega
  rw [this] at h; simp at h

omit [XHost] in
theorem rb_idx4 (r : BitVec 64) (h : r.toNat < 2 ^ 62) : (r * 4#64).toNat / 4 = r.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem rb_cellsF_zero {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) :
    cellsF x cs 0 = cellsB x cs x.ds.size := by
  simp [cellsF, cellsB, mOf]

omit [XHost] in
theorem rb_neN {a r : BitVec 64} {n : Nat} (hr : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (h : (a == r) = false) : a.toNat ≠ n := by
  intro he; apply (beq_eq_false_iff_ne.mp h); rw [hr]; apply BitVec.eq_of_toNat_eq
  rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [XHost] in
theorem rb_succ64 (r : BitVec 64) (h : r.toNat < 2 ^ 62) : (r + 1#64).toNat = r.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem rb_rest_skip {H : HoistSpec} (x : Args H) (n : Nat) (h : (sel x).contains n = true) :
    (restIdx (sel x) (n + 1)).length = (restIdx (sel x) n).length := by
  simp only [restIdx_succ, h, ite_true, List.append_nil]

omit [XHost] in
theorem rb_rest_add {H : HoistSpec} (x : Args H) (n : Nat) (h : (sel x).contains n = false) :
    (restIdx (sel x) (n + 1)).length = (restIdx (sel x) n).length + 1 := by
  simp only [restIdx_succ, h, Bool.false_eq_true, ite_false, List.length_append, List.length_singleton]

set_option hygiene false in
macro "rb_next" : tactic => `(tactic| (
  have hq1 : (s.regs.rax.toBitVec + 1#64).toNat - 5 = (s.regs.rax.toBitVec.toNat - 5) + 1 := by
    rw [rb_succ64 _ (by omega)]; omega
  xcut (.bRec cs)
  · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
      ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h10, h11, h8, hb0, hb1, hb2, hb3, hb4⟩, ⟨hlen, hdrop⟩,
      hpk, hcol, ?_, ?_, ?_⟩
    · rw [rb_succ64 _ (by omega)]; omega
    · rw [rb_succ64 _ (by omega)]; omega
    · rw [hq1, rb_rest_skip x _ hc]; exact hrdx
  · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
    rw [hq1, rb_cellsB_skip x cs _ hc, ← h11]
    xnormt
    xsep hm
  · rw [rb_succ64 _ (by omega)]; omega))

end ConLecheX86.F2.Prove.F10.PrepareC16
