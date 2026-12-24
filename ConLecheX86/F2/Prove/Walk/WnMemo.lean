import ConLecheX86.F2.Prove.Walk.WnC

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The key and its place -/

theorem keyN_toNat {e d N : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hN : N < 2 ^ 16) :
    (keyN e d N).toNat = e + d * 2 ^ 32 + N * 2 ^ 48 := by
  unfold keyN
  rw [BitVec.toNat_ofNat]
  omega

theorem keyN_inj {e d N e' d' N' : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hN : N < 2 ^ 16) (he' : e' < 2 ^ 32) (hd' : d' < 2 ^ 16) (hN' : N' < 2 ^ 16)
    (h : keyN e d N = keyN e' d' N') : e = e' ∧ d = d' ∧ N = N' := by
  have := congrArg BitVec.toNat h
  rw [keyN_toNat he hd hN, keyN_toNat he' hd' hN'] at this
  exact ⟨by omega, by omega, by omega⟩

/-- `leaq (%r13,%rdi), %rdx`: the key. -/
theorem keyN_add {r13 rdi : BitVec 64} {e d N : Nat} (h13 : r13 = keyN 0 d N) (hdi : rdi.toNat = e) : r13 + rdi = keyN e d N := by
  subst h13
  apply BitVec.eq_of_toNat_eq
  unfold keyN
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hdi]
  omega

/-- One binder deeper: the word 3648 added to `r13`. -/
theorem keyN_deeper (d N : Nat) : keyN 0 d N + 4294967296#64 = keyN 0 (d + 1) N := by
  apply BitVec.eq_of_toNat_eq
  unfold keyN
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- And back. -/
theorem keyN_back (d N : Nat) : keyN 0 (d + 1) N - 4294967296#64 = keyN 0 d N := by
  rw [← keyN_deeper, BitVec.add_sub_cancel]

/-- The number and a depth put together again: `N << 16` from its cell, the depth into the low half, 32 bits up. -/
theorem keyN_again {d N : Nat} (hd : d < 2 ^ 16) (hN : N < 2 ^ 16) {rbp : BitVec 64} (hb : rbp.toNat = d) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536)) ||| rbp) <<< 32 = keyN 0 d N := by
  apply BitVec.eq_of_toNat_eq
  rw [keyN_toNat (by decide) hd hN, BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hb,
    Nat.mod_eq_of_lt (by omega : N * 65536 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : N * 65536 < 2 ^ 64), show N * 65536 = 2 ^ 16 * N by omega,
    ← Nat.two_pow_add_eq_or_of_lt hd, Nat.shiftLeft_eq]
  omega

/-- The same at the edge, where the depth in `rbp` is one more: `leaq -1(%r13,%rbp)`. -/
theorem keyN_edge {d N : Nat} (hd : d < 2 ^ 16) (hN : N < 2 ^ 16) {rbp : BitVec 64} (hb : rbp.toNat = d + 1) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536)) + rbp - 1#64) <<< 32 = keyN 0 d N := by
  apply BitVec.eq_of_toNat_eq
  rw [keyN_toNat (by decide) hd hN, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, hb,
    Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The byte offset of the key's place, in 32 bits as the text masks it. -/
theorem slotN_off (key : BitVec 64) :
    (BitVec.setWidth 32 ((key * BitVec.ofInt 64 (-1640531535)) >>> 26) &&& 2097136#32).toNat = 16 * slotN key := by
  unfold slotN wnSlots
  generalize key * BitVec.ofInt 64 (-1640531535) = x
  rw [BitVec.toNat_and, show (2097136#32).toNat = (2 ^ 17 - 1) <<< 4 by decide, and_mask, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-! ## The place -/

/-- The table behind a put: the key, and the answer's low half in the second word. -/
def nPut (wn : List (BitVec 64)) (j : Nat) (key : BitVec 64) (res : BitVec 32) : List (BitVec 64) :=
  (wn.set (2 * j) key).set (2 * j + 1) (putW ((wn.set (2 * j) key).getD (2 * j + 1) 0#64) 0 .W32 res)

theorem length_nPut (wn : List (BitVec 64)) (j : Nat) (key : BitVec 64) (res : BitVec 32) : (nPut wn j key res).length = wn.length := by
  simp only [nPut, List.length_set]

theorem getD_set' (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64) :
    (l.set i v).getD j 0#64 = if i = j ∧ i < l.length then v else l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem nKey_put {wn : List (BitVec 64)} (hl : wn.length = wnWords) {j i : Nat} (hj : j < wnSlots) (key : BitVec 64) (res : BitVec 32) :
    nKey (nPut wn j key res) i = if i = j then key else nKey wn i := by
  unfold nKey nPut
  have h1 : 2 * j < wn.length := by rw [hl]; unfold wnWords; omega
  rw [getD_set', ite_eq_right (by omega), getD_set']
  by_cases h : i = j
  · subst h; rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem nRes_put_self {wn : List (BitVec 64)} (hl : wn.length = wnWords) {j : Nat} (hj : j < wnSlots) (key : BitVec 64) (res : BitVec 32) :
    nRes (nPut wn j key res) j = res := by
  unfold nRes nPut
  have h1 : 2 * j + 1 < (wn.set (2 * j) key).length := by rw [List.length_set, hl]; unfold wnWords; omega
  rw [getD_set', ite_eq_left ⟨rfl, h1⟩]
  exact lo_putW0 _ _

theorem nRes_put_ne {wn : List (BitVec 64)} {j i : Nat} (h : i ≠ j) (key : BitVec 64) (res : BitVec 32) :
    nRes (nPut wn j key res) i = nRes wn i := by
  unfold nRes nPut
  rw [getD_set', ite_eq_right (by omega), getD_set', ite_eq_right (by omega)]

/-! ## The hit -/

/-! ## A larger store, and the put -/

/-- **The memo of the running walk at a larger store.** -/
theorem NInv.ext {As : Array Expr} {args : Array Handle} {n B : Nat} (hn : n ≤ args.size) {st st' : Store} {N : Nat} {wn : List (BitVec 64)}
    (h : NInv args n B st N wn) (hwf : st.WF) (ha : ArgsDec st args As) (hwf' : st'.WF) (hx : Ext st st') : NInv args n B st' N wn := by
  intro j hj e d hk he hd
  obtain ⟨h1, h2, h3, h4⟩ := h j hj e d hk he hd
  obtain ⟨E, hE, hb⟩ := h2
  exact ⟨h1, ⟨E, decodeE_ext hx hE, hb⟩, by rw [lbrCut_ext hx hE]; exact h3,
    ConLecheX86.F2.Prove.Walk.StableAt.ext hn (Nat.le_refl _) hwf ha hE h4 hwf' hx⟩

/-- A put with the running number keeps the counter above every slot. -/
theorem NFresh.put {N : Nat} {wn : List (BitVec 64)} (h : NFresh N wn) (hl : wn.length = wnWords) (hN : N < 2 ^ 16) {e d : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16)
    (res : BitVec 32) : NFresh N (nPut wn (slotN (keyN e d N)) (keyN e d N) res) := by
  intro j hj
  rw [nKey_put hl (slotN_lt _)]
  by_cases hjs : j = slotN (keyN e d N)
  · rw [ite_eq_left hjs, keyN_toNat he hd hN]; omega
  · rw [ite_eq_right hjs]; exact h j hj

/-- The empty table carries no number. -/
theorem NFresh.clear (N : Nat) : NFresh N (List.replicate wnWords 0#64) := by
  intro j hj
  unfold nKey
  have h : (List.replicate wnWords (0#64 : BitVec 64)).getD (2 * j) 0#64 = 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [h]
  exact Nat.zero_le N

theorem NumOK.clear : NumOK ⟨1, 0, List.replicate wnWords 0#64⟩ :=
  ⟨by decide, by decide, List.length_replicate, NFresh.clear 1⟩

/-- The counter's state behind a put. -/
def NumSt.put (c : NumSt) (e d : Nat) (res : BitVec 32) : NumSt := { c with wn := nPut c.wn (slotN (keyN e d c.num)) (keyN e d c.num) res }

theorem NumOK.put {c : NumSt} (h : NumOK c) {e d : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (res : BitVec 32) : NumOK (c.put e d res) :=
  ⟨h.num, h.old, (length_nPut _ _ _ _).trans h.len, h.fresh.put h.len h.num he hd res⟩

/-- **A walk begins** with the next number. -/
theorem NumOK.next {c : NumSt} (h : NumOK c) (hN : c.num + 1 < 2 ^ 16) : NumOK { c with num := c.num + 1 } :=
  ⟨hN, Nat.le_succ_of_le h.old, h.len, fun j hj => Nat.le_succ_of_le (h.fresh j hj)⟩

/-- The older table's clause of a new walk says nothing: its generation is still to be taken. -/
theorem OldOK.start {args : Array Handle} {n : Nat} {st : Store} {c : NumSt} {gen : BitVec 32} {ws : List (BitVec 64)} (h : c.old < c.num) :
    OldOK args n st c gen ws := fun e => absurd e (Nat.ne_of_lt h)

/-- **The older table at a larger store.** -/
theorem OldOK.ext {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) {st st' : Store} {c : NumSt} {gen : BitVec 32} {ws : List (BitVec 64)}
    (h : OldOK args n st c gen ws) (hwf : st.WF2) (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') : OldOK args n st' c gen ws :=
  fun e => GoM.memoInv_ext hn (h e) hwf ha hwf' hx

end ConLecheX86.F2.Prove.Walk.Wn
