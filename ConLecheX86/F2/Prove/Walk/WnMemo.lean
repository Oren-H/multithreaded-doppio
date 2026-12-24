import ConLecheX86.F2.Prove.Walk.WnC

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Kept.SlotTab
open ConLecheX86.Hand.Kept.WkTab (WkPlace wkOff)

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The key and its place -/

theorem keyN_toNat {e d N : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) :
    (keyN e d N).toNat = N * 2 ^ 48 - d * wnD + e := keyD_toNat wnD_ok he (Nat.le_of_lt_succ hd) hN1 hN

theorem keyN_inj {e d N e' d' N' : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he' : e' < 2 ^ 32) (hd' : d' < satLbr) (hN1' : 1 ≤ N')
    (hN' : N' < 2 ^ 16) (h : keyN e d N = keyN e' d' N') : e = e' ∧ d = d' ∧ N = N' :=
  keyD_inj wnD_ok he (Nat.le_of_lt_succ hd) hN1 hN he' (Nat.le_of_lt_succ hd') hN1' hN' h

/-- `leaq (%r13,%rdi), %rdx`: the key. -/
theorem keyN_add {r13 rdi : BitVec 64} {e d N : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (h13 : r13 = keyN 0 d N) (hdi : rdi.toNat = e) :
    r13 + rdi = keyN e d N := keyD_add wnD_ok he (Nat.le_of_lt_succ hd) hN1 hN h13 hdi

/-- One binder deeper: the word 3648 added to `r13`. -/
theorem keyN_deeper {d N : Nat} (hd : d + 1 < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : keyN 0 d N + ConLecheX86.Hand.Kept.wnStep = keyN 0 (d + 1) N := by
  have h := keyD_deeper wnD_ok (Nat.le_of_lt_succ hd) hN1 hN
  unfold keyN
  rw [← h, BitVec.sub_eq_add_neg]
  exact congrArg (fun z => keyD wnD 0 d N + z) (by decide)

/-- And back. -/
theorem keyN_back {d N : Nat} (hd : d + 1 < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : keyN 0 (d + 1) N - ConLecheX86.Hand.Kept.wnStep = keyN 0 d N := by
  rw [← keyN_deeper hd hN1 hN, BitVec.add_sub_cancel]

theorem keyN_again {d N : Nat} (hd : d < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {rbp : BitVec 64} (hb : rbp.toNat = d) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536)) - rbp) <<< 32 - rbp * 40503#64 = keyN 0 d N := by
  have hs : satLbr = 65535 := rfl
  have hD : wnD = 4295007799 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [keyN_toNat (by decide) hd hN1 hN, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_mul, hb, Nat.shiftLeft_eq, hD]
  simp only [BitVec.toNat_ofNat]
  lia

theorem keyN_edge {d N : Nat} (hd : d < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {rbp : BitVec 64} (hb : rbp.toNat = d + 1) (he : 65535 ≤ rbp.toNat) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (N * 65536)) - rbp) <<< 32 - 2654364105#64 - ConLecheX86.Hand.Kept.wnStep = keyN 0 d N := by
  have hs : satLbr = 65535 := rfl
  have hD : wnD = 4295007799 := rfl
  have hd' : d = 65534 := by lia
  subst hd'
  apply BitVec.eq_of_toNat_eq
  rw [keyN_toNat (by decide) hd hN1 hN, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hb, Nat.shiftLeft_eq, hD]
  simp only [BitVec.toNat_ofNat]
  lia

theorem slotN_reg (key : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (key + key) &&& 262142#32) = BitVec.ofNat 64 (2 * slotN key) := by
  unfold slotN wnSlots
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (262142#32).toNat = (2 ^ 17 - 1) <<< 1 by decide, and_mask, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := key.isLt
  lia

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

theorem nKey_put {wn : List (BitVec 64)} (hl : wn.length = wnWords) {j i : Nat} (hj : j < wnSlots) (_ : i < wnSlots) (key : BitVec 64) (res : BitVec 32) :
    nKey (nPut wn j key res) i = if i = j then key else nKey wn i := by
  unfold nKey nPut
  have h1 : 2 * j < wn.length := by rw [hl]; unfold wnWords; lia
  rw [getD_set', ite_eq_right (by lia), getD_set']
  by_cases h : i = j
  · subst h; rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left rfl]
  · rw [ite_eq_right (by lia), ite_eq_right h]

theorem nRes_put_self {wn : List (BitVec 64)} (hl : wn.length = wnWords) {j : Nat} (hj : j < wnSlots) (key : BitVec 64) (res : BitVec 32) :
    nRes (nPut wn j key res) j = res := by
  unfold nRes nPut
  have h1 : 2 * j + 1 < (wn.set (2 * j) key).length := by rw [List.length_set, hl]; unfold wnWords; lia
  rw [getD_set', ite_eq_left ⟨rfl, h1⟩]
  exact lo_putW0 _ _

theorem nRes_put_ne {wn : List (BitVec 64)} (_ : wn.length = wnWords) {j i : Nat} (_ : j < wnSlots) (_ : i < wnSlots) (h : i ≠ j) (key : BitVec 64) (res : BitVec 32) :
    nRes (nPut wn j key res) i = nRes wn i := by
  unfold nRes nPut
  rw [getD_set', ite_eq_right (by lia), getD_set', ite_eq_right (by lia)]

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

theorem NFresh.put {N : Nat} {wn : List (BitVec 64)} (h : NFresh N wn) (hl : wn.length = wnWords) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {p : Nat} (hp : p < wnSlots) {e d : Nat} (he : e < 2 ^ 32)
    (hd : d < satLbr) (res : BitVec 32) : NFresh N (nPut wn p (keyN e d N) res) := by
  intro j hj
  rw [nKey_put hl hp hj]
  by_cases hjs : j = p
  · rw [ite_eq_left hjs]; exact keyLe_keyN he hd hN1 hN
  · rw [ite_eq_right hjs]; exact h j hj

/-- The empty table carries no number. -/
theorem NFresh.clear (N : Nat) : NFresh N (List.replicate wnWords 0#64) := NFresh.zero N _

inductive Place
  | own (j : Nat)
  | far (p : Nat)

def Place.off : Place → BitVec 64
  | .own j => BitVec.ofNat 64 (2 * j)
  | .far p => wkOff p

def IsPlace : Place → Prop
  | .own j => j < wnSlots
  | .far p => WkPlace p

theorem isPlace_slot (key : BitVec 64) : IsPlace (.own (slotN key)) := slotN_lt key

def NumSt.put (c : NumSt) (i : Place) (e d : Nat) (res : BitVec 32) : NumSt :=
  match i with
  | .own j => { c with wn := nPut c.wn j (keyN e d c.num) res }
  | .far p => { c with wk := { c.wk with tab := putKA c.wk.tab p (keyN e d c.num) (ansW (aW c.wk.tab p) res) } }

theorem NumSt.put_num (c : NumSt) (i : Place) (e d : Nat) (res : BitVec 32) : (c.put i e d res).num = c.num := by cases i <;> rfl

theorem NumSt.put_old (c : NumSt) (i : Place) (e d : Nat) (res : BitVec 32) : (c.put i e d res).old = c.old := by cases i <;> rfl

/-- **A walk begins** with the next number. -/
theorem NumOK.next {c : NumSt} (h : NumOK c) (hN : c.num + 1 < 2 ^ 16) : NumOK { c with num := c.num + 1 } :=
  ⟨hN, Nat.le_succ_of_le h.old, h.len, fun j hj => (h.fresh j hj).mono (Nat.le_succ _), h.wk.mono (Nat.le_succ _)⟩

/-- The older table's clause of a new walk says nothing: its generation is still to be taken. -/
theorem OldOK.start {args : Array Handle} {n : Nat} {st : Store} {c : NumSt} {gen : BitVec 32} {ws : List (BitVec 64)} (h : c.old < c.num) :
    OldOK args n st c gen ws := fun e => absurd e (Nat.ne_of_lt h)

/-- **The older table at a larger store.** -/
theorem OldOK.ext {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) {st st' : Store} {c : NumSt} {gen : BitVec 32} {ws : List (BitVec 64)}
    (h : OldOK args n st c gen ws) (hwf : st.WF2) (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') : OldOK args n st' c gen ws :=
  fun e => GoM.memoInv_ext hn (h e) hwf ha hwf' hx

end ConLecheX86.F2.Prove.Walk.Wn
