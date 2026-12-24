import ConLecheX86.Prove.F1.PaRlist
import ConLecheX86.Prove.F1.Blocks
import ConLecheX86.Prove.F1.Look
import ConLecheX86.Prove.F1.Mixed

open Kraken.X64

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1

/-! ## The rules of a recursor, raw or resolved -/

/-- A RULE block (4 words at offset `o` of RULEBUF: seen, ctor, nfields, rhs) stands for `u`. -/
def RuR (nm ex : Rsv) (RW : List (BitVec 64)) (o : Nat) (u : RuleRec) : Prop :=
  nm u.ctor = some (wn RW (o + 1)) ∧ wn RW (o + 2) = u.nfields ∧ ex u.rhs = some (wn RW (o + 3))

/-- The rules `(ptr, cnt)` of a recursor: `rules` at word offset `off` of RULEBUF (`rb ↦₆₄* RW`), 4 words each. -/
def RulesAt (nm ex : Rsv) (rb : BitVec 64) (RW : List (BitVec 64)) (ptr cnt : BitVec 64) (rules : List RuleRec) :
    Prop :=
  cnt.toNat = rules.length ∧ ∃ off, ptr = rb + BitVec.ofNat 64 (8 * off) ∧ off + 4 * rules.length ≤ RW.length ∧
    ∀ u (hu : u < rules.length), RuR nm ex RW (off + 4 * u) rules[u]

/-- The rules of every REC block (words 12-13 of the block at `or + 15 r`). -/
def RcsRules (nm ex : Rsv) (rb : BitVec 64) (RW IW : List (BitVec 64)) (or : Nat) (rcs : List IndRecRec) : Prop :=
  ∀ r (hr : r < rcs.length),
    RulesAt nm ex rb RW (IW.getD (or + 15 * r + 12) 0#64) (IW.getD (or + 15 * r + 13) 0#64) rcs[r].rules

/-! ## The ghost value of a call -/

/-- The ghost value of a call: the parse state `p` and its id maps `m`, LREC's words, INDBUF (base, words) with the
TYPE, CTOR and REC blocks at word offsets `o`, `oc`, `or`, LISTBUF, RULEBUF, the line's records. -/
structure Args where
  p : PState
  m : IdImg
  LR : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  oc : Nat
  or : Nat
  lb : BitVec 64
  LW : List (BitVec 64)
  rb : BitVec 64
  RW : List (BitVec 64)
  tys : List IndTypeRec
  cts : List IndCtorRec
  rcs : List IndRecRec
  /-- the stream's renumbering before the line -/
  ren : RenMap

/-- The mixed records of the line. -/
def mT (x : Args) : List IndTypeRec := x.tys.map (mixTy x.ren.names.word x.ren.exprs.word)
def mC (x : Args) : List IndCtorRec := x.cts.map (mixCt x.ren.names.word x.ren.exprs.word)
def mR (x : Args) : List IndRecRec := x.rcs.map (mixRc x.ren.names.word x.ren.exprs.word)

namespace Args

variable (x : Args)

/-- Word `j` of INDBUF. -/
def iw (j : Nat) : BitVec 64 := x.IW.getD j 0#64

/-- The LISTBUF word offset of a pointer. -/
def offL (ptr : BitVec 64) : Nat := (ptr - x.lb).toNat / 8

/-- The RULEBUF word offset of a pointer. -/
def offR (ptr : BitVec 64) : Nat := (ptr - x.rb).toNat / 8

end Args

/-- `j` lies in the window of `n` words from `a`. -/
def win (a n j : Nat) : Prop := a ≤ j ∧ j < a + n

/-- The NAT-list fields of the line's blocks: a type's `all`, `ctors`, `levelParams`; a constructor's
`levelParams`; a recursor's `all`, `levelParams`. -/
inductive LS where
  | tA (i : Nat)
  | tC (i : Nat)
  | tL (i : Nat)
  | cL (c : Nat)
  | rA (r : Nat)
  | rL (r : Nat)
  deriving DecidableEq

namespace LS

/-- The INDBUF word of the field's pointer (its count follows it). -/
def q (x : Args) : LS → Nat
  | .tA i => x.o + 20 * i + 1
  | .tC i => x.o + 20 * i + 3
  | .tL i => x.o + 20 * i + 8
  | .cL c => x.oc + 10 * c + 4
  | .rA r => x.or + 15 * r + 1
  | .rL r => x.or + 15 * r + 5

/-- The field belongs to a block of the line. -/
def ok (x : Args) : LS → Prop
  | .tA i | .tC i | .tL i => i < x.tys.length
  | .cL c => c < x.cts.length
  | .rA r | .rL r => r < x.rcs.length

/-- The field's list: its LISTBUF word offset and its count, as the pointer and count words give them. -/
def off (x : Args) (s : LS) : Nat := x.offL (x.iw (s.q x))
def len (x : Args) (s : LS) : Nat := (x.iw (s.q x + 1)).toNat

/-- `j` is a word of the field's list. -/
def W (x : Args) (s : LS) (j : Nat) : Prop := win (s.off x) (s.len x) j

end LS

/-- The RULEBUF word offset and the count of recursor `r`'s rules. -/
def rbase (x : Args) (r : Nat) : Nat := x.offR (x.iw (x.or + 15 * r + 12))
def rcnt (x : Args) (r : Nat) : Nat := (x.iw (x.or + 15 * r + 13)).toNat

/-- **The layout an in-place resolution needs**: the three block groups of INDBUF apart, the NAT lists of the
blocks pairwise apart, the recursors' rule arrays pairwise apart (the reader `pi_obj` places each list and block
array fresh). -/
structure Layout (x : Args) : Prop where
  tc : ∀ j, win x.o (20 * x.tys.length) j → win x.oc (10 * x.cts.length) j → False
  tr : ∀ j, win x.o (20 * x.tys.length) j → win x.or (15 * x.rcs.length) j → False
  cr : ∀ j, win x.oc (10 * x.cts.length) j → win x.or (15 * x.rcs.length) j → False
  lists : ∀ s s' : LS, s.ok x → s'.ok x → s ≠ s' → ∀ j, s.W x j → s'.W x j → False
  rules : ∀ r r', r < x.rcs.length → r' < x.rcs.length → r ≠ r' →
    ∀ j, win (rbase x r) (4 * rcnt x r) j → win (rbase x r') (4 * rcnt x r') j → False

/-! ## The resolved positions -/

/-- LISTBUF words resolved after the first `kt` types and the first `kh` recursors' `all` lists. -/
def lmask (x : Args) (kt kh j : Nat) : Prop :=
  (∃ i, i < kt ∧ (LS.W x (.tA i) j ∨ LS.W x (.tC i) j)) ∨ (∃ r, r < kh ∧ LS.W x (.rA r) j)

/-- INDBUF words resolved by NAMEMAP after `kt` types, `kc` constructors, `kh` recursors. -/
def nmask (x : Args) (kt kc kh j : Nat) : Prop :=
  (∃ i, i < kt ∧ j = x.o + 20 * i + 10) ∨
  (∃ c, c < kc ∧ (j = x.oc + 10 * c + 6 ∨
    (j = x.oc + 10 * c + 2 ∧ (x.iw (x.oc + 10 * c)).toNat.testBit 1 = true))) ∨
  (∃ r, r < kh ∧ j = x.or + 15 * r + 7)

/-- INDBUF words resolved by EXPRMAP after `kt` types, `kc` constructors, `kh` recursors. -/
def emask (x : Args) (kt kc kh j : Nat) : Prop :=
  (∃ i, i < kt ∧ j = x.o + 20 * i + 14) ∨ (∃ c, c < kc ∧ j = x.oc + 10 * c + 9) ∨
  (∃ r, r < kh ∧ j = x.or + 15 * r + 14)

/-- Rule `u` of recursor `r` is resolved when `kr` recursors and `ku` rules of recursor `kr` are. -/
def rdone (kr ku r u : Nat) : Prop := r < kr ∨ (r = kr ∧ u < ku)

/-- RULEBUF words resolved by NAMEMAP (a rule's `ctor`). -/
def rnmask (x : Args) (kr ku j : Nat) : Prop :=
  ∃ r u, r < x.rcs.length ∧ u < rcnt x r ∧ rdone kr ku r u ∧ j = rbase x r + 4 * u + 1

/-- RULEBUF words resolved by EXPRMAP (a rule's `rhs`). -/
def remask (x : Args) (kr ku j : Nat) : Prop :=
  ∃ r u, r < x.rcs.length ∧ u < rcnt x r ∧ rdone kr ku r u ∧ j = rbase x r + 4 * u + 3

/-! ## The words with resolved positions -/

open Classical in
/-- `L` with the positions `M` mapped by `f` and the other positions `N` by `g`. -/
noncomputable def sel (f g : BitVec 64 → BitVec 64) (M N : Nat → Prop) (L : List (BitVec 64)) : List (BitVec 64) :=
  L.mapIdx fun j w => if M j then f w else if N j then g w else w

/-- NAMEMAP's cell at an id, zero-extended (what the code writes). -/
def rsN (x : Args) (w : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (x.m.nm.cells.getD w.toNat 0#32)

/-- EXPRMAP's cell at an id, zero-extended. -/
def rsE (x : Args) (w : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (x.m.ex.cells.getD w.toNat 0#32)

/-- INDBUF after `kt` types, `kc` constructors, `kh` recursors. -/
noncomputable def IWs (x : Args) (kt kc kh : Nat) : List (BitVec 64) :=
  sel (rsN x) (rsE x) (nmask x kt kc kh) (emask x kt kc kh) x.IW

/-- LISTBUF after `kt` types and `kh` recursors. -/
noncomputable def LWs (x : Args) (kt kh : Nat) : List (BitVec 64) :=
  sel (rsN x) (rsE x) (lmask x kt kh) (fun _ => False) x.LW

/-- RULEBUF after `kr` recursors and `ku` rules of recursor `kr`. -/
noncomputable def RWs (x : Args) (kr ku : Nat) : List (BitVec 64) :=
  sel (rsN x) (rsE x) (rnmask x kr ku) (remask x kr ku) x.RW

/-! ## `sel` -/

section Sel

open Classical

variable {f g : BitVec 64 → BitVec 64} {M N : Nat → Prop} {L : List (BitVec 64)}

theorem sel_length : (sel f g M N L).length = L.length := by simp [sel]

theorem sel_getElem? (j : Nat) :
    (sel f g M N L)[j]? = L[j]?.map (fun w => if M j then f w else if N j then g w else w) := by
  simp only [sel, List.getElem?_mapIdx]

theorem sel_getD_M {j : Nat} (hj : j < L.length) (hM : M j) : (sel f g M N L).getD j 0#64 = f (L.getD j 0#64) := by
  rw [List.getD_eq_getElem?_getD, sel_getElem?, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  simp [hM]

theorem sel_getD_N {j : Nat} (hj : j < L.length) (hM : ¬ M j) (hN : N j) :
    (sel f g M N L).getD j 0#64 = g (L.getD j 0#64) := by
  rw [List.getD_eq_getElem?_getD, sel_getElem?, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  simp [hM, hN]

theorem sel_getD_none {j : Nat} (hM : ¬ M j) (hN : ¬ N j) : (sel f g M N L).getD j 0#64 = L.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, sel_getElem?, List.getD_eq_getElem?_getD]
  cases L[j]? <;> simp [hM, hN]

/-- `sel` with no position. -/
theorem sel_none (hM : ∀ j, ¬ M j) (hN : ∀ j, ¬ N j) : sel f g M N L = L := by
  apply List.ext_getElem?
  intro j
  rw [sel_getElem?]
  cases L[j]? <;> simp [hM j, hN j]

/-- `sel` at equivalent positions. -/
theorem sel_congr {M' N' : Nat → Prop} (hM : ∀ j, j < L.length → (M j ↔ M' j))
    (hN : ∀ j, j < L.length → (N j ↔ N' j)) : sel f g M N L = sel f g M' N' L := by
  apply List.ext_getElem?
  intro j
  rw [sel_getElem?, sel_getElem?]
  by_cases hj : j < L.length
  · rw [List.getElem?_eq_getElem hj]
    simp only [Option.map_some, hM j hj, hN j hj]
  · rw [List.getElem?_eq_none (by omega)]; rfl

/-- A window that no position of `M`, `N` meets reads as in `L`. -/
theorem sel_window_eq {a n : Nat} (h : ∀ j, win a n j → ¬ M j ∧ ¬ N j) :
    ((sel f g M N L).drop a).take n = (L.drop a).take n := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_drop, sel_getElem?]
  by_cases hk : k < n
  · simp only [hk, ite_true]
    obtain ⟨h1, h2⟩ := h (a + k) ⟨by omega, by omega⟩
    cases L[a + k]? <;> simp [h1, h2]
  · simp [hk]

/-- **A window mapped by `f`, put back**: the positions of the window join `M`. -/
theorem sel_window {a n : Nat} (hl : a + n ≤ L.length) :
    (sel f g M N L).take a ++ ((L.drop a).take n).map f ++ (sel f g M N L).drop (a + n) =
      sel f g (fun j => M j ∨ win a n j) N L := by
  apply List.ext_getElem?
  intro k
  have hA : ((sel f g M N L).take a).length = a := by rw [List.length_take, sel_length]; omega
  have hB : (((L.drop a).take n).map f).length = n := by
    rw [List.length_map, List.length_take, List.length_drop]; omega
  rw [List.getElem?_append, List.length_append, hA, hB, List.getElem?_append, hA, sel_getElem?]
  by_cases h1 : k < a
  · have h1' : k < a + n := by omega
    simp only [h1', ite_true, h1, List.getElem?_take, sel_getElem?]
    have hw : ¬ win a n k := fun hw => by unfold win at hw; omega
    cases L[k]? <;> simp [hw]
  · by_cases h2 : k < a + n
    · have hw : win a n k := ⟨by omega, h2⟩
      simp only [h2, ite_true, h1, ite_false, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
      have hk : k - a < n := by omega
      simp only [hk, ite_true, show a + (k - a) = k by omega]
      cases L[k]? <;> simp [hw]
    · have hw : ¬ win a n k := fun hw => by unfold win at hw; omega
      simp only [h2, ite_false, List.getElem?_drop, sel_getElem?, show a + n + (k - (a + n)) = k by omega]
      cases L[k]? <;> simp [hw]

/-- A word set to `f` of the old word: the position joins `M`. -/
theorem sel_set_M (j : Nat) : (sel f g M N L).set j (f (L.getD j 0#64)) = sel f g (fun i => M i ∨ i = j) N L := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set, sel_getElem?, sel_getElem?, sel_length]
  by_cases hk : j = k
  · subst hk
    by_cases hj : j < L.length
    · rw [List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp [hj]
    · rw [List.getElem?_eq_none (by omega)]; simp [hj]
  · simp only [hk, ite_false, Ne.symm hk, or_false]

/-- A word set to `g` of the old word, at a position not in `M`: the position joins `N`. -/
theorem sel_set_N {j : Nat} (hM : ¬ M j) :
    (sel f g M N L).set j (g (L.getD j 0#64)) = sel f g M (fun i => N i ∨ i = j) L := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set, sel_getElem?, sel_getElem?, sel_length]
  by_cases hk : j = k
  · subst hk
    by_cases hj : j < L.length
    · rw [List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp [hM, hj]
    · rw [List.getElem?_eq_none (by omega)]; simp [hj]
  · simp only [hk, ite_false, Ne.symm hk, or_false]

end Sel

/-! ## Which positions are resolved -/

section Masks

variable {x : Args}

theorem nmask_ty (L : Layout x) {i f kt kc kh : Nat} (hi : i < x.tys.length) (hf : f < 20)
    (hkc : kc ≤ x.cts.length) (hkh : kh ≤ x.rcs.length) :
    nmask x kt kc kh (x.o + 20 * i + f) ↔ i < kt ∧ f = 10 := by
  constructor
  · rintro (⟨i', hi', he⟩ | ⟨c, hc, he⟩ | ⟨r, hr, he⟩)
    · exact ⟨by omega, by omega⟩
    · exfalso
      refine L.tc (x.o + 20 * i + f) ⟨by omega, by omega⟩ ?_
      rcases he with he | ⟨he, -⟩ <;> exact ⟨by omega, by omega⟩
    · exact (L.tr (x.o + 20 * i + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨i, h1, by omega⟩

theorem emask_ty (L : Layout x) {i f kt kc kh : Nat} (hi : i < x.tys.length) (hf : f < 20)
    (hkc : kc ≤ x.cts.length) (hkh : kh ≤ x.rcs.length) :
    emask x kt kc kh (x.o + 20 * i + f) ↔ i < kt ∧ f = 14 := by
  constructor
  · rintro (⟨i', hi', he⟩ | ⟨c, hc, he⟩ | ⟨r, hr, he⟩)
    · exact ⟨by omega, by omega⟩
    · exact (L.tc (x.o + 20 * i + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
    · exact (L.tr (x.o + 20 * i + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨i, h1, by omega⟩

theorem nmask_ct (L : Layout x) {c f kt kc kh : Nat} (hc : c < x.cts.length) (hf : f < 10)
    (hkt : kt ≤ x.tys.length) (hkh : kh ≤ x.rcs.length) :
    nmask x kt kc kh (x.oc + 10 * c + f) ↔
      c < kc ∧ (f = 6 ∨ (f = 2 ∧ (x.iw (x.oc + 10 * c)).toNat.testBit 1 = true)) := by
  constructor
  · rintro (⟨i, hi, he⟩ | ⟨c', hc', he⟩ | ⟨r, hr, he⟩)
    · exact (L.tc (x.oc + 10 * c + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
    · rcases he with he | ⟨he, hb⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
      · have : c' = c := by omega
        subst this
        exact ⟨hc', Or.inr ⟨by omega, hb⟩⟩
    · exact (L.cr (x.oc + 10 * c + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
  · rintro ⟨h1, h2 | ⟨h2, hb⟩⟩
    · exact Or.inr (Or.inl ⟨c, h1, Or.inl (by omega)⟩)
    · exact Or.inr (Or.inl ⟨c, h1, Or.inr ⟨by omega, hb⟩⟩)

theorem emask_ct (L : Layout x) {c f kt kc kh : Nat} (hc : c < x.cts.length) (hf : f < 10)
    (hkt : kt ≤ x.tys.length) (hkh : kh ≤ x.rcs.length) :
    emask x kt kc kh (x.oc + 10 * c + f) ↔ c < kc ∧ f = 9 := by
  constructor
  · rintro (⟨i, hi, he⟩ | ⟨c', hc', he⟩ | ⟨r, hr, he⟩)
    · exact (L.tc (x.oc + 10 * c + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
    · exact ⟨by omega, by omega⟩
    · exact (L.cr (x.oc + 10 * c + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
  · rintro ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨c, h1, by omega⟩)

theorem nmask_rc (L : Layout x) {r f kt kc kh : Nat} (hr : r < x.rcs.length) (hf : f < 15)
    (hkt : kt ≤ x.tys.length) (hkc : kc ≤ x.cts.length) :
    nmask x kt kc kh (x.or + 15 * r + f) ↔ r < kh ∧ f = 7 := by
  constructor
  · rintro (⟨i, hi, he⟩ | ⟨c, hc, he⟩ | ⟨r', hr', he⟩)
    · exact (L.tr (x.or + 15 * r + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
    · exfalso
      refine L.cr (x.or + 15 * r + f) ?_ ⟨by omega, by omega⟩
      rcases he with he | ⟨he, -⟩ <;> exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact Or.inr (Or.inr ⟨r, h1, by omega⟩)

theorem emask_rc (L : Layout x) {r f kt kc kh : Nat} (hr : r < x.rcs.length) (hf : f < 15)
    (hkt : kt ≤ x.tys.length) (hkc : kc ≤ x.cts.length) :
    emask x kt kc kh (x.or + 15 * r + f) ↔ r < kh ∧ f = 14 := by
  constructor
  · rintro (⟨i, hi, he⟩ | ⟨c, hc, he⟩ | ⟨r', hr', he⟩)
    · exact (L.tr (x.or + 15 * r + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
    · exact (L.cr (x.or + 15 * r + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
    · exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact Or.inr (Or.inr ⟨r, h1, by omega⟩)

/-- Which list fields are resolved after `kt` types and `kh` recursors. -/
def LS.done (kt kh : Nat) : LS → Prop
  | .tA i | .tC i => i < kt
  | .rA r => r < kh
  | _ => False

theorem lmask_at (L : Layout x) {kt kh : Nat} (hkt : kt ≤ x.tys.length) (hkh : kh ≤ x.rcs.length) {s : LS}
    (hs : s.ok x) {j : Nat} (hj : s.W x j) : lmask x kt kh j ↔ s.done kt kh := by
  constructor
  · rintro (⟨i, hi, hw | hw⟩ | ⟨r, hr, hw⟩)
    · by_cases he : s = .tA i
      · subst he; exact hi
      · exact (L.lists s (.tA i) hs (by show i < _; omega) he j hj hw).elim
    · by_cases he : s = .tC i
      · subst he; exact hi
      · exact (L.lists s (.tC i) hs (by show i < _; omega) he j hj hw).elim
    · by_cases he : s = .rA r
      · subst he; exact hr
      · exact (L.lists s (.rA r) hs (by show r < _; omega) he j hj hw).elim
  · intro hd
    cases s with
    | tA i => exact Or.inl ⟨i, hd, Or.inl hj⟩
    | tC i => exact Or.inl ⟨i, hd, Or.inr hj⟩
    | rA r => exact Or.inr ⟨r, hd, hj⟩
    | tL i => exact hd.elim
    | cL c => exact hd.elim
    | rL r => exact hd.elim

theorem rnmask_at (L : Layout x) {kr ku r u f : Nat} (hr : r < x.rcs.length) (hu : u < rcnt x r) (hf : f < 4) :
    rnmask x kr ku (rbase x r + 4 * u + f) ↔ rdone kr ku r u ∧ f = 1 := by
  constructor
  · rintro ⟨r', u', hr', hu', hd, he⟩
    by_cases hrr : r' = r
    · subst hrr
      have : u' = u := by omega
      subst this
      exact ⟨hd, by omega⟩
    · exact (L.rules r r' hr hr' (Ne.symm hrr) (rbase x r + 4 * u + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
  · rintro ⟨hd, h1⟩; exact ⟨r, u, hr, hu, hd, by omega⟩

theorem remask_at (L : Layout x) {kr ku r u f : Nat} (hr : r < x.rcs.length) (hu : u < rcnt x r) (hf : f < 4) :
    remask x kr ku (rbase x r + 4 * u + f) ↔ rdone kr ku r u ∧ f = 3 := by
  constructor
  · rintro ⟨r', u', hr', hu', hd, he⟩
    by_cases hrr : r' = r
    · subst hrr
      have : u' = u := by omega
      subst this
      exact ⟨hd, by omega⟩
    · exact (L.rules r r' hr hr' (Ne.symm hrr) (rbase x r + 4 * u + f) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).elim
  · rintro ⟨hd, h1⟩; exact ⟨r, u, hr, hu, hd, by omega⟩

/-! ### One more block resolved -/

theorem lmask_succ_t (i kh j : Nat) :
    lmask x (i + 1) kh j ↔ (lmask x i kh j ∨ LS.W x (.tA i) j) ∨ LS.W x (.tC i) j := by
  unfold lmask
  constructor
  · rintro (⟨i', hi', hw⟩ | hr)
    · by_cases he : i' = i
      · subst he; rcases hw with hw | hw
        · exact Or.inl (Or.inr hw)
        · exact Or.inr hw
      · exact Or.inl (Or.inl (Or.inl ⟨i', by omega, hw⟩))
    · exact Or.inl (Or.inl (Or.inr hr))
  · rintro (((⟨i', hi', hw⟩ | hr) | hw) | hw)
    · exact Or.inl ⟨i', by omega, hw⟩
    · exact Or.inr hr
    · exact Or.inl ⟨i, by omega, Or.inl hw⟩
    · exact Or.inl ⟨i, by omega, Or.inr hw⟩

theorem lmask_succ_r (kt r j : Nat) : lmask x kt (r + 1) j ↔ lmask x kt r j ∨ LS.W x (.rA r) j := by
  unfold lmask
  constructor
  · rintro (ht | ⟨r', hr', hw⟩)
    · exact Or.inl (Or.inl ht)
    · by_cases he : r' = r
      · subst he; exact Or.inr hw
      · exact Or.inl (Or.inr ⟨r', by omega, hw⟩)
  · rintro ((ht | ⟨r', hr', hw⟩) | hw)
    · exact Or.inl ht
    · exact Or.inr ⟨r', by omega, hw⟩
    · exact Or.inr ⟨r, by omega, hw⟩

theorem nmask_succ_t (i j : Nat) : nmask x (i + 1) 0 0 j ↔ nmask x i 0 0 j ∨ j = x.o + 20 * i + 10 := by
  unfold nmask
  constructor
  · rintro (⟨i', hi', he⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩)
    · by_cases h : i' = i
      · subst h; exact Or.inr he
      · exact Or.inl (Or.inl ⟨i', by omega, he⟩)
    · omega
    · omega
  · rintro ((⟨i', hi', he⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩) | he)
    · exact Or.inl ⟨i', by omega, he⟩
    · omega
    · omega
    · exact Or.inl ⟨i, by omega, he⟩

theorem emask_succ_t (i j : Nat) : emask x (i + 1) 0 0 j ↔ emask x i 0 0 j ∨ j = x.o + 20 * i + 14 := by
  unfold emask
  constructor
  · rintro (⟨i', hi', he⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩)
    · by_cases h : i' = i
      · subst h; exact Or.inr he
      · exact Or.inl (Or.inl ⟨i', by omega, he⟩)
    · omega
    · omega
  · rintro ((⟨i', hi', he⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩) | he)
    · exact Or.inl ⟨i', by omega, he⟩
    · omega
    · omega
    · exact Or.inl ⟨i, by omega, he⟩

theorem nmask_succ_c_bit (kt c j : Nat) (hb : (x.iw (x.oc + 10 * c)).toNat.testBit 1 = true) :
    nmask x kt (c + 1) 0 j ↔ (nmask x kt c 0 j ∨ j = x.oc + 10 * c + 2) ∨ j = x.oc + 10 * c + 6 := by
  unfold nmask
  constructor
  · rintro (ht | ⟨c', hc', he⟩ | ⟨r, hr, -⟩)
    · exact Or.inl (Or.inl (Or.inl ht))
    · by_cases h : c' = c
      · subst h; rcases he with he | ⟨he, -⟩
        · exact Or.inr he
        · exact Or.inl (Or.inr he)
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨c', by omega, he⟩)))
    · omega
  · rintro (((ht | ⟨c', hc', he⟩ | ⟨r, hr, -⟩) | he) | he)
    · exact Or.inl ht
    · exact Or.inr (Or.inl ⟨c', by omega, he⟩)
    · omega
    · exact Or.inr (Or.inl ⟨c, by omega, Or.inr ⟨he, hb⟩⟩)
    · exact Or.inr (Or.inl ⟨c, by omega, Or.inl he⟩)

theorem nmask_succ_c_nobit (kt c j : Nat) (hb : (x.iw (x.oc + 10 * c)).toNat.testBit 1 = false) :
    nmask x kt (c + 1) 0 j ↔ nmask x kt c 0 j ∨ j = x.oc + 10 * c + 6 := by
  unfold nmask
  constructor
  · rintro (ht | ⟨c', hc', he⟩ | ⟨r, hr, -⟩)
    · exact Or.inl (Or.inl ht)
    · by_cases h : c' = c
      · subst h; rcases he with he | ⟨he, hb'⟩
        · exact Or.inr he
        · rw [hb] at hb'; exact absurd hb' (by decide)
      · exact Or.inl (Or.inr (Or.inl ⟨c', by omega, he⟩))
    · omega
  · rintro ((ht | ⟨c', hc', he⟩ | ⟨r, hr, -⟩) | he)
    · exact Or.inl ht
    · exact Or.inr (Or.inl ⟨c', by omega, he⟩)
    · omega
    · exact Or.inr (Or.inl ⟨c, by omega, Or.inl he⟩)

theorem emask_succ_c (kt c j : Nat) : emask x kt (c + 1) 0 j ↔ emask x kt c 0 j ∨ j = x.oc + 10 * c + 9 := by
  unfold emask
  constructor
  · rintro (ht | ⟨c', hc', he⟩ | ⟨r, hr, -⟩)
    · exact Or.inl (Or.inl ht)
    · by_cases h : c' = c
      · subst h; exact Or.inr he
      · exact Or.inl (Or.inr (Or.inl ⟨c', by omega, he⟩))
    · omega
  · rintro ((ht | ⟨c', hc', he⟩ | ⟨r, hr, -⟩) | he)
    · exact Or.inl ht
    · exact Or.inr (Or.inl ⟨c', by omega, he⟩)
    · omega
    · exact Or.inr (Or.inl ⟨c, by omega, he⟩)

theorem nmask_succ_r (kt kc r j : Nat) : nmask x kt kc (r + 1) j ↔ nmask x kt kc r j ∨ j = x.or + 15 * r + 7 := by
  unfold nmask
  constructor
  · rintro (ht | hc | ⟨r', hr', he⟩)
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr (Or.inl hc))
    · by_cases h : r' = r
      · subst h; exact Or.inr he
      · exact Or.inl (Or.inr (Or.inr ⟨r', by omega, he⟩))
  · rintro ((ht | hc | ⟨r', hr', he⟩) | he)
    · exact Or.inl ht
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr ⟨r', by omega, he⟩)
    · exact Or.inr (Or.inr ⟨r, by omega, he⟩)

theorem emask_succ_r (kt kc r j : Nat) : emask x kt kc (r + 1) j ↔ emask x kt kc r j ∨ j = x.or + 15 * r + 14 := by
  unfold emask
  constructor
  · rintro (ht | hc | ⟨r', hr', he⟩)
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr (Or.inl hc))
    · by_cases h : r' = r
      · subst h; exact Or.inr he
      · exact Or.inl (Or.inr (Or.inr ⟨r', by omega, he⟩))
  · rintro ((ht | hc | ⟨r', hr', he⟩) | he)
    · exact Or.inl ht
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr ⟨r', by omega, he⟩)
    · exact Or.inr (Or.inr ⟨r, by omega, he⟩)

theorem rnmask_succ_u {r u : Nat} (hr : r < x.rcs.length) (hu : u < rcnt x r) (j : Nat) :
    rnmask x r (u + 1) j ↔ rnmask x r u j ∨ j = rbase x r + 4 * u + 1 := by
  unfold rnmask rdone
  constructor
  · rintro ⟨r', u', hr', hu', hd, he⟩
    by_cases h : r' = r ∧ u' = u
    · obtain ⟨rfl, rfl⟩ := h; exact Or.inr he
    · exact Or.inl ⟨r', u', hr', hu', by omega, he⟩
  · rintro (⟨r', u', hr', hu', hd, he⟩ | he)
    · exact ⟨r', u', hr', hu', by omega, he⟩
    · exact ⟨r, u, hr, hu, by omega, he⟩

theorem remask_succ_u {r u : Nat} (hr : r < x.rcs.length) (hu : u < rcnt x r) (j : Nat) :
    remask x r (u + 1) j ↔ remask x r u j ∨ j = rbase x r + 4 * u + 3 := by
  unfold remask rdone
  constructor
  · rintro ⟨r', u', hr', hu', hd, he⟩
    by_cases h : r' = r ∧ u' = u
    · obtain ⟨rfl, rfl⟩ := h; exact Or.inr he
    · exact Or.inl ⟨r', u', hr', hu', by omega, he⟩
  · rintro (⟨r', u', hr', hu', hd, he⟩ | he)
    · exact ⟨r', u', hr', hu', by omega, he⟩
    · exact ⟨r, u, hr, hu, by omega, he⟩

theorem rnmask_next (r j : Nat) : rnmask x (r + 1) 0 j ↔ rnmask x r (rcnt x r) j := by
  unfold rnmask rdone
  constructor
  · rintro ⟨r', u', hr', hu', hd, he⟩
    refine ⟨r', u', hr', hu', ?_, he⟩
    by_cases h : r' = r
    · subst h; exact Or.inr ⟨rfl, hu'⟩
    · exact Or.inl (by omega)
  · rintro ⟨r', u', hr', hu', hd, he⟩
    exact ⟨r', u', hr', hu', Or.inl (by omega), he⟩

theorem remask_next (r j : Nat) : remask x (r + 1) 0 j ↔ remask x r (rcnt x r) j := by
  unfold remask rdone
  constructor
  · rintro ⟨r', u', hr', hu', hd, he⟩
    refine ⟨r', u', hr', hu', ?_, he⟩
    by_cases h : r' = r
    · subst h; exact Or.inr ⟨rfl, hu'⟩
    · exact Or.inl (by omega)
  · rintro ⟨r', u', hr', hu', hd, he⟩
    exact ⟨r', u', hr', hu', Or.inl (by omega), he⟩

end Masks

theorem IWs_zero (x : Args) : IWs x 0 0 0 = x.IW :=
  sel_none (by rintro j (⟨i, hi, -⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩) <;> omega)
    (by rintro j (⟨i, hi, -⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩) <;> omega)

theorem LWs_zero (x : Args) : LWs x 0 0 = x.LW :=
  sel_none (by rintro j (⟨i, hi, -⟩ | ⟨r, hr, -⟩) <;> omega) (fun _ h => h)

theorem RWs_zero (x : Args) : RWs x 0 0 = x.RW :=
  sel_none (by rintro j ⟨r, u, -, -, hd, -⟩; unfold rdone at hd; omega)
    (by rintro j ⟨r, u, -, -, hd, -⟩; unfold rdone at hd; omega)

/-! ## What the runs collect -/

/-- **The facts of the resolved blocks**: every resolved id was bound (below the map's count) and every count
word of a resolved block is below `2 ^ 32`. -/
structure Done (x : Args) (kt kc kh kr ku : Nat) : Prop where
  lb : ∀ j, lmask x kt kh j → Bnd x.m.nm.cells x.m.cap (x.LW.getD j 0#64).toNat
  nb : ∀ j, nmask x kt kc kh j → Bnd x.m.nm.cells x.m.cap (x.iw j).toNat
  eb : ∀ j, emask x kt kc kh j → Bnd x.m.ex.cells x.m.cap (x.iw j).toNat
  rnb : ∀ j, rnmask x kr ku j → Bnd x.m.nm.cells x.m.cap (x.RW.getD j 0#64).toNat
  reb : ∀ j, remask x kr ku j → Bnd x.m.ex.cells x.m.cap (x.RW.getD j 0#64).toNat
  ct : ∀ i, i < kt → (x.iw (x.o + 20 * i + 13)).toNat < 2 ^ 32 ∧ (x.iw (x.o + 20 * i + 11)).toNat < 2 ^ 32 ∧
    (x.iw (x.o + 20 * i + 12)).toNat < 2 ^ 32
  cc : ∀ c, c < kc → (x.iw (x.oc + 10 * c + 8)).toNat < 2 ^ 32 ∧ (x.iw (x.oc + 10 * c + 7)).toNat < 2 ^ 32 ∧
    ((x.iw (x.oc + 10 * c)).toNat.testBit 0 = true → (x.iw (x.oc + 10 * c + 1)).toNat < 2 ^ 32)
  cr : ∀ r, r < kh → (x.iw (x.or + 15 * r + 11)).toNat < 2 ^ 32 ∧ (x.iw (x.or + 15 * r + 10)).toNat < 2 ^ 32 ∧
    (x.iw (x.or + 15 * r + 9)).toNat < 2 ^ 32 ∧ (x.iw (x.or + 15 * r + 8)).toNat < 2 ^ 32
  cu : ∀ r u, r < x.rcs.length → u < rcnt x r → rdone kr ku r u →
    (x.RW.getD (rbase x r + 4 * u + 2) 0#64).toNat < 2 ^ 32

section DoneSteps

variable {x : Args}

theorem Done.zero : Done x 0 0 0 0 0 where
  lb := by rintro j (⟨i, hi, -⟩ | ⟨r, hr, -⟩) <;> omega
  nb := by rintro j (⟨i, hi, -⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩) <;> omega
  eb := by rintro j (⟨i, hi, -⟩ | ⟨c, hc, -⟩ | ⟨r, hr, -⟩) <;> omega
  rnb := by rintro j ⟨r, u, -, -, hd, -⟩; unfold rdone at hd; omega
  reb := by rintro j ⟨r, u, -, -, hd, -⟩; unfold rdone at hd; omega
  ct := by intro i hi; omega
  cc := by intro c hc; omega
  cr := by intro r hr; omega
  cu := by intro r u _ _ hd; unfold rdone at hd; omega

/-- One TYPE block resolved. -/
theorem Done.sty {i : Nat} (hD : Done x i 0 0 0 0)
    (hA : ∀ j, LS.W x (.tA i) j → Bnd x.m.nm.cells x.m.cap (x.LW.getD j 0#64).toNat)
    (hC : ∀ j, LS.W x (.tC i) j → Bnd x.m.nm.cells x.m.cap (x.LW.getD j 0#64).toNat)
    (hn : Bnd x.m.nm.cells x.m.cap (x.iw (x.o + 20 * i + 10)).toNat) (he : Bnd x.m.ex.cells x.m.cap (x.iw (x.o + 20 * i + 14)).toNat)
    (hc : (x.iw (x.o + 20 * i + 13)).toNat < 2 ^ 32 ∧ (x.iw (x.o + 20 * i + 11)).toNat < 2 ^ 32 ∧
      (x.iw (x.o + 20 * i + 12)).toNat < 2 ^ 32) :
    Done x (i + 1) 0 0 0 0 where
  lb j h := by
    rcases (lmask_succ_t i 0 j).1 h with (h | h) | h
    · exact hD.lb j h
    · exact hA j h
    · exact hC j h
  nb j h := by
    rcases (nmask_succ_t i j).1 h with h | h
    · exact hD.nb j h
    · subst h; exact hn
  eb j h := by
    rcases (emask_succ_t i j).1 h with h | h
    · exact hD.eb j h
    · subst h; exact he
  rnb := hD.rnb
  reb := hD.reb
  ct i' hi' := by
    by_cases h : i' = i
    · subst h; exact hc
    · exact hD.ct i' (by omega)
  cc := hD.cc
  cr := hD.cr
  cu := hD.cu

/-- One CTOR block resolved. -/
theorem Done.sct {c : Nat} (hD : Done x x.tys.length c 0 0 0)
    (hi : (x.iw (x.oc + 10 * c)).toNat.testBit 1 = true → Bnd x.m.nm.cells x.m.cap (x.iw (x.oc + 10 * c + 2)).toNat)
    (hn : Bnd x.m.nm.cells x.m.cap (x.iw (x.oc + 10 * c + 6)).toNat) (he : Bnd x.m.ex.cells x.m.cap (x.iw (x.oc + 10 * c + 9)).toNat)
    (hc : (x.iw (x.oc + 10 * c + 8)).toNat < 2 ^ 32 ∧ (x.iw (x.oc + 10 * c + 7)).toNat < 2 ^ 32 ∧
      ((x.iw (x.oc + 10 * c)).toNat.testBit 0 = true → (x.iw (x.oc + 10 * c + 1)).toNat < 2 ^ 32)) :
    Done x x.tys.length (c + 1) 0 0 0 where
  lb := hD.lb
  nb j h := by
    cases hb : (x.iw (x.oc + 10 * c)).toNat.testBit 1
    · rcases (nmask_succ_c_nobit _ c j hb).1 h with h | h
      · exact hD.nb j h
      · subst h; exact hn
    · rcases (nmask_succ_c_bit _ c j hb).1 h with (h | h) | h
      · exact hD.nb j h
      · subst h; exact hi hb
      · subst h; exact hn
  eb j h := by
    rcases (emask_succ_c _ c j).1 h with h | h
    · exact hD.eb j h
    · subst h; exact he
  rnb := hD.rnb
  reb := hD.reb
  ct := hD.ct
  cc c' hc' := by
    by_cases h : c' = c
    · subst h; exact hc
    · exact hD.cc c' (by omega)
  cr := hD.cr
  cu := hD.cu

/-- One REC block's head resolved (its `all` list, name, type, the four counts). -/
theorem Done.srh {r : Nat} (hD : Done x x.tys.length x.cts.length r r 0)
    (hA : ∀ j, LS.W x (.rA r) j → Bnd x.m.nm.cells x.m.cap (x.LW.getD j 0#64).toNat)
    (hn : Bnd x.m.nm.cells x.m.cap (x.iw (x.or + 15 * r + 7)).toNat) (he : Bnd x.m.ex.cells x.m.cap (x.iw (x.or + 15 * r + 14)).toNat)
    (hc : (x.iw (x.or + 15 * r + 11)).toNat < 2 ^ 32 ∧ (x.iw (x.or + 15 * r + 10)).toNat < 2 ^ 32 ∧
      (x.iw (x.or + 15 * r + 9)).toNat < 2 ^ 32 ∧ (x.iw (x.or + 15 * r + 8)).toNat < 2 ^ 32) :
    Done x x.tys.length x.cts.length (r + 1) r 0 where
  lb j h := by
    rcases (lmask_succ_r _ r j).1 h with h | h
    · exact hD.lb j h
    · exact hA j h
  nb j h := by
    rcases (nmask_succ_r _ _ r j).1 h with h | h
    · exact hD.nb j h
    · subst h; exact hn
  eb j h := by
    rcases (emask_succ_r _ _ r j).1 h with h | h
    · exact hD.eb j h
    · subst h; exact he
  rnb := hD.rnb
  reb := hD.reb
  ct := hD.ct
  cc := hD.cc
  cr r' hr' := by
    by_cases h : r' = r
    · subst h; exact hc
    · exact hD.cr r' (by omega)
  cu := hD.cu

/-- One rule resolved. -/
theorem Done.sru {kh r u : Nat} (hD : Done x x.tys.length x.cts.length kh r u) (hr : r < x.rcs.length)
    (hu : u < rcnt x r)
    (hn : Bnd x.m.nm.cells x.m.cap (x.RW.getD (rbase x r + 4 * u + 1) 0#64).toNat)
    (he : Bnd x.m.ex.cells x.m.cap (x.RW.getD (rbase x r + 4 * u + 3) 0#64).toNat)
    (hc : (x.RW.getD (rbase x r + 4 * u + 2) 0#64).toNat < 2 ^ 32) :
    Done x x.tys.length x.cts.length kh r (u + 1) where
  lb := hD.lb
  nb := hD.nb
  eb := hD.eb
  rnb j h := by
    rcases (rnmask_succ_u hr hu j).1 h with h | h
    · exact hD.rnb j h
    · subst h; exact hn
  reb j h := by
    rcases (remask_succ_u hr hu j).1 h with h | h
    · exact hD.reb j h
    · subst h; exact he
  ct := hD.ct
  cc := hD.cc
  cr := hD.cr
  cu r' u' hr' hu' hd := by
    by_cases h : r' = r ∧ u' = u
    · obtain ⟨rfl, rfl⟩ := h; exact hc
    · exact hD.cu r' u' hr' hu' (by unfold rdone at hd ⊢; omega)

/-- A recursor's rules all resolved: the next recursor. -/
theorem Done.snext {kh r : Nat} (hD : Done x x.tys.length x.cts.length kh r (rcnt x r)) :
    Done x x.tys.length x.cts.length kh (r + 1) 0 where
  lb := hD.lb
  nb := hD.nb
  eb := hD.eb
  rnb j h := hD.rnb j ((rnmask_next r j).1 h)
  reb j h := hD.reb j ((remask_next r j).1 h)
  ct := hD.ct
  cc := hD.cc
  cr := hD.cr
  cu r' u' hr' hu' hd := hD.cu r' u' hr' hu' (by
    unfold rdone at hd ⊢
    by_cases h : r' = r
    · subst h; exact Or.inr ⟨rfl, hu'⟩
    · exact Or.inl (by omega))

end DoneSteps

section Views

variable {x : Args}

theorem offL_eq {off n : Nat} (h : off + n ≤ x.LW.length) (h8 : 8 * x.LW.length < 2 ^ 64) :
    x.offL (x.lb + BitVec.ofNat 64 (8 * off)) = off := by
  unfold Args.offL
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem offR_eq {off n : Nat} (h : off + n ≤ x.RW.length) (h8 : 8 * x.RW.length < 2 ^ 64) :
    x.offR (x.rb + BitVec.ofNat 64 (8 * off)) = off := by
  unfold Args.offR
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The words of a list field whose pointer and count words say `(lb + 8 off, n)`. -/
theorem LS.W_of {s : LS} {off n : Nat} (hp : x.iw (s.q x) = x.lb + BitVec.ofNat 64 (8 * off))
    (hn : (x.iw (s.q x + 1)).toNat = n) (h : off + n ≤ x.LW.length) (h8 : 8 * x.LW.length < 2 ^ 64)
    {j : Nat} (hj : j < n) : s.W x (off + j) := by
  unfold LS.W LS.off LS.len
  rw [hp, hn, offL_eq h h8]
  exact ⟨by omega, by omega⟩

theorem namesR_rsN (hm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) {w : BitVec 64} (hw : Bnd x.m.nm.cells x.m.cap w.toNat) :
    namesR x.p (x.ren.names.word w.toNat) = some (rsN x w).toNat := by
  obtain ⟨h1, h2⟩ := hm.at hw
  unfold namesR rsN
  rw [Array.getElem?_eq_getElem h1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.m.nm.cells.getD w.toNat 0#32).isLt; omega), ← h2]
  simp [Array.getD, h1]

theorem exprsR_rsE (hm : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap) {w : BitVec 64} (hw : Bnd x.m.ex.cells x.m.cap w.toNat) :
    exprsR x.p (x.ren.exprs.word w.toNat) = some (rsE x w).toNat := by
  obtain ⟨h1, h2⟩ := hm.at hw
  unfold exprsR rsE
  rw [Array.getElem?_eq_getElem h1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.m.ex.cells.getD w.toNat 0#32).isLt; omega), ← h2]
  simp [Array.getD, h1]

/-- A list whose words no resolved position meets is the same list after. -/
theorem listAt_keep {nm : Rsv} {f g : BitVec 64 → BitVec 64} {M N : Nat → Prop} {lb : BitVec 64}
    {L : List (BitVec 64)} {ptr cnt : BitVec 64} {xs : List Nat} (h : ListAt nm lb L ptr cnt xs)
    (hfree : ∀ off, ptr = lb + BitVec.ofNat 64 (8 * off) → off + xs.length ≤ L.length →
      ∀ j, j < xs.length → ¬ M (off + j) ∧ ¬ N (off + j)) :
    ListAt nm lb (sel f g M N L) ptr cnt xs := by
  obtain ⟨hc, off, hp, hl, hx⟩ := h
  refine ⟨hc, off, hp, by rw [sel_length]; exact hl, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hfree off hp hl j hj
  rw [hx j hj]; unfold wn; rw [sel_getD_none h1 h2]

theorem listAt_res {nm : Rsv} {g0 : Nat → Nat} {f g : BitVec 64 → BitVec 64} {M N : Nat → Prop} {lb : BitVec 64}
    {L : List (BitVec 64)} {ptr cnt : BitVec 64} {xs : List Nat} (h : ListAt rawR lb L ptr cnt xs)
    (hres : ∀ off, ptr = lb + BitVec.ofNat 64 (8 * off) → off + xs.length ≤ L.length →
      ∀ j, j < xs.length → M (off + j) ∧ nm (g0 (L.getD (off + j) 0#64).toNat) = some (f (L.getD (off + j) 0#64)).toNat) :
    ListAt nm lb (sel f g M N L) ptr cnt (xs.map g0) := by
  obtain ⟨hc, off, hp, hl, hx⟩ := h
  refine ⟨by rw [List.length_map]; exact hc, off, hp, by rw [sel_length, List.length_map]; exact hl, fun j hj => ?_⟩
  rw [List.length_map] at hj
  obtain ⟨h1, h2⟩ := hres off hp hl j hj
  have e : xs[j] = (L.getD (off + j) 0#64).toNat := by
    have := hx j hj; unfold rawR wn at this; exact Option.some.inj this
  rw [List.getElem_map, e, h2]; unfold wn; rw [sel_getD_M (by omega) h1]

end Views

section Final

variable {x : Args}

/-- The words of the final INDBUF at a TYPE block. -/
theorem iws_ty (L : Layout x) {i f : Nat} (hi : i < x.tys.length) (hf : f < 20) (h1 : f ≠ 10) (h2 : f ≠ 14) :
    (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.o + 20 * i + f) 0#64 = x.IW.getD (x.o + 20 * i + f) 0#64 :=
  sel_getD_none (fun h => by have := (nmask_ty L hi hf (Nat.le_refl _) (Nat.le_refl _)).1 h; omega)
    (fun h => by have := (emask_ty L hi hf (Nat.le_refl _) (Nat.le_refl _)).1 h; omega)

theorem iws_ct (L : Layout x) {c f : Nat} (hc : c < x.cts.length) (hf : f < 10) (h1 : f ≠ 6) (h2 : f ≠ 9)
    (h3 : f ≠ 2) :
    (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.oc + 10 * c + f) 0#64 =
      x.IW.getD (x.oc + 10 * c + f) 0#64 :=
  sel_getD_none (fun h => by have := (nmask_ct L hc hf (Nat.le_refl _) (Nat.le_refl _)).1 h; omega)
    (fun h => by have := (emask_ct L hc hf (Nat.le_refl _) (Nat.le_refl _)).1 h; omega)

theorem iws_rc (L : Layout x) {r f : Nat} (hr : r < x.rcs.length) (hf : f < 15) (h1 : f ≠ 7) (h2 : f ≠ 14) :
    (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + f) 0#64 =
      x.IW.getD (x.or + 15 * r + f) 0#64 :=
  sel_getD_none (fun h => by have := (nmask_rc L hr hf (Nat.le_refl _) (Nat.le_refl _)).1 h; omega)
    (fun h => by have := (emask_rc L hr hf (Nat.le_refl _) (Nat.le_refl _)).1 h; omega)

/-- A raw list field of a block, resolved: every word of it is resolved and its id bound. -/
theorem list_res (L : Layout x) (hD : Done x x.tys.length x.cts.length x.rcs.length x.rcs.length 0)
    (hnm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) (hl8 : 8 * x.LW.length < 2 ^ 64) {s : LS} (hs : s.ok x)
    (hd : s.done x.tys.length x.rcs.length) {xs : List Nat}
    (h : ListAt rawR x.lb x.LW (x.iw (s.q x)) (x.iw (s.q x + 1)) xs) :
    ListAt (namesR x.p) x.lb (LWs x x.tys.length x.rcs.length) (x.iw (s.q x)) (x.iw (s.q x + 1)) (xs.map x.ren.names.word) := by
  have hc := h.1
  refine listAt_res h (fun off hp hl j hj => ?_)
  have hW := LS.W_of hp hc hl hl8 hj
  have hM := (lmask_at L (Nat.le_refl _) (Nat.le_refl _) hs hW).2 hd
  exact ⟨hM, namesR_rsN hnm (hD.lb _ hM)⟩

/-- A raw list field of a block that is not resolved (a `levelParams` list). -/
theorem list_keep (L : Layout x) (hl8 : 8 * x.LW.length < 2 ^ 64) {s : LS} (hs : s.ok x)
    (hd : ¬ s.done x.tys.length x.rcs.length) {xs : List Nat}
    (h : ListAt rawR x.lb x.LW (x.iw (s.q x)) (x.iw (s.q x + 1)) xs) :
    ListAt rawR x.lb (LWs x x.tys.length x.rcs.length) (x.iw (s.q x)) (x.iw (s.q x + 1)) xs := by
  have hc := h.1
  refine listAt_keep h (fun off hp hl j hj => ⟨fun hM => ?_, fun h => h⟩)
  exact hd ((lmask_at L (Nat.le_refl _) (Nat.le_refl _) hs (LS.W_of hp hc hl hl8 hj)).1 hM)

theorem ty_view (L : Layout x) (hD : Done x x.tys.length x.cts.length x.rcs.length x.rcs.length 0)
    (hlen : x.o + 20 * x.tys.length ≤ x.IW.length)
    (hnm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap)
    (hl8 : 8 * x.LW.length < 2 ^ 64) {i : Nat} (hi : i < x.tys.length)
    (ht : TyAt rawR rawR x.lb x.LW x.IW (x.o + 20 * i) x.tys[i]) :
    TyAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
      (IWs x x.tys.length x.cts.length x.rcs.length) (x.o + 20 * i) (mixTy x.ren.names.word x.ren.exprs.word x.tys[i]) := by
  have hw : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 →
      wn (IWs x x.tys.length x.cts.length x.rcs.length) (x.o + 20 * i + f) = wn x.IW (x.o + 20 * i + f) :=
    fun f hf h1 h2 => by unfold wn; rw [iws_ty L hi hf h1 h2]
  have hg : ∀ f, f < 20 → f ≠ 10 → f ≠ 14 →
      (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.o + 20 * i + f) 0 = x.iw (x.o + 20 * i + f) :=
    fun f hf h1 h2 => iws_ty L hi hf h1 h2
  have hnM := (nmask_ty L hi (f := 10) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    (kt := x.tys.length)).2 ⟨hi, rfl⟩
  have heM := (emask_ty L hi (f := 14) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    (kt := x.tys.length)).2 ⟨hi, rfl⟩
  have hnE : ¬ nmask x x.tys.length x.cts.length x.rcs.length (x.o + 20 * i + 14) := fun h => by
    have := (nmask_ty L hi (f := 14) (by omega) (Nat.le_refl _) (Nat.le_refl _)).1 h; omega
  have h10 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.o + 20 * i + 10) 0#64 =
      rsN x (x.IW.getD (x.o + 20 * i + 10) 0#64) := sel_getD_M (by omega) hnM
  have h14 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.o + 20 * i + 14) 0#64 =
      rsE x (x.IW.getD (x.o + 20 * i + 14) 0#64) := sel_getD_N (by omega) hnE heM
  have h0 := hw 0 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at h0
  exact {
    flags := by rw [h0]; exact ht.flags
    all := by
      rw [hg 1 (by omega) (by omega) (by omega), hg 2 (by omega) (by omega) (by omega)]
      exact list_res (s := .tA i) L hD hnm hl8 hi hi ht.all
    ctors := by
      rw [hg 3 (by omega) (by omega) (by omega), hg 4 (by omega) (by omega) (by omega)]
      exact list_res (s := .tC i) L hD hnm hl8 hi hi ht.ctors
    isRec := by rw [hw 5 (by omega) (by omega) (by omega)]; exact ht.isRec
    isUnsafe := by rw [hw 7 (by omega) (by omega) (by omega)]; exact ht.isUnsafe
    lps := by
      rw [hg 8 (by omega) (by omega) (by omega), hg 9 (by omega) (by omega) (by omega)]
      exact list_keep (s := .tL i) L hl8 hi (fun h => h) ht.lps
    name := by
      have e : x.tys[i].cv.name = (x.IW.getD (x.o + 20 * i + 10) 0#64).toNat := by
        have := ht.name; unfold rawR wn at this; exact Option.some.inj this
      show namesR x.p (x.ren.names.word x.tys[i].cv.name) = _
      unfold wn; rw [h10, e]; exact namesR_rsN hnm (hD.nb _ hnM)
    numIndices := by rw [hw 11 (by omega) (by omega) (by omega)]; exact ht.numIndices
    numNested := by rw [hw 12 (by omega) (by omega) (by omega)]; exact ht.numNested
    numParams := by rw [hw 13 (by omega) (by omega) (by omega)]; exact ht.numParams
    type := by
      have e : x.tys[i].cv.type = (x.IW.getD (x.o + 20 * i + 14) 0#64).toNat := by
        have := ht.type; unfold rawR wn at this; exact Option.some.inj this
      show exprsR x.p (x.ren.exprs.word x.tys[i].cv.type) = _
      unfold wn; rw [h14, e]; exact exprsR_rsE hex (hD.eb _ heM)
    isImpredicative := by rw [hw 15 (by omega) (by omega) (by omega)]; exact ht.isImpredicative
    isK := by rw [hw 16 (by omega) (by omega) (by omega)]; exact ht.isK
    hasProjections := by rw [hw 17 (by omega) (by omega) (by omega)]; exact ht.hasProjections
    hasEta := by rw [hw 18 (by omega) (by omega) (by omega)]; exact ht.hasEta
    hasLargeElim := by rw [hw 19 (by omega) (by omega) (by omega)]; exact ht.hasLargeElim }

theorem ct_view (L : Layout x) (hD : Done x x.tys.length x.cts.length x.rcs.length x.rcs.length 0)
    (hlen : x.oc + 10 * x.cts.length ≤ x.IW.length)
    (hnm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap)
    (hl8 : 8 * x.LW.length < 2 ^ 64) {c : Nat} (hc : c < x.cts.length)
    (ht : CtAt rawR rawR x.lb x.LW x.IW (x.oc + 10 * c) x.cts[c]) :
    CtAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
      (IWs x x.tys.length x.cts.length x.rcs.length) (x.oc + 10 * c) (mixCt x.ren.names.word x.ren.exprs.word x.cts[c]) := by
  have hw : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 →
      wn (IWs x x.tys.length x.cts.length x.rcs.length) (x.oc + 10 * c + f) = wn x.IW (x.oc + 10 * c + f) :=
    fun f hf h1 h2 h3 => by unfold wn; rw [iws_ct L hc hf h1 h2 h3]
  have hg : ∀ f, f < 10 → f ≠ 6 → f ≠ 9 → f ≠ 2 →
      (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.oc + 10 * c + f) 0 = x.iw (x.oc + 10 * c + f) :=
    fun f hf h1 h2 h3 => iws_ct L hc hf h1 h2 h3
  have hnM := (nmask_ct L hc (f := 6) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    (kc := x.cts.length)).2 ⟨hc, Or.inl rfl⟩
  have heM := (emask_ct L hc (f := 9) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    (kc := x.cts.length)).2 ⟨hc, rfl⟩
  have hnE : ¬ nmask x x.tys.length x.cts.length x.rcs.length (x.oc + 10 * c + 9) := fun h => by
    have := (nmask_ct L hc (f := 9) (by omega) (Nat.le_refl _) (Nat.le_refl _)).1 h; omega
  have h6 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.oc + 10 * c + 6) 0#64 =
      rsN x (x.IW.getD (x.oc + 10 * c + 6) 0#64) := sel_getD_M (by omega) hnM
  have h9 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.oc + 10 * c + 9) 0#64 =
      rsE x (x.IW.getD (x.oc + 10 * c + 9) 0#64) := sel_getD_N (by omega) hnE heM
  have h0 := hw 0 (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at h0
  exact {
    hasCidx := by rw [h0]; exact ht.hasCidx
    hasInduct := by rw [h0]; exact ht.hasInduct.trans (by show _ = (x.cts[c].induct.map _).isSome; rw [Option.isSome_map])
    cidx := by rw [hw 1 (by omega) (by omega) (by omega) (by omega)]; exact ht.cidx
    induct := by
      have hi := ht.induct
      have hb := ht.hasInduct
      show OptIdAt _ _ (x.cts[c].induct.map x.ren.names.word)
      revert hi hb
      cases x.cts[c].induct with
      | none => intro _ _; trivial
      | some v =>
        intro hi hb
        have e : v = (x.IW.getD (x.oc + 10 * c + 2) 0#64).toNat := by
          unfold OptIdAt rawR wn at hi; exact Option.some.inj hi
        have hbit : (x.iw (x.oc + 10 * c)).toNat.testBit 1 = true := by
          unfold wn at hb; simp only [Option.isSome_some] at hb; exact hb
        have hM := (nmask_ct L hc (f := 2) (by omega) (Nat.le_refl _) (Nat.le_refl _)
          (kc := x.cts.length) (kh := x.rcs.length)).2 ⟨hc, Or.inr ⟨rfl, hbit⟩⟩
        show namesR x.p (x.ren.names.word v) = some (wn _ _)
        unfold wn; rw [IWs, sel_getD_M (by omega) hM, e]; exact namesR_rsN hnm (hD.nb _ hM)
    isUnsafe := by rw [hw 3 (by omega) (by omega) (by omega) (by omega)]; exact ht.isUnsafe
    lps := by
      rw [hg 4 (by omega) (by omega) (by omega) (by omega), hg 5 (by omega) (by omega) (by omega) (by omega)]
      exact list_keep (s := .cL c) L hl8 hc (fun h => h) ht.lps
    name := by
      have e : x.cts[c].cv.name = (x.IW.getD (x.oc + 10 * c + 6) 0#64).toNat := by
        have := ht.name; unfold rawR wn at this; exact Option.some.inj this
      show namesR x.p (x.ren.names.word x.cts[c].cv.name) = _
      unfold wn; rw [h6, e]; exact namesR_rsN hnm (hD.nb _ hnM)
    numFields := by rw [hw 7 (by omega) (by omega) (by omega) (by omega)]; exact ht.numFields
    numParams := by rw [hw 8 (by omega) (by omega) (by omega) (by omega)]; exact ht.numParams
    type := by
      have e : x.cts[c].cv.type = (x.IW.getD (x.oc + 10 * c + 9) 0#64).toNat := by
        have := ht.type; unfold rawR wn at this; exact Option.some.inj this
      show exprsR x.p (x.ren.exprs.word x.cts[c].cv.type) = _
      unfold wn; rw [h9, e]; exact exprsR_rsE hex (hD.eb _ heM) }

theorem rc_view (L : Layout x) (hD : Done x x.tys.length x.cts.length x.rcs.length x.rcs.length 0)
    (hlen : x.or + 15 * x.rcs.length ≤ x.IW.length)
    (hnm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap)
    (hl8 : 8 * x.LW.length < 2 ^ 64) {r : Nat} (hr : r < x.rcs.length)
    (ht : RcAt rawR rawR x.lb x.LW x.IW (x.or + 15 * r) x.rcs[r]) :
    RcAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
      (IWs x x.tys.length x.cts.length x.rcs.length) (x.or + 15 * r) (mixRc x.ren.names.word x.ren.exprs.word x.rcs[r]) := by
  have hw : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 →
      wn (IWs x x.tys.length x.cts.length x.rcs.length) (x.or + 15 * r + f) = wn x.IW (x.or + 15 * r + f) :=
    fun f hf h1 h2 => by unfold wn; rw [iws_rc L hr hf h1 h2]
  have hg : ∀ f, f < 15 → f ≠ 7 → f ≠ 14 →
      (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + f) 0 = x.iw (x.or + 15 * r + f) :=
    fun f hf h1 h2 => iws_rc L hr hf h1 h2
  have hnM := (nmask_rc L hr (f := 7) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    (kh := x.rcs.length)).2 ⟨hr, rfl⟩
  have heM := (emask_rc L hr (f := 14) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    (kh := x.rcs.length)).2 ⟨hr, rfl⟩
  have hnE : ¬ nmask x x.tys.length x.cts.length x.rcs.length (x.or + 15 * r + 14) := fun h => by
    have := (nmask_rc L hr (f := 14) (by omega) (Nat.le_refl _) (Nat.le_refl _)).1 h; omega
  have h7 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + 7) 0#64 =
      rsN x (x.IW.getD (x.or + 15 * r + 7) 0#64) := sel_getD_M (by omega) hnM
  have h14 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + 14) 0#64 =
      rsE x (x.IW.getD (x.or + 15 * r + 14) 0#64) := sel_getD_N (by omega) hnE heM
  exact {
    all := by
      rw [hg 1 (by omega) (by omega) (by omega), hg 2 (by omega) (by omega) (by omega)]
      exact list_res (s := .rA r) L hD hnm hl8 hr hr ht.all
    isUnsafe := by rw [hw 3 (by omega) (by omega) (by omega)]; exact ht.isUnsafe
    k := by rw [hw 4 (by omega) (by omega) (by omega)]; exact ht.k
    lps := by
      rw [hg 5 (by omega) (by omega) (by omega), hg 6 (by omega) (by omega) (by omega)]
      exact list_keep (s := .rL r) L hl8 hr (fun h => h) ht.lps
    name := by
      have e : x.rcs[r].cv.name = (x.IW.getD (x.or + 15 * r + 7) 0#64).toNat := by
        have := ht.name; unfold rawR wn at this; exact Option.some.inj this
      show namesR x.p (x.ren.names.word x.rcs[r].cv.name) = _
      unfold wn; rw [h7, e]; exact namesR_rsN hnm (hD.nb _ hnM)
    numIndices := by rw [hw 8 (by omega) (by omega) (by omega)]; exact ht.numIndices
    numMinors := by rw [hw 9 (by omega) (by omega) (by omega)]; exact ht.numMinors
    numMotives := by rw [hw 10 (by omega) (by omega) (by omega)]; exact ht.numMotives
    numParams := by rw [hw 11 (by omega) (by omega) (by omega)]; exact ht.numParams
    type := by
      have e : x.rcs[r].cv.type = (x.IW.getD (x.or + 15 * r + 14) 0#64).toNat := by
        have := ht.type; unfold rawR wn at this; exact Option.some.inj this
      show exprsR x.p (x.ren.exprs.word x.rcs[r].cv.type) = _
      unfold wn; rw [h14, e]; exact exprsR_rsE hex (hD.eb _ heM) }

/-- The raw rules of recursor `r`: their RULEBUF offset is `rbase`, their count `rcnt`. -/
theorem rules_base (hr8 : 8 * x.RW.length < 2 ^ 64) {r : Nat} {rules : List RuleRec}
    (hu : RulesAt rawR rawR x.rb x.RW (x.iw (x.or + 15 * r + 12)) (x.iw (x.or + 15 * r + 13)) rules) :
    rcnt x r = rules.length ∧ rbase x r + 4 * rules.length ≤ x.RW.length ∧
      ∀ u (hu : u < rules.length), RuR rawR rawR x.RW (rbase x r + 4 * u) rules[u] := by
  obtain ⟨hc, off, hp, hl, hx⟩ := hu
  have hb : rbase x r = off := by unfold rbase; rw [hp]; exact offR_eq hl hr8
  exact ⟨hc, by rw [hb]; exact hl, fun u hu => by rw [hb]; exact hx u hu⟩

theorem rules_view (L : Layout x) (hD : Done x x.tys.length x.cts.length x.rcs.length x.rcs.length 0)
    (hlen : x.or + 15 * x.rcs.length ≤ x.IW.length)
    (hnm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap)
    (hr8 : 8 * x.RW.length < 2 ^ 64) {r : Nat} (hr : r < x.rcs.length)
    (hu : RulesAt rawR rawR x.rb x.RW (x.IW.getD (x.or + 15 * r + 12) 0) (x.IW.getD (x.or + 15 * r + 13) 0)
      x.rcs[r].rules) :
    RulesAt (namesR x.p) (exprsR x.p) x.rb (RWs x x.rcs.length 0)
      ((IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + 12) 0)
      ((IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + 13) 0) (x.rcs[r].rules.map (ruleIds x.ren.names.word x.ren.exprs.word)) := by
  have h12 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + 12) 0 =
      x.IW.getD (x.or + 15 * r + 12) 0 := iws_rc L hr (f := 12) (by omega) (by omega) (by omega)
  have h13 : (IWs x x.tys.length x.cts.length x.rcs.length).getD (x.or + 15 * r + 13) 0 =
      x.IW.getD (x.or + 15 * r + 13) 0 := iws_rc L hr (f := 13) (by omega) (by omega) (by omega)
  rw [h12, h13]
  obtain ⟨hc, off, hp, hl, hx⟩ := hu
  have hb : rbase x r = off := by unfold rbase; rw [show x.iw (x.or + 15 * r + 12) = _ from hp]; exact offR_eq hl hr8
  have hcn : rcnt x r = x.rcs[r].rules.length := hc
  refine ⟨by rw [List.length_map]; exact hc, off, hp, by rw [RWs, sel_length, List.length_map]; exact hl, fun u hu => ?_⟩
  rw [List.length_map] at hu
  obtain ⟨h1, h2, h3⟩ := hx u hu
  rw [List.getElem_map]
  have hu' : u < rcnt x r := by omega
  have hd : rdone x.rcs.length 0 r u := Or.inl hr
  have m1 := (rnmask_at L hr hu' (f := 1) (by omega) (kr := x.rcs.length) (ku := 0)).2 ⟨hd, rfl⟩
  have m3 := (remask_at L hr hu' (f := 3) (by omega) (kr := x.rcs.length) (ku := 0)).2 ⟨hd, rfl⟩
  have n3 : ¬ rnmask x x.rcs.length 0 (rbase x r + 4 * u + 3) := fun h => by
    have := (rnmask_at L hr hu' (f := 3) (by omega)).1 h; omega
  have n2 : ¬ rnmask x x.rcs.length 0 (rbase x r + 4 * u + 2) := fun h => by
    have := (rnmask_at L hr hu' (f := 2) (by omega)).1 h; omega
  have e2 : ¬ remask x x.rcs.length 0 (rbase x r + 4 * u + 2) := fun h => by
    have := (remask_at L hr hu' (f := 2) (by omega)).1 h; omega
  rw [hb] at m1 m3 n3 n2 e2
  refine ⟨?_, ?_, ?_⟩
  · have e : x.rcs[r].rules[u].ctor = (x.RW.getD (off + 4 * u + 1) 0#64).toNat := by
      unfold rawR wn at h1; exact Option.some.inj h1
    show namesR x.p (x.ren.names.word x.rcs[r].rules[u].ctor) = _
    unfold wn; rw [RWs, sel_getD_M (by omega) m1, e]
    exact namesR_rsN hnm (hD.rnb _ (by rw [← hb] at m1 ⊢; exact m1))
  · unfold wn; rw [RWs, sel_getD_none n2 e2]; exact h2
  · have e : x.rcs[r].rules[u].rhs = (x.RW.getD (off + 4 * u + 3) 0#64).toNat := by
      unfold rawR wn at h3; exact Option.some.inj h3
    show exprsR x.p (x.ren.exprs.word x.rcs[r].rules[u].rhs) = _
    unfold wn; rw [RWs, sel_getD_N (by omega) n3 m3, e]
    exact exprsR_rsE hex (hD.reb _ (by rw [← hb] at m3 ⊢; exact m3))

theorem counts_ok (hD : Done x x.tys.length x.cts.length x.rcs.length x.rcs.length 0)
    (hT : TysAt rawR rawR x.lb x.LW x.IW x.o x.tys) (hC : CtsAt rawR rawR x.lb x.LW x.IW x.oc x.cts)
    (hR : RcsAt rawR rawR x.lb x.LW x.IW x.or x.rcs) (hU : RcsRules rawR rawR x.rb x.RW x.IW x.or x.rcs)
    (hr8 : 8 * x.RW.length < 2 ^ 64) :
    CountsOK x.tys x.cts x.rcs := by
  refine ⟨fun t ht => ?_, fun c hc => ?_, fun r hr => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    have h := hT.2 i hi
    obtain ⟨a, b, d⟩ := hD.ct i hi
    rw [← h.numParams, ← h.numIndices, ← h.numNested]
    exact ⟨a, b, d⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have h := hC.2 i hi
    obtain ⟨a, b, d⟩ := hD.cc i hi
    refine ⟨by rw [← h.numParams]; exact a, by rw [← h.numFields]; exact b, fun v hv => ?_⟩
    have hb : (x.iw (x.oc + 10 * i)).toNat.testBit 0 = true := by
      have := h.hasCidx; rw [hv] at this; exact this
    have hcx := h.cidx
    rw [hv] at hcx
    unfold OptNatAt at hcx
    rw [← hcx]; exact d hb
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have h := hR.2 i hi
    obtain ⟨a, b, d, e⟩ := hD.cr i hi
    refine ⟨by rw [← h.numParams]; exact a, by rw [← h.numMotives]; exact b, by rw [← h.numMinors]; exact d,
      by rw [← h.numIndices]; exact e, fun ru hru => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 hru
    obtain ⟨hcn, -, hx⟩ := rules_base hr8 (hU i hi)
    have h2 := (hx u hu).2.1
    rw [← h2]
    exact hD.cu i u hi (by omega) (Or.inl hi)

theorem res_views (L : Layout x) (hD : Done x x.tys.length x.cts.length x.rcs.length x.rcs.length 0)
    (hT : TysAt rawR rawR x.lb x.LW x.IW x.o x.tys) (hC : CtsAt rawR rawR x.lb x.LW x.IW x.oc x.cts)
    (hR : RcsAt rawR rawR x.lb x.LW x.IW x.or x.rcs) (hU : RcsRules rawR rawR x.rb x.RW x.IW x.or x.rcs)
    (hnm : Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap) (hex : Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap)
    (hl8 : 8 * x.LW.length < 2 ^ 64) (hr8 : 8 * x.RW.length < 2 ^ 64) :
    TysAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
        (IWs x x.tys.length x.cts.length x.rcs.length) x.o (mT x) ∧
      CtsAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
        (IWs x x.tys.length x.cts.length x.rcs.length) x.oc (mC x) ∧
      RcsAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
        (IWs x x.tys.length x.cts.length x.rcs.length) x.or (mR x) ∧
      RcsRules (namesR x.p) (exprsR x.p) x.rb (RWs x x.rcs.length 0)
        (IWs x x.tys.length x.cts.length x.rcs.length) x.or (mR x) ∧
      CountsOK (mT x) (mC x) (mR x) := by
  have hIl : (IWs x x.tys.length x.cts.length x.rcs.length).length = x.IW.length := sel_length
  unfold mT mC mR
  refine ⟨⟨by rw [hIl, List.length_map]; exact hT.1, fun i hi => ?_⟩, ⟨by rw [hIl, List.length_map]; exact hC.1, fun c hc => ?_⟩,
    ⟨by rw [hIl, List.length_map]; exact hR.1, fun r hr => ?_⟩, fun r hr => ?_, (counts_ok hD hT hC hR hU hr8).mix _ _⟩
  · rw [List.length_map] at hi; rw [List.getElem_map]; exact ty_view L hD hT.1 hnm hex hl8 hi (hT.2 i hi)
  · rw [List.length_map] at hc; rw [List.getElem_map]; exact ct_view L hD hC.1 hnm hex hl8 hc (hC.2 c hc)
  · rw [List.length_map] at hr; rw [List.getElem_map]; exact rc_view L hD hR.1 hnm hex hl8 hr (hR.2 r hr)
  · rw [List.length_map] at hr; rw [List.getElem_map]; exact rules_view L hD hR.1 hnm hex hr8 hr (hU r hr)

end Final

end ConLecheX86.Prove.F1.PaIndRes
