import ConLecheX86.F2.Prove.Lvl.Nf.GoCuts

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

theorem getD_set_eq' {α : Type} {l : List α} {i : Nat} {v z : α} (h : i < l.length) : (l.set i v).getD i z = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem getD_set_ne' {α : Type} {l : List α} {i j : Nat} {v z : α} (h : i ≠ j) : (l.set i v).getD j z = l.getD j z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, List.getD_eq_getElem?_getD]

/-! ## The pool -/

theorem SameBelow.refl (n : Nat) (W : List (BitVec 64)) : SameBelow n W W := ⟨rfl, fun _ _ => rfl⟩

theorem SameBelow.trans {n m : Nat} {W W' W'' : List (BitVec 64)} (h : SameBelow n W W') (k : SameBelow m W' W'') (hn : n ≤ m) : SameBelow n W W'' :=
  ⟨k.1.trans h.1, fun j hj => (k.2 j (by omega)).trans (h.2 j hj)⟩

theorem SameBelow.pcs {n : Nat} {W W' : List (BitVec 64)} (h : SameBelow n W W') {f m : Nat} (hf : 5 * (f + m) ≤ n) : pcs W' f m = pcs W f m :=
  pcs_congr fun j _ hj => h.2 j (by omega)

theorem slice_pcs {st : Store} {f : Fr} {d : Nat} {σ : St} (h : StOK st f d σ) {a e : Nat} (ha : a ≤ e) (he : e ≤ σ.pool.length) : σ.slice a e = pcs f.W a (e - a) := by
  unfold St.slice; rw [h.pool]; exact pcs_slice _ ha he

theorem StOK.write {st : Store} {f : Fr} {d : Nat} {σ : St} (h : StOK st f d σ) {W' : List (BitVec 64)} (hw : SameBelow (5 * σ.pool.length) f.W W') : StOK st { f with W := W' } d σ :=
  ⟨h.tab, h.sum, h.left, h.dep, h.np, h.par, by rw [← h.wlen]; exact hw.1, by rw [hw.pcs (by omega)]; exact h.pool, h.room, h.mem⟩

theorem StOK.grow {st : Store} {f : Fr} {d : Nat} {σ : St} (h : StOK st f d σ) {M : List Piece} (hM : pcs f.W σ.pool.length M.length = M) (hl : σ.pool.length + M.length ≤ 5200) (b : Nat) :
    StOK st f d { σ with pool := σ.pool ++ M, b := b } := by
  refine ⟨h.tab, h.sum, h.left, h.dep, h.np, h.par, h.wlen, ?_, ?_, fun q hq => ?_⟩
  · show σ.pool ++ M = pcs f.W 0 (σ.pool ++ M).length
    rw [List.length_append, pcs_append, Nat.zero_add, hM, ← h.pool]
  · show (σ.pool ++ M).length ≤ 5200
    rw [List.length_append]; exact hl
  · show q.2.2 ≤ (σ.pool ++ M).length
    rw [List.length_append]; have := h.mem q hq; omega

theorem StOK.nest {st : Store} {f : Fr} {d d' : Nat} {σ : St} (h : StOK st f d σ) {v : BitVec 32} (hv : v.toNat = d') : StOK st { f with dep := v } d' σ :=
  ⟨h.tab, h.sum, h.left, hv, h.np, h.par, h.wlen, h.pool, h.room, h.mem⟩

theorem StOK.name {st : Store} {f : Fr} {d : Nat} {σ : St} (h : StOK st f d σ) {v : BitVec 32} {x : Name} (hv : v.toNat = σ.par.length + 1) (hl : σ.par.length < 256) :
    StOK st { f with np := v } d { σ with par := σ.par ++ [x] } :=
  ⟨h.tab, h.sum, h.left, h.dep, by rw [List.length_append]; exact hv, by rw [List.length_append]; exact hl, h.wlen, h.pool, h.room, h.mem⟩

theorem Ok.grow {σ : St} (h : Ok σ) {M : List Piece} (hM : ∀ p ∈ M, p.Fit) (hl : σ.pool.length + M.length ≤ 5200) {b : Nat} (hb : b ≤ 4194304) : Ok { σ with pool := σ.pool ++ M, b := b } := by
  refine ⟨fun q hq => ?_, h.cnt, ?_, h.par, fun p hp => (List.mem_append.1 hp).elim (h.fit p) (hM p), hb⟩
  · have := h.memo q hq
    exact ⟨this.1, by show q.2.2 ≤ (σ.pool ++ M).length; rw [List.length_append]; omega⟩
  · show (σ.pool ++ M).length ≤ 5200
    rw [List.length_append]; exact hl

theorem Ok.name {σ : St} (h : Ok σ) {x : Name} (hl : σ.par.length < 256) : Ok { σ with par := σ.par ++ [x] } :=
  ⟨h.memo, h.cnt, h.pool, by show (σ.par ++ [x]).length ≤ 256; rw [List.length_append]; exact hl, h.fit, h.steps⟩

/-- Pieces read from words fit. -/
theorem fit_pcs (W : List (BitVec 64)) (f n : Nat) : ∀ p ∈ pcs W f n, p.Fit := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  refine ⟨(BitVec.setWidth 32 (W.getD (5 * i + 4) 0#64)).isLt, ?_⟩
  show (W.getD (5 * i + 4) 0#64 >>> 32).toNat < _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (W.getD (5 * i + 4) 0#64).isLt
  omega

/-! ## The table -/

theorem taken_set {bits : List (BitVec 64)} (hl : bits.length = 32) {i j : Nat} (hi : i < 2048) :
    taken (bits.set (i / 64) (bits.getD (i / 64) 0#64 ||| 1#64 <<< (i % 64))) j = (decide (j = i) || taken bits j) := by
  unfold taken
  by_cases h : i / 64 = j / 64
  · rw [← h, getD_set_eq' (by omega), BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have h1 : (1#64).getLsbD (j % 64 - i % 64) = decide (j % 64 - i % 64 = 0) := by
      rw [BitVec.getLsbD_one]; simp
    rw [h1, Bool.or_comm]
    congr 1
    have : j % 64 < 64 := Nat.mod_lt _ (by decide)
    by_cases e : j = i
    · subst e; simp [this]
    · have : j % 64 ≠ i % 64 := by omega
      simp only [e, decide_false]
      by_cases k : j % 64 < i % 64
      · simp [k]
      · simp only [show ¬ (j % 64 - i % 64 = 0) by omega, decide_false, Bool.and_false]
  · rw [getD_set_ne' h, show decide (j = i) = false by exact decide_eq_false (by rintro rfl; exact h rfl), Bool.false_or]

/-- The entry's three units, written. -/
def putTab (tab : List (BitVec 32)) (i : Nat) (h f e : BitVec 32) : List (BitVec 32) := ((tab.set (4 * i) h).set (4 * i + 2) f).set (4 * i + 3) e

theorem putTab_ne {tab : List (BitVec 32)} {i j : Nat} {h f e : BitVec 32} (hj : j < 4 * i ∨ 4 * i + 4 ≤ j) : (putTab tab i h f e).getD j 0#32 = tab.getD j 0#32 := by
  unfold putTab; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega)]

theorem putTab_0 {tab : List (BitVec 32)} {i : Nat} {h f e : BitVec 32} (hl : 4 * i + 4 ≤ tab.length) : (putTab tab i h f e).getD (4 * i) 0#32 = h := by
  unfold putTab; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_eq' (by omega)]
theorem putTab_2 {tab : List (BitVec 32)} {i : Nat} {h f e : BitVec 32} (hl : 4 * i + 4 ≤ tab.length) : (putTab tab i h f e).getD (4 * i + 2) 0#32 = f := by
  unfold putTab; rw [getD_set_ne' (by omega), getD_set_eq' (by simp only [List.length_set]; omega)]
theorem putTab_3 {tab : List (BitVec 32)} {i : Nat} {h f e : BitVec 32} (hl : 4 * i + 4 ≤ tab.length) : (putTab tab i h f e).getD (4 * i + 3) 0#32 = e := by
  unfold putTab; rw [getD_set_eq' (by simp only [List.length_set]; omega)]

/-- **A list is kept**: the first free place `i = home h + e` takes the level at `h` with its list `r`. -/
theorem TabOK.put {st : Store} {bits : List (BitVec 64)} {tab : List (BitVec 32)} {memo : List (Level × Nat × Nat)} (H : TabOK st bits tab memo) {h i e : Nat} {l : Level} {r : Nat × Nat}
    {vh vf ve : BitVec 32} (hd : st.decodeL h = some l) (hnew : ∀ q ∈ memo, q.1 ≠ l) (hm : memo.length < 1000) (hi : i = (home h + e) % 2048) (he : e < 2048)
    (hrun : ∀ j, j < e → taken bits ((home h + j) % 2048) = true) (hfree : taken bits i = false) (hvh : vh.toNat = h) (hvf : vf.toNat = 33096 + 40 * r.1) (hve : ve.toNat = 33096 + 40 * r.2)
    (hr : r.1 ≤ r.2) (hr' : r.2 ≤ 5200) :
    TabOK st (bits.set (i / 64) (bits.getD (i / 64) 0#64 ||| 1#64 <<< (i % 64))) (putTab tab i vh vf ve) ((l, r) :: memo) := by
  obtain ⟨sl, s1, s2, s3, s4, s5, s6⟩ := H.slots
  have hi2 : i < 2048 := by rw [hi]; exact Nat.mod_lt _ (by decide)
  have hnm : i ∉ sl := fun hm => by have := (s2 i hi2).2 hm; rw [hfree] at this; exact absurd this (by decide)
  have htl := H.tlen
  have hmon : ∀ j, taken bits j = true → taken (bits.set (i / 64) (bits.getD (i / 64) 0#64 ||| 1#64 <<< (i % 64))) j = true := fun j hj => by
    rw [taken_set H.blen hi2, hj, Bool.or_true]
  refine ⟨by rw [List.length_set]; exact H.blen, by unfold putTab; simp only [List.length_set]; exact H.tlen, by simp only [List.length_cons]; omega, ?_, i :: sl, List.nodup_cons.2 ⟨hnm, s1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hx => by obtain ⟨q, hq, e⟩ := List.mem_map.1 hx; exact hnew q hq e, H.keys⟩
  · intro j hj
    rw [taken_set H.blen hi2, List.mem_cons, ← s2 j hj, Bool.or_eq_true, decide_eq_true_eq]
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hi2
    · exact s3 j hj
  · simp only [List.length_cons, s4]
  · intro p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨?_, ?_, ?_, hr, hr'⟩
      · show st.decodeL (((putTab tab i vh vf ve).getD (4 * i) 0#32).toNat) = some l
        rw [putTab_0 (by omega), hvh]; exact hd
      · show ((putTab tab i vh vf ve).getD (4 * i + 2) 0#32).toNat = _
        rw [putTab_2 (by omega)]; exact hvf
      · show ((putTab tab i vh vf ve).getD (4 * i + 3) 0#32).toNat = _
        rw [putTab_3 (by omega)]; exact hve
    · have hpi : p.1 ≠ i := by rintro rfl; exact hnm (List.of_mem_zip hp).1
      obtain ⟨e1, e2, e3, e4⟩ := s5 p hp
      exact ⟨by rw [putTab_ne (by omega)]; exact e1, by rw [putTab_ne (by omega)]; exact e2, by rw [putTab_ne (by omega)]; exact e3, e4⟩
  · intro j hjm
    rcases List.mem_cons.1 hjm with rfl | hj
    · refine ⟨e, ?_, he, fun j' hj' => ?_⟩
      · rw [putTab_0 (by omega), hvh]; exact hi
      · rw [putTab_0 (by omega), hvh]; exact hmon _ (hrun j' hj')
    · have hji : j ≠ i := by rintro rfl; exact hnm hj
      obtain ⟨dd, d1, d2, d3⟩ := s6 j hj
      exact ⟨dd, by rw [putTab_ne (by omega)]; exact d1, d2, fun j' hj' => by rw [putTab_ne (by omega)]; exact hmon _ (d3 j' hj')⟩

theorem StOK.kept {st : Store} {f : Fr} {d : Nat} {σ : St} (H : StOK st f d σ) {h i e n : Nat} {l : Level} {r : Nat × Nat} {vh vf ve v : BitVec 32} (hd : st.decodeL h = some l) (hnew : σ.get l = none)
    (hn : σ.left = n + 1) (hi : i = (home h + e) % 2048) (he : e < 2048) (hrun : ∀ j, j < e → taken f.bits ((home h + j) % 2048) = true) (hfree : taken f.bits i = false)
    (hvh : vh.toNat = h) (hvf : vf.toNat = 33096 + 40 * r.1) (hve : ve.toNat = 33096 + 40 * r.2) (hr : r.1 ≤ r.2) (hr' : r.2 ≤ σ.pool.length) (hv : v.toNat = d + 1) :
    StOK st ⟨f.bits.set (i / 64) (f.bits.getD (i / 64) 0#64 ||| 1#64 <<< (i % 64)), BitVec.ofNat 32 n, v, f.np, putTab f.tab i vh vf ve, f.W⟩ (d + 1)
      { σ with memo := (l, r) :: σ.memo, left := n } := by
  have hsum := H.sum
  refine ⟨H.tab.put hd (get_no hnew) (by omega) hi he hrun hfree hvh hvf hve hr (Nat.le_trans hr' H.room), ?_, ?_, hv, H.np, H.par, H.wlen, H.pool, H.room, fun q hq => ?_⟩
  · simp only [List.length_cons]; omega
  · rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact hr'
    · exact H.mem q hq

theorem keep_some {σ : St} {l : Level} {r : Nat × Nat} {n : Nat} (h : σ.left = n + 1) : St.keep σ l r = some (r, { σ with memo := (l, r) :: σ.memo, left := n }) := by
  unfold St.keep; rw [h]

theorem keep_none {σ : St} {l : Level} {r : Nat × Nat} (h : σ.left = 0) : St.keep σ l r = none := by unfold St.keep; rw [h]

theorem look_get (σ : St) (l : Level) : look σ.memo l = σ.get l := rfl

end ConLecheX86.F2.Prove.Lvl.Nf
