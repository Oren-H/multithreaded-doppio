import ConLecheX86.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA.PM

open ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA

/-! ## The frame's addresses -/

/-- The frame's addresses from the region's stack pointer `r` (= the entry's `- 56`). -/
theorem fr_addr {r t : BitVec 64} (h : r = t - 56#64) :
    t = r + 56#64 ∧ t - 8#64 = r + 48#64 ∧ t - 16#64 = r + 40#64 ∧ t - 24#64 = r + 32#64 ∧
      t - 32#64 = r + 24#64 ∧ t - 36#64 = r + 20#64 ∧ t - 40#64 = r + 16#64 ∧ t - 48#64 = r + 8#64 ∧
      t - 56#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem subk_add' {T : BitVec 64} {a k b : Nat} (h : b + k = a) (_ha : a < 2 ^ 64) :
    T - BitVec.ofNat 64 a + BitVec.ofNat 64 k = T - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem toNat_subk' {T : BitVec 64} {a : Nat} (h : a ≤ T.toNat) : (T - BitVec.ofNat 64 a).toNat = T.toNat - a := by
  have hT := T.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- **The 56 bytes below the entry's `rsp` `T`**, from the region's stack pointer `r = T - 56`: the 24-byte frame
(8, 8, 4, 4), the four pushed words, the area below `r`. -/
theorem stack_r56 {lo T : BitVec 64} (h : lo.toNat + 56 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) =
      memRegion (T - 56#64) 8 ∗ memRegion (T - 48#64) 8 ∗ memRegion (T - 40#64) 4 ∗ memRegion (T - 36#64) 4 ∗
      memRegion (T - 32#64) 8 ∗ memRegion (T - 24#64) 8 ∗ memRegion (T - 16#64) 8 ∗ memRegion (T - 8#64) 8 ∗
      memRegion lo ((T - 56#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e56 : (T - 56#64).toNat = T.toNat - 56 := toNat_subk' (a := 56) (by omega)
  rw [memRegion_split_below (n := 56) h, e56]
  have s1 : memRegion (T - 56#64) 56 = memRegion (T - 56#64) 8 ∗ memRegion (T - 56#64 + BitVec.ofNat 64 8) 48 :=
    memRegion_split _ 8 48 (by omega)
  have s2 : memRegion (T - 48#64) 48 = memRegion (T - 48#64) 8 ∗ memRegion (T - 48#64 + BitVec.ofNat 64 8) 40 :=
    memRegion_split _ 8 40 (by omega)
  have s3 : memRegion (T - 40#64) 40 = memRegion (T - 40#64) 4 ∗ memRegion (T - 40#64 + BitVec.ofNat 64 4) 36 :=
    memRegion_split _ 4 36 (by omega)
  have s4 : memRegion (T - 36#64) 36 = memRegion (T - 36#64) 4 ∗ memRegion (T - 36#64 + BitVec.ofNat 64 4) 32 :=
    memRegion_split _ 4 32 (by omega)
  have s5 : memRegion (T - 32#64) 32 = memRegion (T - 32#64) 8 ∗ memRegion (T - 32#64 + BitVec.ofNat 64 8) 24 :=
    memRegion_split _ 8 24 (by omega)
  have s6 : memRegion (T - 24#64) 24 = memRegion (T - 24#64) 8 ∗ memRegion (T - 24#64 + BitVec.ofNat 64 8) 16 :=
    memRegion_split _ 8 16 (by omega)
  have s7 : memRegion (T - 16#64) 16 = memRegion (T - 16#64) 8 ∗ memRegion (T - 16#64 + BitVec.ofNat 64 8) 8 :=
    memRegion_split _ 8 8 (by omega)
  rw [subk_add' (a := 56) (k := 8) (b := 48) rfl (by decide)] at s1
  rw [subk_add' (a := 48) (k := 8) (b := 40) rfl (by decide)] at s2
  rw [subk_add' (a := 40) (k := 4) (b := 36) rfl (by decide)] at s3
  rw [subk_add' (a := 36) (k := 4) (b := 32) rfl (by decide)] at s4
  rw [subk_add' (a := 32) (k := 8) (b := 24) rfl (by decide)] at s5
  rw [subk_add' (a := 24) (k := 8) (b := 16) rfl (by decide)] at s6
  rw [subk_add' (a := 16) (k := 8) (b := 8) rfl (by decide)] at s7
  rw [s1, s2, s3, s4, s5, s6, s7]
  simp only [sepConj_assoc]

theorem pointsTo32_memRegion' (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-! ## The memo slot as two 8-byte cells -/

theorem take_set_ge {α : Type} (l : List α) {i n : Nat} (h : n ≤ i) (v : α) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem (by simp only [List.length_take, List.length_set])
  intro m h1 h2
  simp only [List.length_take, List.length_set] at h1
  simp only [List.getElem_take, List.getElem_set]
  split <;> first | omega | rfl

theorem drop_set_lt {α : Type} (l : List α) {i n : Nat} (h : i < n) (v : α) :
    (l.set i v).drop n = l.drop n := by
  apply List.ext_getElem (by simp only [List.length_drop, List.length_set])
  intro m h1 h2
  simp only [List.getElem_drop, List.getElem_set]
  split <;> first | omega | rfl

/-- The area with the two words of slot `j` set (the put's two 8-byte stores). -/
def wSet2 (ws : List (BitVec 64)) (j : Nat) (key w : BitVec 64) : List (BitVec 64) :=
  (ws.set (2 * j) key).set (2 * j + 1) w

theorem length_wSet2 (ws : List (BitVec 64)) (j : Nat) (key w : BitVec 64) :
    (wSet2 ws j key w).length = ws.length := by
  simp [wSet2]

/-- **The slot `j` of the area at the address `A`** (`A = a + 16 j`) as two 8-byte cells, and the rest. -/
theorem slot64 (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = ((A ↦₆₄ ws.getD (2 * j) 0#64) ∗ (((A + 8#64) ↦₆₄ ws.getD (2 * j + 1) 0#64) ∗
      SlotRest a ws j)) := by
  subst hA
  rw [words_cell a ws (2 * j) (by omega), show 8 * (2 * j) = 16 * j by omega, drop_getD (by omega),
    pointsToWords64_cons]
  have e16 : a + BitVec.ofNat 64 (16 * j) + 8#64 + 8#64 = a + BitVec.ofNat 64 (16 * j) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e16, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
  show _ = _ ∗ (_ ∗ ((a ↦₆₄* ws.take (2 * j)) ∗ ((a + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄* ws.drop (2 * j + 2))))
  rw [sepConj_left_comm (a ↦₆₄* ws.take (2 * j))]

theorem slotRest_wSet2 (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (key w : BitVec 64) :
    SlotRest a (wSet2 ws j key w) j = SlotRest a ws j := by
  unfold SlotRest wSet2
  rw [take_set_ge _ (by omega), take_set_ge _ (by omega), drop_set_lt _ (by omega), drop_set_lt _ (by omega)]

theorem getD_wSet2_key (ws : List (BitVec 64)) (j : Nat) (key w : BitVec 64) (hj : 2 * j + 1 < ws.length) :
    (wSet2 ws j key w).getD (2 * j) 0#64 = key := by
  unfold wSet2
  rw [Walk.getD_set_ne _ _ _ (by omega), Walk.getD_set_same _ _ _ (by omega)]

theorem getD_wSet2_w (ws : List (BitVec 64)) (j : Nat) (key w : BitVec 64) (hj : 2 * j + 1 < ws.length) :
    (wSet2 ws j key w).getD (2 * j + 1) 0#64 = w := by
  unfold wSet2
  rw [Walk.getD_set_same _ _ _ (by simp; omega)]

theorem getD_wSet2_ne (ws : List (BitVec 64)) (j : Nat) (key w : BitVec 64) {n : Nat} (h1 : n ≠ 2 * j)
    (h2 : n ≠ 2 * j + 1) : (wSet2 ws j key w).getD n 0#64 = ws.getD n 0#64 := by
  unfold wSet2
  rw [Walk.getD_set_ne _ _ _ (Ne.symm h2), Walk.getD_set_ne _ _ _ (Ne.symm h1)]

/-- **The put folded back**: the two cells after the two stores, with the rest, are the area with the words set. -/
theorem slot64_set (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) (key w : BitVec 64) :
    ((A ↦₆₄ key) ∗ (((A + 8#64) ↦₆₄ w) ∗ SlotRest a ws j)) = (a ↦₆₄* wSet2 ws j key w) := by
  have hl : 2 * j + 1 < (wSet2 ws j key w).length := by rw [length_wSet2]; exact hj
  rw [slot64 a A _ j hA hl, slotRest_wSet2, getD_wSet2_key _ _ _ _ hj, getD_wSet2_w _ _ _ _ hj]

theorem wKey_wSet2_ne (ws : List (BitVec 64)) {j j' : Nat} (key w : BitVec 64) (h : j' ≠ j) :
    wKey (wSet2 ws j key w) j' = wKey ws j' := by
  rw [wKey_def, wKey_def, getD_wSet2_ne _ _ _ _ (by omega) (by omega)]

theorem wGen_wSet2_ne (ws : List (BitVec 64)) {j j' : Nat} (key w : BitVec 64) (h : j' ≠ j) :
    wGen (wSet2 ws j key w) j' = wGen ws j' := by
  rw [wGen_def, wGen_def, getD_wSet2_ne _ _ _ _ (by omega) (by omega)]

theorem wRes_wSet2_ne (ws : List (BitVec 64)) {j j' : Nat} (key w : BitVec 64) (h : j' ≠ j) :
    wRes (wSet2 ws j key w) j' = wRes ws j' := by
  rw [wRes_def, wRes_def, getD_wSet2_ne _ _ _ _ (by omega) (by omega)]

/-- **The put keeps the walk's memo** when the put entry satisfies `P` (the stamp half of the word is the
generation). -/
theorem memo_put64 {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {gen : BitVec 32} {ws : List (BitVec 64)}
    (hm : MemoOK P k gen ws) (hlen : ws.length = aWords) (hk16 : k < 16) {i : Nat} (hi : i < kSlots)
    {key w : BitVec 64} (hp : P key ((w >>> 32).setWidth 32)) :
    MemoOK P k gen (wSet2 ws (kslot k i) key w) := by
  intro i' hi' hg'
  have hj : 2 * kslot k i + 1 < ws.length := by
    rw [hlen]; simp only [kslot, kSlots, aWords, Walk.kWords] at *; omega
  by_cases e : i' = i
  · subst e
    rw [wKey_def, getD_wSet2_key _ _ _ _ hj, wRes_def, getD_wSet2_w _ _ _ _ hj]; exact hp
  · have ne : kslot k i' ≠ kslot k i := by simp only [kslot]; omega
    rw [wGen_wSet2_ne _ _ _ ne] at hg'
    rw [wKey_wSet2_ne _ _ _ ne, wRes_wSet2_ne _ _ _ ne]
    exact hm i' hi' hg'

/-- The put keeps (WG). -/
theorem stamps_put64 {gen : BitVec 32} {ws : List (BitVec 64)} (hs : StampsLe gen ws) (j : Nat)
    (hj : 2 * j + 1 < ws.length) (key w : BitVec 64) (hg : w.setWidth 32 = gen) :
    StampsLe gen (wSet2 ws j key w) := by
  intro j' hj'
  by_cases e : j' = j
  · subst e; rw [wGen_def, getD_wSet2_w _ _ _ _ hj, hg]; exact Nat.le_refl _
  · rw [wGen_wSet2_ne _ _ _ e]; exact hs j' hj'

/-! ## The put's word -/

theorem lo_or_shl (a : BitVec 64) (g : BitVec 32) : ((a <<< 32) ||| g.setWidth 64).setWidth 32 = g := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have h64 : i < 64 := by omega
  simp [show (i : Nat) < 32 from hi, h64]

theorem hi_or_shl (a : BitVec 64) (g : BitVec 32) :
    (((a <<< 32) ||| g.setWidth 64) >>> 32).setWidth 32 = a.setWidth 32 := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  have h1 : 32 + i < 64 := by omega
  simp [h1, show ¬ (32 + (i : Nat) < 32) by omega]

/-! ## The binary arms (app, lam, forallE): the node, the model, the ghost state along the calls -/

theorem dite2_facts {α β : Type} {g : α → α → β} {f a e : Nat} {d : Nat → Option α}
    (hd : (if _hf : f < e then if _ha : a < e then opt2 g (d f) (d a) else none else none).isSome = true) :
    f < e ∧ a < e ∧ (d f).isSome ∧ (d a).isSome := by
  by_cases hf : f < e
  · by_cases ha : a < e
    · rw [dite_cond_eq_true (eq_true hf), dite_cond_eq_true (eq_true ha)] at hd
      cases h1 : d f with
      | none => rw [h1] at hd; simp [opt2] at hd
      | some F =>
        cases h2 : d a with
        | none => rw [h1, h2] at hd; simp [opt2] at hd
        | some A => exact ⟨hf, ha, rfl, rfl⟩
    · rw [dite_cond_eq_true (eq_true hf), dite_cond_eq_false (eq_false ha)] at hd; simp at hd
  · rw [dite_cond_eq_false (eq_false hf)] at hd; simp at hd

/-- A binary node's children: below it, and expressions. -/
theorem bin_facts {st : Store} (hwf : st.WF) {e f a : Nat} {ctor : Handle → Handle → NodeE}
    (hc : ctor = NodeE.app ∨ ctor = NodeE.lam ∨ ctor = NodeE.forallE) (hv : st.node? e = some (.e (ctor f a))) :
    f < e ∧ a < e ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
  have hd := decodeE_isSome_of_view hwf (viewE_of_node' hv)
  rw [Store.decodeE.eq_def, viewE_of_node hv] at hd
  rcases hc with rfl | rfl | rfl <;> simp only at hd <;> exact dite2_facts hd

theorem bin_tag {f a : Nat} {ctor : Handle → Handle → NodeE} {mkS : Store → Handle → Handle → Option (Handle × Store)}
    (hk3 : (ctor = NodeE.app ∧ mkS = Store.mkApp) ∨ (ctor = NodeE.lam ∧ mkS = Store.mkLam) ∨
      (ctor = NodeE.forallE ∧ mkS = Store.mkForallE)) :
    tagOf (.e (ctor f a)) = 5 ∨ tagOf (.e (ctor f a)) = 6 ∨ tagOf (.e (ctor f a)) = 7 := by
  rcases hk3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [tagOf]

theorem bin_word {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {e f a : Nat} {ent : Entry}
    {ctor : Handle → Handle → NodeE} (hc : ctor = NodeE.app ∨ ctor = NodeE.lam ∨ ctor = NodeE.forallE)
    (hent : st.nodes[e]? = some ent) (hn : ent.node = .e (ctor f a)) : ws.getD (e + 1) 0#64 = pack f a := by
  have := (har.node _ ent hent).2
  rw [hn] at this
  rcases hc with rfl | rfl | rfl <;> exact this

/-- **The model of a binary arm** (`scaM_app`, `scaM_lam`, `scaM_forallE` in one form). -/
theorem scaM_bin {n r : Handle} {N : Name} {R : Expr} {st : Store} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) {e f a : Handle} {ctor : Handle → Handle → NodeE}
    {mkS : Store → Handle → Handle → Option (Handle × Store)}
    (hk3 : (ctor = NodeE.app ∧ mkS = Store.mkApp) ∨ (ctor = NodeE.lam ∧ mkS = Store.mkLam) ∨
      (ctor = NodeE.forallE ∧ mkS = Store.mkForallE)) (hv : st.viewE? e = some (ctor f a)) :
    scaM n r st e = (match scaM n r st f with
      | some (f', st1) =>
        match scaM n r st1 a with
        | some (a', st2) => if f' == f && a' == a then some (e, st2) else mkS st2 f' a'
        | none => none
      | none => none) := by
  rcases hk3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact scaM_app hwf hn hr hv
  · exact scaM_lam hwf hn hr hv
  · exact scaM_forallE hwf hn hr hv

/-- **The walk's result decodes**, and the store only grew. -/
theorem scaM_res {n r : Handle} {st st' : Store} {e e' : Handle} (hwf : st.WF) (hn : (st.decodeN n).isSome)
    (hr : (st.decodeE r).isSome) (hd : (st.decodeE e).isSome) (h : scaM n r st e = some (e', st')) :
    (st'.decodeE e').isSome ∧ st'.WF ∧ st.Ext st' := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have hF : substAllF n r st e = some (e', st') := by rw [← scaM'_eq_F hwf hN hR]; exact h
  obtain ⟨g, d⟩ := substAllF_spec hwf hN hR hE hF
  obtain ⟨w', x'⟩ := g.wf_ext hwf
  exact ⟨by rw [d]; rfl, w', x'⟩

/-- **The memo invariant at a grown store** (every live slot's key decodes: `ScaP_ext`). -/
theorem memo_ext {n r : Handle} {st st' : Store} {gen : BitVec 32} {ws : List (BitVec 64)} (hwf : st.WF)
    (hwf' : st'.WF) (hx : st.Ext st') (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome)
    (hm : MemoOK (ScaP n r st) kSall gen ws) : MemoOK (ScaP n r st') kSall gen ws := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  exact Walk.MemoOK.mono hm (fun key res hp => ⟨isSome_decodeE_ext hx hp.1, ScaP_ext hwf hwf' hx hN hR hp.1 hp.2⟩)

theorem MakeStep.S'' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.S = x.S := h.1
theorem MakeStep.B'' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.B = x.B := h.2.1
theorem MakeStep.ext'' {T : Tables} {x y : QX T} (h : MakeStep x y) : x.st.Ext y.st := h.2.2.1.1
theorem MakeStep.lo'' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.lo = x.lo := h.2.2.2.2.2.2.2.2.2.2.1
theorem MakeStep.wb'' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.wb = x.wb := h.2.2.2.2.2.2.2.2.2.1
theorem MakeStep.lim'' {T : Tables} {x y : QX T} (h : MakeStep x y) : y.lim = x.lim := h.2.2.2.2.2.2.2.2.1

theorem QAcc_of_step [XHost] {T : Tables} {x x' : QX T} (hs : MakeStep x x') (h : QAcc x) : QAcc x' := by
  obtain ⟨hS, hB, ⟨-, hg, -, -⟩, -, -, he, hhs, -, -, hwb, -, hta⟩ := hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, hta a2, ?_, ?_, ?_⟩
  · rw [hS, hB]; exact StoreAcc.of_grow a1 hg
  · rw [he]; exact a3
  · rw [hS, hhs]; exact a4
  · rw [hwb]; exact a5

theorem hi32_pack' {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.setWidth 32 (pack a b >>> 32) = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, pack_toNat' ha hb, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem sw32_eq_of' {r : BitVec 64} {v : Nat} (hr : r.toNat < 2 ^ 32) (h : r.toNat = v) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem toNat_of_sw32' {r : BitVec 64} {v : Nat} (hr : r.toNat < 2 ^ 32) (hv : v < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 v) : r.toNat = v := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

theorem r13_eq' {r : BitVec 64} {f a : Nat} (hr : r.toNat < 2 ^ 32) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.setWidth 32 (pack f a)) : r.toNat = f := by
  rw [lo32_pack hf ha] at h; exact toNat_of_sw32' hr hf h

theorem rax_eq' {r : BitVec 64} {f a : Nat} (hr : r.toNat < 2 ^ 32) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.setWidth 32 (pack f a >>> 32)) : r.toNat = a := by
  rw [hi32_pack' hf ha] at h; exact toNat_of_sw32' hr ha h

theorem r13_ne' {r : BitVec 64} {f a : Nat} (hr : r.toNat < 2 ^ 32) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == BitVec.setWidth 32 (pack f a)) = false) : r.toNat ≠ f := by
  intro he
  rw [lo32_pack hf ha, sw32_eq_of' hr he] at h
  simp at h

theorem rax_ne' {r : BitVec 64} {f a : Nat} (hr : r.toNat < 2 ^ 32) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == BitVec.setWidth 32 (pack f a >>> 32)) = false) : r.toNat ≠ a := by
  intro he
  rw [hi32_pack' hf ha, sw32_eq_of' hr he] at h
  simp at h

theorem and_false1' {x f y a : Nat} (h : x ≠ f) : (x == f && y == a) = false := by simp [h]

theorem and_false2' {x f y a : Nat} (h : y ≠ a) : (x == f && y == a) = false := by simp [h]

/-- The arm a binary node's tag selects. -/
theorem bin_sel {f a : Nat} {ctor : Handle → Handle → NodeE} {mkS : Store → Handle → Handle → Option (Handle × Store)}
    (hk3 : (ctor = NodeE.app ∧ mkS = Store.mkApp) ∨ (ctor = NodeE.lam ∧ mkS = Store.mkLam) ∨
      (ctor = NodeE.forallE ∧ mkS = Store.mkForallE)) {c : Nat} (ht : tagOf (Node.e (ctor f a)) = c) :
    (c = 5 ∧ ctor = NodeE.app ∧ mkS = Store.mkApp) ∨ (c = 6 ∧ ctor = NodeE.lam ∧ mkS = Store.mkLam) ∨
      (c = 7 ∧ ctor = NodeE.forallE ∧ mkS = Store.mkForallE) := by
  rcases hk3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨ht.symm, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨ht.symm, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨ht.symm, rfl, rfl⟩)

end ConLecheX86.Prove.F9.PinsC.SCA.PM
