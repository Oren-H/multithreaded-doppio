import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Compose.Bridge.LeafMakersA
import ConLecheX86.Prove.F11.Iota.PartsAtForms
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Env.Halves

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc)
open ConLecheX86.Prove.Env.Halves (halves words_halves length_halves)
open ConLecheX86.Compose.Bridge.LeafMakersA (intern_at liveL_lt32 liveL_decodes u32s_toNat ibList_eq
  liveLs_of_intern)

namespace ConLecheX86.Compose.Bridge.MakerLListX

/-! ## The environment's words as u32 cells -/

theorem lls_halves_getD : ∀ (ws : List (BitVec 64)) (i : Nat),
    ((halves ws).getD i 0#32).toNat = (ws.getD (i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32
  | [], i => by simp [halves]
  | w :: ws, 0 => by
    simp only [halves, List.getD_cons_zero, BitVec.extractLsb'_toNat, Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one, Nat.shiftRight_zero]
  | w :: ws, 1 => by
    simp only [halves, List.getD_cons_succ, List.getD_cons_zero, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
    rfl
  | w :: ws, i + 2 => by
    simp only [halves, List.getD_cons_succ]
    rw [lls_halves_getD ws i, show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega,
      List.getD_cons_succ]

theorem halves_u32At (ws : List (BitVec 64)) (i : Nat) :
    ((halves ws).getD i 0#32).toNat = ConLecheX86.Prove.Env.u32At ws 0 i := by
  rw [lls_halves_getD]
  simp only [ConLecheX86.Prove.Env.u32At, ConLecheX86.Prove.Store.fld, Nat.zero_add]
  rfl

theorem lls_words32_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a (xs ++ ys) = X86WP.Heap.pointsToWords32 a xs ∗
      X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * xs.length)) ys := by
  induction xs generalizing a with
  | nil => simp [X86WP.Heap.pointsToWords32_nil, emp_sepConj]
  | cons v xs ih =>
    have e4 : a + 4#64 + BitVec.ofNat 64 (4 * xs.length) = a + BitVec.ofNat 64 (4 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * xs.length) = BitVec.ofNat 64 (4 * (xs.length + 1))
      rw [BitVec.ofNat_add_ofNat]; congr 1; omega
    simp only [List.cons_append, X86WP.Heap.pointsToWords32_cons, List.length_cons, ih (a + 4#64),
      sepConj_assoc]
    rw [e4]

/-- A list of u32 cells, split at the `n`-th. ORIGIN: byte copy of `ma_words32_split` (as above). -/
theorem lls_words32_split (p : BitVec 64) (l : List (BitVec 32)) (n : Nat) (hn : n ≤ l.length) :
    X86WP.Heap.pointsToWords32 p l = X86WP.Heap.pointsToWords32 p (l.take n) ∗
      X86WP.Heap.pointsToWords32 (p + BitVec.ofNat 64 (4 * n)) (l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [lls_words32_append, List.length_take, Nat.min_eq_left hn]

theorem envCells_eb (S : BitVec 64) (e : EnvImg) : ∃ G, EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ G :=
  ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
   SepProp.Entails.antisymm (by unfold EnvCells; xent) (by unfold EnvCells; xent)⟩

theorem envCells_rb (S : BitVec 64) (e : EnvImg) : ∃ G, EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ G :=
  ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
   SepProp.Entails.antisymm (by unfold EnvCells; xent) (by unfold EnvCells; xent)⟩

/-- **The slice of the halves that a list in the image is**: word `q + i` of `ws` read as a u32 is `hs[i]`, so the `|hs|` halves from `q` on are the list's u32 cells. -/
theorem slice_eq (ws : List (BitVec 64)) (q : Nat) (hs : List Handle)
    (hq : q + hs.length ≤ 2 * ws.length)
    (hpt : ∀ i, (hi : i < hs.length) → ConLecheX86.Prove.Env.u32At ws 0 (q + i) = hs[i]) :
    ((halves ws).drop q).take hs.length = Leaf.u32s hs := by
  have hlen : (halves ws).length = 2 * ws.length := length_halves ws
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hlen, Leaf.u32s, List.length_map]
    omega
  · intro i h1 h2
    have hi : i < hs.length := by
      rw [List.length_take, List.length_drop, hlen] at h1; omega
    have hidx : q + i < (halves ws).length := by rw [hlen]; omega
    have hg : (halves ws).getD (q + i) 0#32 = (halves ws)[q + i] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    have ht : ((halves ws).getD (q + i) 0#32).toNat = hs[i] := by
      rw [halves_u32At]; exact hpt i hi
    have hlt : hs[i] < 2 ^ 32 := by
      rw [← ht]; exact ((halves ws).getD (q + i) 0#32).isLt
    show (((halves ws).drop q).take hs.length)[i] = (Leaf.u32s hs)[i]
    rw [List.getElem_take, List.getElem_drop]
    show (halves ws)[q + i] = (hs.map (BitVec.ofNat 32))[i]
    rw [List.getElem_map, ← hg]
    apply BitVec.eq_of_toNat_eq
    rw [ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- **The u32 cells of a list inside the environment's image, carved out of the environment's cells.** -/
theorem envCells_u32s (S : BitVec 64) (e : EnvImg) (A : BitVec 64) (hs : List Handle)
    (het : e.et ≤ e.ews.length) (hrt : e.rt ≤ e.rws.length) (hu : Iota.PA.EnvU32At e A hs) :
    ∃ G, EnvCells S e = X86WP.Heap.pointsToWords32 A (Leaf.u32s hs) ∗ G := by
  rcases hu with ⟨q, ⟨hA, hb, hpt⟩ | ⟨hA, hb, hpt⟩⟩
  · obtain ⟨G0, hG0⟩ := envCells_eb S e
    refine ⟨X86WP.Heap.pointsToWords32 e.eb ((halves e.ews).take q) ∗
      X86WP.Heap.pointsToWords32 (A + BitVec.ofNat 64 (4 * hs.length))
        (((halves e.ews).drop q).drop hs.length) ∗ G0, ?_⟩
    rw [hG0, words_halves,
      lls_words32_split e.eb (halves e.ews) q (by rw [length_halves]; omega),
      lls_words32_split _ ((halves e.ews).drop q) hs.length
        (by rw [List.length_drop, length_halves]; omega),
      slice_eq e.ews q hs (by omega) hpt, ← hA]
    ac_rfl
  · obtain ⟨G0, hG0⟩ := envCells_rb S e
    refine ⟨X86WP.Heap.pointsToWords32 e.rb ((halves e.rws).take q) ∗
      X86WP.Heap.pointsToWords32 (A + BitVec.ofNat 64 (4 * hs.length))
        (((halves e.rws).drop q).drop hs.length) ∗ G0, ?_⟩
    rw [hG0, words_halves,
      lls_words32_split e.rb (halves e.rws) q (by rw [length_halves]; omega),
      lls_words32_split _ ((halves e.rws).drop q) hs.length
        (by rw [List.length_drop, length_halves]; omega),
      slice_eq e.rws q hs (by omega) hpt, ← hA]
    ac_rfl

variable [XHost]

theorem envAcc_rdOK (e : EnvImg) (A : BitVec 64) (hs : List Handle) (het : e.et ≤ e.ews.length)
    (hrt : e.rt ≤ e.rws.length) (ha : EnvAcc e) (hu : Iota.PA.EnvU32At e A hs) :
    RdOK A (4 * hs.length) := by
  rcases hu with ⟨q, ⟨hA, hb, -⟩ | ⟨hA, hb, -⟩⟩
  · rw [hA]; exact RdOK.sub (RdOK.of_wr ha.1) (4 * q) (4 * hs.length) (by omega)
  · rw [hA]; exact RdOK.sub (RdOK.of_wr ha.2.2.2) (4 * q) (4 * hs.length) (by omega)

omit [XHost] in
/-- A level handle that decodes is a live level node (`decodeL_inv`), so it lies below `2 ^ 32`. -/
theorem liveL_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) : Leaf.LiveL st h := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  have hv := ConLecheX86.Link.decodeL_inv hu
  show (st.viewL? h).isSome = true
  cases u with
  | zero => rw [show st.viewL? h = some .zero from hv]; rfl
  | succ u' => obtain ⟨a, ha, -, -⟩ := hv; rw [ha]; rfl
  | max u₁ u₂ => obtain ⟨a, b, ha, -, -, -, -⟩ := hv; rw [ha]; rfl
  | imax u₁ u₂ => obtain ⟨a, b, ha, -, -, -, -⟩ := hv; rw [ha]; rfl
  | param n => obtain ⟨nh, ha, -, -⟩ := hv; rw [ha]; rfl

/-! ## The bridge -/

end ConLecheX86.Compose.Bridge.MakerLListX
