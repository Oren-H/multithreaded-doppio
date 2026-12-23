import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.Hand.Prove.Store.GenVarLs
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLList
open_if_ns ConLecheX86.Prove.Store.MkLList ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

/-- The level-list node of the call. -/
abbrev Args.v (x : Args) : Node := .ls (x.hs.map (·.toNat))

/-- The placement of the candidate: the first even unit at or above the top (`placeU`; a level list is not a
12-byte node). -/
abbrev pl (x : Args) : Nat := x.img.top + x.img.top % 2

abbrev withWs (img : StoreImg2) (L : List (BitVec 32)) (p : Nat) : StoreImg2 := { img with us := L, top := p }

structure LoopWs (us : List (BitVec 32)) (c0 p : Nat) (hs : List (BitVec 32)) (i : Nat) (L : List (BitVec 32)) :
    Prop where
  len : L.length = us.length
  old : ∀ j, j < c0 → L.getD j 0#32 = us.getD j 0#32
  pad : c0 < p → L.getD c0 0#32 = 0#32
  w1 : u64At L (p + 2) = BitVec.ofNat 64 hs.length
  pay : ∀ j, j < i → L.getD (p + 4 + j) 0#32 = hs.getD j 0#32
  last : hs.length % 2 = 1 → L.getD (p + 4 + hs.length) 0#32 = 0#32

variable [XHost]

/-! ## Lists of units after stores -/

omit [XHost] in
theorem getD_set_ne32 {l : List (BitVec 32)} {i j : Nat} {x : BitVec 32} (h : i ≠ j) :
    (l.set i x).getD j 0#32 = l.getD j 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
theorem getD_set_self32 {l : List (BitVec 32)} {i : Nat} {x : BitVec 32} (h : i < l.length) :
    (l.set i x).getD i 0#32 = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
theorem u64At_set_ne32 {l : List (BitVec 32)} {i j : Nat} {x : BitVec 32} (h0 : i ≠ j) (h1 : i ≠ j + 1) :
    u64At (l.set i x) j = u64At l j := by
  unfold u64At
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h0, List.getElem?_set_ne h1]

omit [XHost] in
theorem getD_zero32 (l : List (BitVec 32)) (j : Nat) : l.getD j 0 = l.getD j 0#32 := rfl

omit [XHost] in
/-- A 64-bit value whose two halves were stored at units `j`, `j + 1` is read back by `u64At`. -/
theorem u64At_halves {l : List (BitVec 32)} {j : Nat} {r : BitVec 64} (hj : j + 1 < l.length) :
    u64At ((l.set j (r.extractLsb' 0 32)).set (j + 1) (r.extractLsb' 32 32)) j = r :=
  u64At_set_halvesU l j r hj

/-! ## The units above the top -/

omit [XHost] in
theorem LoopWs.init {us : List (BitVec 32)} {c0 p : Nat} {hs : List (BitVec 32)} {r : BitVec 64}
    (hr : r.toNat = hs.length) (hp : c0 ≤ p) (hp1 : p ≤ c0 + 1)
    (hroom : p + 2 * (2 + (hs.length + 1) / 2) ≤ us.length) :
    LoopWs us c0 p hs 0
      ((((((us.set c0 0#32).set (p + 2 + 2 * ((hs.length + 1) / 2)) 0#32).set
        (p + 2 + 2 * ((hs.length + 1) / 2) + 1) 0#32).set (p + 2) (r.extractLsb' 0 32)).set (p + 2 + 1)
          (r.extractLsb' 32 32))) := by
  refine ⟨by simp only [List.length_set], fun j hj => ?_, fun hlt => ?_, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero j), fun hodd => ?_⟩
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega),
      getD_set_ne32 (by omega)]
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega),
      getD_set_self32 (by omega)]
  · rw [u64At_halves (by simp only [List.length_set]; omega)]
    apply BitVec.eq_of_toNat_eq
    rw [hr, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega),
      show p + 4 + hs.length = p + 2 + 2 * ((hs.length + 1) / 2) + 1 by omega,
      getD_set_self32 (by simp only [List.length_set]; omega)]

omit [XHost] in
/-- The units after the copy of handle `i` (unit `p + 4 + i`). -/
theorem LoopWs.step {us L : List (BitVec 32)} {c0 p : Nat} {hs : List (BitVec 32)} {i : Nat}
    (hL : LoopWs us c0 p hs i L) (hi : i < hs.length) (hp : c0 ≤ p) (hc : p + 4 + i < L.length) :
    LoopWs us c0 p hs (i + 1) (L.set (p + 4 + i) (hs.getD i 0#32)) := by
  refine ⟨by rw [List.length_set]; exact hL.len, fun j hj => ?_, fun hlt => ?_, ?_, fun j hj => ?_, fun hodd => ?_⟩
  · rw [getD_set_ne32 (by omega)]; exact hL.old j hj
  · rw [getD_set_ne32 (by omega)]; exact hL.pad hlt
  · rw [u64At_set_ne32 (by omega) (by omega)]; exact hL.w1
  · by_cases hji : j = i
    · subst hji; exact getD_set_self32 hc
    · rw [getD_set_ne32 (by omega)]; exact hL.pay j (by omega)
  · rw [getD_set_ne32 (by omega)]; exact hL.last hodd

/-! ## The handles: live, below the top, their header units -/

omit [XHost] in
/-- A handle of the list lies below the arena top, and its node is live. -/
theorem kid_top {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {hs : List (BitVec 32)}
    (hdec : ∀ h ∈ hs, (st.decodeL h.toNat).isSome) {i : Nat} (hi : i < hs.length) :
    (st.nodes[(hs.getD i 0#32).toNat]?).isSome = true ∧ (hs.getD i 0#32).toNat < img.top := by
  have hmem : hs.getD i 0#32 ∈ hs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL (hdec _ hmem)
  refine ⟨hn, ?_⟩
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  rw [hok.top]
  exact lt_top_of_nodes hok.wf hent

omit [XHost] in
/-- Bit 9 of a live node's header unit is the `lp` of its derived header. -/
theorem kidHdr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : (img.us.getD h 0#32).toNat.testBit 9 = (st.hdrD h).lp := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have HH := (hok.arena.node h ent hent).1
  have hd : st.hdrD h = ent.hdr := by unfold Store.hdrD Store.hdr?; rw [hent]; rfl
  rw [hd, ← getD_zero32, ← toNat_hdrAtU]
  exact bool_eq_of (by rw [← fld1_iff]; exact HH.lp)

omit [XHost] in
theorem bit9_or32 (a : BitVec 64) (b : BitVec 32) :
    (BitVec.setWidth 32 a ||| b).toNat.testBit 9 = (a.toNat.testBit 9 || b.toNat.testBit 9) := by
  rw [BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_setWidth, Nat.testBit_mod_two_pow]
  simp

omit [XHost] in
/-- Bit 9 of `r9` after `orl 0(%r15,%r10,4), %r9d` with `r10` = handle `i`: the `lp` of the first `i + 1`. -/
theorem r9_step {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {hs : List (BitVec 32)} {i : Nat}
    (hi : i < hs.length) {L : List (BitVec 32)} (hold : ∀ j, j < img.top → L.getD j 0#32 = img.us.getD j 0#32)
    (hlive : (st.nodes[(hs.getD i 0#32).toNat]?).isSome = true) (htop : (hs.getD i 0#32).toNat < img.top)
    {r9 : BitVec 64} (hr9 : r9.toNat.testBit 9 = lpOf st (hs.take i)) {J : Nat} (hJ : J = (hs.getD i 0#32).toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r9 ||| L.getD J 0#32)).toNat.testBit 9 =
      lpOf st (hs.take (i + 1)) := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (BitVec.setWidth 32 r9 ||| L.getD J 0#32).isLt; omega),
    bit9_or32, hr9, hJ, hold _ htop, kidHdr hok hlive, lpOf_take_succ st hi]

/-! ## The candidate -/

omit [XHost] in
/-- The key units of the candidate: word 1 is `k`, the payload words are the pairs of the handles. -/
theorem key_of_loop {us L : List (BitVec 32)} {c0 p : Nat} {hs : List (BitVec 32)} (w : BitVec 64)
    (hL : LoopWs us c0 p hs hs.length L) (hp : p + 1 < L.length) :
    ChunkKeyAt2 ((L.set p (w.extractLsb' 0 32)).set (p + 1) (w.extractLsb' 32 32)) p (.ls (hs.map (·.toNat))) := by
  intro j hj
  simp only [genKeyWords, List.length_cons, gen_pairs_length, List.length_map] at hj
  simp only [genOff, genKeyWords]
  rw [u64At_set_ne32 (by omega) (by omega), u64At_set_ne32 (by omega) (by omega)]
  match j with
  | 0 =>
    simp only [List.getD_cons_zero, Nat.add_zero, List.length_map]
    exact hL.w1
  | m + 1 =>
    simp only [List.getD_cons_succ]
    rw [pairs_getD_pack _ m (by simp only [List.length_map]; omega), getD_map32, getD_map32]
    have e : p + 2 * (0 + 1 + (m + 1)) = p + 4 + 2 * m := by omega
    rw [e]
    have h0 := hL.pay (2 * m) (by omega)
    apply u64At_eq_packU
    · rw [getD_zero32, h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [getD_zero32, show p + 4 + 2 * m + 1 = p + 4 + (2 * m + 1) by omega]
      by_cases h2 : 2 * m + 1 < hs.length
      · rw [hL.pay (2 * m + 1) h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · have hodd : hs.length % 2 = 1 := by omega
        rw [show 2 * m + 1 = hs.length by omega, hL.last hodd, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]
        rfl
    · exact (hs.getD (2 * m) 0#32).isLt

omit [XHost] in
/-- The candidate chunk of the list at the placement `p`: the header word `w` (tag 21, F_NRES, bit 9 = `lp`) at
units `p`, `p + 1`. -/
theorem cand_ok {st : Store} {us L : List (BitVec 32)} {c0 p : Nat} {hs : List (BitVec 32)} {w : BitVec 64}
    (hL : LoopWs us c0 p hs hs.length L) (hp : p + 1 < L.length) (b : Bool)
    (hw : w.toNat = 1045 + 512 * (if b then 1 else 0)) (hb : b = lpOf st hs) :
    GenVar.CandOK st ((L.set p (w.extractLsb' 0 32)).set (p + 1) (w.extractLsb' 32 32)) p
      (.ls (hs.map (·.toNat))) := by
  have hlp : (hdrOf st (.ls (hs.map (·.toNat)))).lp = b := by
    rw [hb]; simp only [hdrOf, lpOf, List.any_map]; rfl
  have hlen : p + 1 < (L.set p (w.extractLsb' 0 32)).length := by rw [List.length_set]; exact hp
  have hu : u64At ((L.set p (w.extractLsb' 0 32)).set (p + 1) (w.extractLsb' 32 32)) p = w :=
    u64At_halves hp
  have hlt : w.toNat < 2 ^ 32 := by rw [hw]; split <;> omega
  have hh : hdrAt ((L.set p (w.extractLsb' 0 32)).set (p + 1) (w.extractLsb' 32 32)) p = w :=
    GenChunkMk.hdrAt_of_u64At hu hlt
  refine ⟨?_, ?_, trivial, fun n h => Node.noConfusion h, key_of_loop w hL hp⟩
  · rw [hu]; exact hlt
  · rw [hh]
    exact MakerTail.hdrOK_lvl (tag := 21) b (by rw [hw]) (by decide) rfl rfl hlp rfl rfl

/-! ## The post -/

omit [XHost] in
/-- The model at a call that passed the code's two tests (`k < 2^32`, the room at the placement): `internLsC2` is
`intern2` (a find: the old handle and the store unchanged; an add: the node at the placement). -/
theorem internLsC2_eq {x : Args} (hok : StoreImgOK2 x.st x.img) (hn32 : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.limit) :
    x.st.internLsC2 (x.hs.map (·.toNat)) = x.st.intern2 x.v := by
  show x.st.internC2 x.v = x.st.intern2 x.v
  have hf : x.v.fits = true := by
    show decide ((x.hs.map (·.toNat)).length < 2 ^ 32) = true
    rw [List.length_map]; exact decide_eq_true hn32
  have hr : placeU x.st.top x.v + x.v.units ≤ x.st.cap := by
    show x.st.top + x.st.top % 2 + 2 * (2 + ((x.hs.map (·.toNat)).length + 1) / 2) ≤ x.st.cap
    rw [List.length_map, ← hok.top, ← hok.limit]; exact hroom
  rw [Store.internC2_chunk_find rfl hf hr]
  cases hm : x.st.index[x.v]? with
  | some g =>
    unfold Store.intern2
    rw [hm]
    rfl
  | none => rfl

end ConLecheX86.F2.Prove.Store.MkLList
