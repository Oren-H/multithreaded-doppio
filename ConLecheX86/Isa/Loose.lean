import ConLecheX86.Isa.OutKeep
import ConLecheX86.Isa.DomKeep
import X86WP.Heap.Narrow
import X86WP.Heap.Adequacy

open Kraken.X64

namespace ConLecheX86.Isa.Loose

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Isa.OutKeep (StoreClosed SameOut)

/-- A cell is there as before and of the same kind; its byte is the old one unless it may have been written. -/
def CellLoose (w : Prop) : Option HeapCell → Option HeapCell → Prop
  | none, none => True
  | some (.rw b), some (.rw b') => ¬ w → b' = b
  | some (.ro b), some (.ro b') => ¬ w → b' = b
  | _, _ => False

/-- **`P` with the bytes in `W` rewritten**: a heap of `P` in which the bytes at the addresses of `W` may hold any value. -/
def Loose (W : Nat → Prop) (P : SepProp) : SepProp :=
  ⟨fun h => ∃ h0 : Heap, P.holds h0 ∧ (∀ a, h.mapped a = h0.mapped a) ∧ ∀ a, CellLoose (W a.toNat) (h0.phys a) (h.phys a)⟩

variable {W W' : Nat → Prop} {P Q : SepProp}

theorem cellLoose_none_right {w : Prop} {c : Option HeapCell} (h : CellLoose w c none) : c = none := by
  rcases c with - | (b | b) <;> simp_all [CellLoose]

theorem cellLoose_none_left {w : Prop} {c : Option HeapCell} (h : CellLoose w none c) : c = none := by
  rcases c with - | (b | b) <;> simp_all [CellLoose]

theorem cellLoose_eq {w : Prop} (hw : ¬ w) {c c' : Option HeapCell} (h : CellLoose w c c') : c' = c := by
  rcases c with - | (b | b) <;> rcases c' with - | (b' | b') <;> simp_all [CellLoose]

/-! ## The laws -/

theorem loose_mono (hPQ : P ⊢ Q) : Loose W P ⊢ Loose W Q :=
  fun _ ⟨h0, hp, hm, hc⟩ => ⟨h0, hPQ h0 hp, hm, hc⟩

theorem loose_exists {α : Sort _} {P : α → SepProp} : Loose W (∃∗ x, P x) ⊢ ∃∗ x, Loose W (P x) :=
  fun _ ⟨h0, ⟨x, hp⟩, hm, hc⟩ => ⟨x, h0, hp, hm, hc⟩

theorem loose_pure {φ : Prop} : Loose W ⌜φ⌝ ⊢ ⌜φ⌝ := by
  rintro h ⟨h0, ⟨rfl, hφ⟩, hm, hc⟩
  refine ⟨Heap.ext (funext fun a => ?_) (funext fun a => hm a), hφ⟩
  exact cellLoose_none_left (hc a)

theorem loose_emp : Loose W emp ⊢ emp := by
  rintro h ⟨h0, rfl, hm, hc⟩
  exact Heap.ext (funext fun a => cellLoose_none_left (hc a)) (funext fun a => hm a)

/-- **A loose conjunction is the conjunction of its loose parts.** -/
theorem loose_sepConj : Loose W (P ∗ Q) ⊢ Loose W P ∗ Loose W Q := by
  rintro h ⟨h0, ⟨h1, h2, hd, rfl, hp, hq⟩, hm, hc⟩
  have key : ∀ a, CellLoose (W a.toNat) ((h1.phys a).or (h2.phys a)) (h.phys a) := hc
  let r1 : Heap := { phys := fun a => if h1.phys a = none then none else h.phys a, mapped := h1.mapped }
  let r2 : Heap := { phys := fun a => if h2.phys a = none then none else h.phys a, mapped := h2.mapped }
  have c1 : ∀ a, CellLoose (W a.toNat) (h1.phys a) (r1.phys a) := by
    intro a
    have k := key a
    show CellLoose _ (h1.phys a) (if h1.phys a = none then none else h.phys a)
    by_cases e : h1.phys a = none
    · rw [if_pos e, e]; trivial
    · rw [if_neg e]
      obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp e
      rw [hc', Option.some_or] at k; rw [hc']; exact k
  have c2 : ∀ a, CellLoose (W a.toNat) (h2.phys a) (r2.phys a) := by
    intro a
    have k := key a
    show CellLoose _ (h2.phys a) (if h2.phys a = none then none else h.phys a)
    by_cases e : h2.phys a = none
    · rw [if_pos e, e]; trivial
    · rw [if_neg e]
      rcases hd.1 a with e1 | e2 | ⟨b, e1, e2⟩
      · rw [e1, Option.none_or] at k; exact k
      · exact absurd e2 e
      · rw [e1, Option.some_or] at k; rw [e2]; exact k
  refine ⟨r1, r2, ⟨fun a => ?_, hd.2⟩, Heap.ext (funext fun a => ?_) (funext fun a => hm a), ⟨h1, hp, fun _ => rfl, c1⟩, ⟨h2, hq, fun _ => rfl, c2⟩⟩
  · show Heap.CellDisjoint (if h1.phys a = none then none else h.phys a) (if h2.phys a = none then none else h.phys a)
    rcases hd.1 a with e1 | e2 | ⟨b, e1, e2⟩
    · rw [if_pos e1]; exact Or.inl rfl
    · rw [if_pos e2]; exact Or.inr (Or.inl rfl)
    · have k := key a
      rw [e1, Option.some_or] at k
      rw [if_neg (by rw [e1]; exact Option.some_ne_none _), if_neg (by rw [e2]; exact Option.some_ne_none _)]
      rcases hx : h.phys a with - | (b' | b')
      · exact Or.inl rfl
      · rw [hx] at k; exact k.elim
      · exact Or.inr (Or.inr ⟨b', rfl, rfl⟩)
  · show h.phys a = (if h1.phys a = none then none else h.phys a).or (if h2.phys a = none then none else h.phys a)
    by_cases e1 : h1.phys a = none
    · by_cases e2 : h2.phys a = none
      · have k := key a
        rw [e1, e2] at k
        rw [if_pos e1, if_pos e2]; exact cellLoose_none_left k
      · rw [if_pos e1, if_neg e2, Option.none_or]
    · rw [if_neg e1]
      by_cases e2 : h2.phys a = none
      · rw [if_pos e2, Option.or_none]
      · rw [if_neg e2]; cases h.phys a <;> rfl

theorem loose_pure_sepConj {φ : Prop} : Loose W (⌜φ⌝ ∗ P) ⊢ ⌜φ⌝ ∗ Loose W P :=
  entails_trans loose_sepConj (sepConj_mono_left loose_pure)

/-- **An assertion none of whose cells lies in `W` is itself again.** -/
theorem loose_out (hP : ∀ h, P.holds h → ∀ a, h.phys a ≠ none → ¬ W a.toNat) : Loose W P ⊢ P := by
  rintro h ⟨h0, hp, hm, hc⟩
  have : h = h0 := by
    refine Heap.ext (funext fun a => ?_) (funext fun a => hm a)
    by_cases e : h0.phys a = none
    · have k := hc a; rw [e] at k; rw [e, cellLoose_none_left k]
    · exact cellLoose_eq (hP h0 hp a e) (hc a)
  rw [this]; exact hp

/-! ## Bytes, words, regions -/

/-- The address `a + j` lies in `W`. -/
def At (W : Nat → Prop) (a : BitVec 64) (j : Nat) : Prop := W ((a + BitVec.ofNat 64 j).toNat)

theorem addr_of_sub (a x : BitVec 64) : a + BitVec.ofNat 64 (x - a).toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **A byte list that meets `W`**: another list of the same length, with the old byte at every place outside `W`. -/
theorem loose_bytes {a : BitVec 64} {bs : List (BitVec 8)} :
    Loose W (a ↦ₛ bs) ⊢ ∃∗ bs' : List (BitVec 8), ⌜bs'.length = bs.length ∧ ∀ j, j < bs.length → ¬ At W a j → bs'[j]? = bs[j]?⌝ ∗ (a ↦ₛ bs') := by
  rintro h ⟨h0, hp, hm, hc⟩
  obtain ⟨hl, rfl⟩ := pointsToBytes_holds.mp hp
  let f : Nat → BitVec 8 := fun j => ((h.phys (a + BitVec.ofNat 64 j)).map HeapCell.byte).getD 0#8
  have hcell : ∀ (x : BitVec 64) (hx : (x - a).toNat < bs.length), h.phys x = some (.rw (f (x - a).toNat)) := by
    intro x hx
    have k := hc x
    simp only [Heap.bytesK, dif_pos hx] at k
    show h.phys x = some (.rw (((h.phys (a + BitVec.ofNat 64 (x - a).toNat)).map HeapCell.byte).getD 0#8))
    rw [addr_of_sub]
    rcases e : h.phys x with - | (b | b)
    · rw [e] at k; exact k.elim
    · rfl
    · rw [e] at k; exact k.elim
  refine ⟨(List.range bs.length).map f, ?_⟩
  dsimp only
  rw [pure_sepConj]
  have hlen : ((List.range bs.length).map f).length = bs.length := by simp
  refine ⟨⟨hlen, fun j hj hW => ?_⟩, pointsToBytes_holds.mpr ⟨by rw [hlen]; exact hl, ?_⟩⟩
  · have hx : ((a + BitVec.ofNat 64 j) - a).toNat = j := by
      have : j < 2 ^ 64 := by omega
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt this
    have k := hc (a + BitVec.ofNat 64 j)
    have k' := cellLoose_eq hW k
    have e := hcell (a + BitVec.ofNat 64 j) (by rw [hx]; exact hj)
    simp only [Heap.bytesK] at k'
    rw [e, hx] at k'
    rw [dif_pos hj] at k'
    rw [List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem hj, Option.map_some]
    injection k' with k'; injection k' with k'; rw [k']
  · refine Heap.ext (funext fun x => ?_) (funext fun x => hm x)
    show h.phys x = (if hx : (x - a).toNat < ((List.range bs.length).map f).length then some (HeapCell.rw ((List.range bs.length).map f)[(x - a).toNat]) else none)
    by_cases hx : (x - a).toNat < bs.length
    · rw [dif_pos (by rw [hlen]; exact hx), hcell x hx]
      simp
    · rw [dif_neg (by rw [hlen]; exact hx)]
      have k := hc x
      simp only [Heap.bytesK, dif_neg hx] at k
      exact cellLoose_none_left k

/-- **A region stays a region.** -/
theorem loose_region {a : BitVec 64} {n : Nat} : Loose W (memRegion a n) ⊢ memRegion a n := by
  rintro h ⟨h0, ⟨f, rfl⟩, hm, hc⟩
  refine ⟨fun x => ((h.phys x).map HeapCell.byte).getD 0#8, Heap.ext (funext fun x => ?_) (funext fun x => hm x)⟩
  have k := hc x
  simp only [regionHeap] at k ⊢
  by_cases hx : InRegion a n x
  · rw [if_pos hx] at k ⊢
    rcases e : h.phys x with - | (b | b)
    · rw [e] at k; exact k.elim
    · rfl
    · rw [e] at k; exact k.elim
  · rw [if_neg hx] at k ⊢; exact cellLoose_none_left k

/-- What is a region in `P` is a region in the loose `P`. -/
theorem loose_to_region {a : BitVec 64} {n : Nat} (h : P ⊢ memRegion a n) : Loose W P ⊢ memRegion a n :=
  entails_trans (loose_mono h) loose_region

/-! ## A stretch written again with its old bytes -/

/-! ## The run -/

/-- The mapped addresses are those of `m0`. -/
theorem sameKeys_closed (W : Nat → Prop) (m0 : DataMem) : StoreClosed W (ConLecheX86.Check.V2.DomKeep.SameKeys m0) :=
  fun _ _ _ _ v _ hs hl _ x => (ConLecheX86.Check.V2.DomKeep.storeInt_keys hl v x).trans (hs x)

/-- A cell with its byte replaced. -/
def setByte (b : BitVec 8) : HeapCell → HeapCell
  | .rw _ => .rw b
  | .ro _ => .ro b

/-- **Of two memories with the same mapped addresses that agree outside `W`, the second satisfies loosely what the first satisfies**, beside a heap that both match. -/
theorem sat_loose {m m' : DataMem} (hk : ConLecheX86.Check.V2.DomKeep.SameKeys m m') (ho : SameOut W m m') {hF : Heap} (hF' : hF.KMatches m')
    (h : m ⊨ P ∗ exactly hF) : m' ⊨ Loose W P ∗ exactly hF := by
  obtain ⟨_, ⟨h1, h2, hd, rfl, hp, rfl⟩, hm⟩ := h
  have hm1 := Heap.KMatches.union_left hm
  let v : BitVec 64 → BitVec 8 := fun a => ((m'.get? a).map UInt8.toBitVec).getD 0#8
  have hv : ∀ a, h1.phys a ≠ none → m'.get? a = some (UInt8.ofBitVec (v a)) := by
    intro a ha
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ha
    have hin : a ∈ m := by
      have := hm1 a c hc
      rw [Std.ExtHashMap.get?_eq_getElem?] at this
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [this]; rfl)
    have hin' := (hk a).mpr hin
    have e : m'[a]? = some m'[a] := Std.ExtHashMap.getElem?_eq_some_getElem hin'
    show m'.get? a = some (UInt8.ofBitVec (((m'.get? a).map UInt8.toBitVec).getD 0#8))
    rw [Std.ExtHashMap.get?_eq_getElem?, e]; rfl
  let r : Heap := { phys := fun a => (h1.phys a).map (setByte (v a)), mapped := h1.mapped }
  have hr : r.KMatches m' := by
    intro a c hc
    have hc' : (h1.phys a).map (setByte (v a)) = some c := hc
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.mp hc'
    rw [hv a (by rw [h0]; exact Option.some_ne_none _)]
    cases c0 <;> rfl
  refine ⟨r.union h2, ⟨r, h2, ⟨fun a => ?_, hd.2⟩, rfl, ⟨h1, hp, fun _ => rfl, fun a => ?_⟩, rfl⟩, Heap.KMatches.union hr hF'⟩
  · rcases hd.1 a with e | e | ⟨b, e1, e2⟩
    · left; show (h1.phys a).map _ = none; rw [e]; rfl
    · exact Or.inr (Or.inl e)
    · refine Or.inr (Or.inr ⟨b, ?_, e2⟩)
      show (h1.phys a).map (setByte (v a)) = _
      rw [e1]
      have h3 := hF' a _ e2
      rw [hv a (by rw [e1]; exact Option.some_ne_none _)] at h3
      have h4 : UInt8.ofBitVec (v a) = UInt8.ofBitVec b := Option.some.inj h3
      have h5 : v a = b := congrArg UInt8.toBitVec h4
      rw [h5]; rfl
  · show CellLoose _ (h1.phys a) ((h1.phys a).map (setByte (v a)))
    rcases e : h1.phys a with - | c
    · trivial
    · have hb : ¬ W a.toNat → v a = c.byte := by
        intro hW
        have h3 := hm1 a c e
        have h4 := hv a (by rw [e]; exact Option.some_ne_none _)
        have h5 : m'.get? a = m.get? a := by simpa only [Std.ExtHashMap.get?_eq_getElem?] using ho a hW
        rw [h5, h3] at h4
        exact (congrArg UInt8.toBitVec (Option.some.inj h4)).symm
      cases c <;> exact hb

/-! ## What an assertion owns -/

/-- **`P` owns exactly the addresses `D`**, each in a read-write cell (and no mapping token). -/
def Owns (P : SepProp) (D : BitVec 64 → Prop) : Prop :=
  ∀ h, P.holds h → (∀ x, D x ↔ h.phys x ≠ none) ∧ (∀ x b, h.phys x ≠ some (.ro b)) ∧ ∀ x, h.mapped x = false

variable {A A' B F G : SepProp} {D D' : BitVec 64 → Prop}

theorem Owns.congr (h : Owns P D) (hD : ∀ x, D x ↔ D' x) : Owns P D' :=
  fun g hg => ⟨fun x => (hD x).symm.trans ((h g hg).1 x), (h g hg).2⟩

theorem owns_emp : Owns emp (fun _ => False) := by
  rintro h rfl
  exact ⟨fun x => ⟨False.elim, fun hx => hx rfl⟩, fun x b => nofun, fun _ => rfl⟩

theorem owns_exists {α : Sort _} {P : α → SepProp} (h : ∀ x, Owns (P x) D) : Owns (∃∗ x, P x) D :=
  fun g ⟨x, hx⟩ => h x g hx

theorem owns_sepConj (hP : Owns P D) (hQ : Owns Q D') : Owns (P ∗ Q) (fun x => D x ∨ D' x) := by
  rintro h ⟨h1, h2, -, rfl, hp, hq⟩
  obtain ⟨a1, b1, m1⟩ := hP h1 hp
  obtain ⟨a2, b2, m2⟩ := hQ h2 hq
  refine ⟨fun x => ?_, fun x b => ?_, fun x => by show (h1.mapped x || h2.mapped x) = false; rw [m1, m2]; rfl⟩
  · show D x ∨ D' x ↔ (h1.phys x).or (h2.phys x) ≠ none
    rw [a1 x, a2 x]
    cases h1.phys x <;> cases h2.phys x <;> simp
  · show (h1.phys x).or (h2.phys x) ≠ _
    have e1 := b1 x b; have e2 := b2 x b
    revert e1 e2
    cases h1.phys x <;> cases h2.phys x <;> simp_all

theorem owns_region (a : BitVec 64) (n : Nat) : Owns (memRegion a n) (InRegion a n) := by
  rintro h ⟨f, rfl⟩
  refine ⟨fun x => ?_, fun x b => ?_, fun _ => rfl⟩ <;> simp only [regionHeap] <;> split <;> simp_all

theorem owns_bytes (a : BitVec 64) (bs : List (BitVec 8)) : Owns (a ↦ₛ bs) (InRegion a bs.length) := by
  intro h hp
  obtain ⟨-, rfl⟩ := pointsToBytes_holds.mp hp
  refine ⟨fun x => ?_, fun x b => ?_, fun _ => rfl⟩
  · show (x - a).toNat < bs.length ↔ (if hx : (x - a).toNat < bs.length then some (HeapCell.rw bs[(x - a).toNat]) else none) ≠ none
    by_cases hx : (x - a).toNat < bs.length
    · rw [dif_pos hx]; exact ⟨fun _ => Option.some_ne_none _, fun _ => hx⟩
    · rw [dif_neg hx]; exact ⟨fun h => absurd h hx, fun h => absurd rfl h⟩
  · show (if hx : (x - a).toNat < bs.length then some (HeapCell.rw bs[(x - a).toNat]) else none) ≠ _
    split <;> simp

theorem owns_words64 (a : BitVec 64) (ws : List (BitVec 64)) : Owns (a ↦₆₄* ws) (InRegion a (8 * ws.length)) := by
  rw [pointsToWords64_eq_pointsToBytes, ← unpackL_length]; exact owns_bytes _ _

theorem owns_word64 (a w : BitVec 64) : Owns (a ↦₆₄ w) (InRegion a 8) := by
  rw [pointsTo64_eq_pointsToBytes]; exact owns_bytes _ _

theorem owns_word32 (a : BitVec 64) (w : BitVec 32) : Owns (a ↦₃₂ w) (InRegion a 4) := by
  rw [pointsTo32_eq_pointsToBytes]; exact owns_bytes _ _

theorem owns_loose (h : Owns P D) : Owns (Loose W P) D := by
  rintro g ⟨h0, hp, hm, hc⟩
  obtain ⟨a, b, m⟩ := h h0 hp
  refine ⟨fun x => (a x).trans ⟨fun hx e => ?_, fun hx e => ?_⟩, fun x v e => ?_, fun x => (hm x).trans (m x)⟩
  · have k := hc x; rw [e] at k; exact hx (cellLoose_none_right k)
  · have k := hc x; rw [e] at k; exact hx (cellLoose_none_left k)
  · have k := hc x; rw [e] at k
    rcases hx : h0.phys x with - | (v' | v')
    · rw [hx] at k; exact k
    · rw [hx] at k; exact k
    · exact b x v' hx

/-- **A part of the memory seen anew**: when the memory satisfies `A` beside `F`, and also `A'` beside something, and the two own the same addresses, then it satisfies `A'` beside `F`. -/
theorem sat_swap {m : DataMem} (hA : Owns A D) (hA' : Owns A' D) (h : m ⊨ A ∗ F) (h' : m ⊨ A' ∗ G) : m ⊨ A' ∗ F := by
  obtain ⟨_, ⟨h1, h2, hd, rfl, hp, hf⟩, hm⟩ := h
  obtain ⟨_, ⟨k1, k2, hd', rfl, hp', -⟩, hm'⟩ := h'
  obtain ⟨a1, b1, -⟩ := hA h1 hp
  obtain ⟨a2, -, m2⟩ := hA' k1 hp'
  have hk : ∀ x, k1.phys x = none ∨ h2.phys x = none := fun x => by
    by_cases hx : k1.phys x = none
    · exact Or.inl hx
    · rcases hd.1 x with e | e | ⟨b, e, -⟩
      · exact absurd e ((a1 x).mp ((a2 x).mpr hx))
      · exact Or.inr e
      · exact absurd e (b1 x b)
  exact ⟨k1.union h2, ⟨k1, h2, ⟨fun x => (hk x).elim Or.inl fun e => Or.inr (Or.inl e), fun x => Or.inl (m2 x)⟩, rfl, hp', hf⟩,
    Heap.KMatches.union (Heap.KMatches.union_left hm') (Heap.KMatches.union_right hd hm)⟩

/-! ## Two memories compared, stretch by stretch -/

/-- **A region is a region again** in a memory with the same mapped addresses. -/
theorem sat_region_again {m m' : DataMem} (hk : ConLecheX86.Check.V2.DomKeep.SameKeys m m') {a : BitVec 64} {n : Nat} {hF : Heap} (hF' : hF.KMatches m')
    (h : m ⊨ memRegion a n ∗ exactly hF) : m' ⊨ memRegion a n ∗ exactly hF :=
  Satisfies.mono (sepConj_mono_left loose_region) (sat_loose (W := fun _ => True) hk (fun _ hx => absurd trivial hx) hF' h)

/-- A byte of a byte list in a memory that satisfies it. -/
theorem sat_byte {m : DataMem} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} (h : m ⊨ (a ↦ₛ bs) ∗ F) {x : BitVec 64} (hx : (x - a).toNat < bs.length) :
    m[x]? = some (UInt8.ofBitVec bs[(x - a).toNat]) := by
  obtain ⟨_, ⟨h1, h2, -, rfl, hb, -⟩, hm⟩ := h
  obtain ⟨-, rfl⟩ := pointsToBytes_holds.mp hb
  have := Heap.KMatches.union_left hm x (.rw bs[(x - a).toNat]) (by simp only [Heap.bytesK, dif_pos hx])
  rwa [Std.ExtHashMap.get?_eq_getElem?] at this

/-- **Two memories that hold the same byte list at a place agree there.** -/
theorem agree_bytes {m m' : DataMem} {a : BitVec 64} {bs : List (BitVec 8)} {F F' : SepProp} (h : m ⊨ (a ↦ₛ bs) ∗ F) (h' : m' ⊨ (a ↦ₛ bs) ∗ F') {x : BitVec 64}
    (hx : InRegion a bs.length x) : m'[x]? = m[x]? :=
  (sat_byte h' hx).trans (sat_byte h hx).symm

theorem agree_words64 {m m' : DataMem} {a : BitVec 64} {ws : List (BitVec 64)} {F F' : SepProp} (h : m ⊨ (a ↦₆₄* ws) ∗ F) (h' : m' ⊨ (a ↦₆₄* ws) ∗ F') {x : BitVec 64}
    (hx : InRegion a (8 * ws.length) x) : m'[x]? = m[x]? := by
  rw [pointsToWords64_eq_pointsToBytes] at h h'
  exact agree_bytes h h' (by rwa [unpackL_length])

/-- **Two memories that both match a heap agree at its cells.** -/
theorem agree_heap {m m' : DataMem} {hF : Heap} (h : hF.KMatches m) (h' : hF.KMatches m') {x : BitVec 64} (hx : hF.phys x ≠ none) : m'[x]? = m[x]? := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hx
  have e := h x c hc
  have e' := h' x c hc
  rw [Std.ExtHashMap.get?_eq_getElem?] at e e'
  rw [e, e']

/-- **The rest of a region**: a memory that satisfies `A ∗ F`, seen as `A` beside all its other bytes, as they are. -/
theorem sat_outside {m : DataMem} {A : SepProp} (h : m ⊨ A) : ∃ hA : Heap, A.holds hA ∧ hA.KMatches m ∧ m ⊨ A ∗ exactly (hA.outside m) := by
  obtain ⟨hA, ha, hm⟩ := h
  exact ⟨hA, ha, hm, hA.union (hA.outside m), ⟨hA, hA.outside m, Heap.disjoint_outside hA m, rfl, ha, rfl⟩, Heap.KMatches.union hm (Heap.kmatches_outside hA m)⟩

end ConLecheX86.Isa.Loose
