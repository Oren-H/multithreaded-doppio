import DoppioParAsm.EntryCounts
import ConLecheX86.Isa.Loose
import ConLecheX86.Isa.OutKeep
import ConLecheX86.Isa.DomKeep
import X86WP.Heap.Bridge

/-!
# One word of a memory, exchanged

The release's argument about its later tries is about memories that hold the front's number of records. The memories of a worker hold
a smaller number in the same places. The lemmas here go from one to the other: a memory that differs in one word satisfies what the
first one satisfied, with the other number in that word (`other_word`), and there is always such a memory (`some_word`).
-/

open X86WP X86WP.Heap SepProp
open ConLecheX86.Isa
open ConLecheX86.Isa.Loose (Owns)
open ConLecheX86.Isa.OutKeep (SameOut)
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace Doppio.Par.EntryR

variable {A Z F G : SepProp} {a u v w : BitVec 64}

/-- The eight bytes of a word fix it. -/
theorem unpack64_inj {x y : BitVec 64} (h : unpack64 x = unpack64 y) : x = y := by
  simp only [unpack64, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : ∀ (s : Nat), x.extractLsb' s 8 = y.extractLsb' s 8 → x.toNat / 2 ^ s % 256 = y.toNat / 2 ^ s % 256 := by
    intro s hs
    have := congrArg BitVec.toNat hs
    simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.reducePow] using this
  have e0 := e 0 h0
  have e1 := e 8 h1
  have e2 := e 16 h2
  have e3 := e 24 h3
  have e4 := e 32 h4
  have e5 := e 40 h5
  have e6 := e 48 h6
  have e7 := e 56 h7
  refine BitVec.eq_of_toNat_eq ?_
  have hx := x.isLt
  have hy := y.isLt
  simp only [Nat.reducePow, Nat.div_one] at *
  omega

/-- The memories `m` and `m'` differ at most in the addresses `D`, and have the same addresses mapped. -/
structure SameBut (D : BitVec 64 → Prop) (m m' : DataMem) : Prop where
  keys : SameKeys m m'
  out : ∀ y, ¬ D y → m'[y]? = m[y]?

theorem SameBut.symm {D : BitVec 64 → Prop} {m m' : DataMem} (h : SameBut D m m') : SameBut D m' m := ⟨fun y => (h.keys y).symm, fun y hy => (h.out y hy).symm⟩

theorem SameBut.trans {D D' : BitVec 64 → Prop} {m m' m2 : DataMem} (h : SameBut D m m') (h' : SameBut D' m' m2) : SameBut (fun y => D y ∨ D' y) m m2 :=
  ⟨fun y => (h'.keys y).trans (h.keys y), fun y hy => (h'.out y fun h => hy (Or.inr h)).trans (h.out y fun h => hy (Or.inl h))⟩

/-- **The other memory** satisfies what the first one did, with its own words at the addresses `D`. -/
theorem other_word {A A' : SepProp} {D : BitVec 64 → Prop} (hA : Owns A D) (hA' : Owns A' D) {m m' : DataMem} (h : SameBut D m m') (hm : m ⊨ A ∗ F) (hm' : m' ⊨ A' ∗ G) : m' ⊨ A' ∗ F := by
  obtain ⟨_, ⟨c, f, hd, rfl, hc, hf⟩, hk⟩ := hm
  obtain ⟨_, ⟨c', f', hd', rfl, hc', -⟩, hk'⟩ := hm'
  have hd2 : c'.Disjoint f := disj_swap hA hA' hd hc hc'
  refine ⟨c'.union f, ⟨c', f, hd2, rfl, hc', hf⟩, Heap.KMatches.union (Heap.KMatches.union_left hk') fun y z hz => ?_⟩
  have hr : ¬ D y := fun hr => by
    have h1 := hA c hc
    rcases hd.1 y with e | e | ⟨b, e, -⟩
    · exact (h1.1 y).mp hr e
    · rw [e] at hz; cases hz
    · exact h1.2.1 y b e
  have := Heap.KMatches.union_right hd hk y z hz
  rw [Std.ExtHashMap.get?_eq_getElem?] at this ⊢
  rw [h.out y hr]; exact this

/-- **There is a memory with any other word there.** -/
theorem some_word {m : DataMem} (hm : m ⊨ (a ↦₆₄ u) ∗ F) (v : BitVec 64) : ∃ m' : DataMem, SameBut (InRegion a 8) m m' ∧ m' ⊨ (a ↦₆₄ v) ∗ F := by
  rw [pointsTo64_eq_pointsToBytes] at hm
  have h1 := sat_store_bytes (bs' := unpack64 v) hm rfl
  have hl : ((unpack64 v).map UInt8.ofBitVec).length = 8 := rfl
  have hg := fun y => storeBytes_get? m a ((unpack64 v).map UInt8.ofBitVec) (by rw [hl]; decide) y
  refine ⟨_, ⟨fun y => ?_, fun y hy => ?_⟩, by rw [pointsTo64_eq_pointsToBytes a v]; exact h1⟩
  · rw [← Std.ExtHashMap.isSome_getElem?_iff_mem, ← Std.ExtHashMap.isSome_getElem?_iff_mem, ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, hg y]
    by_cases hy : (y - a).toNat < 8
    · obtain ⟨_, ⟨c, f, hd, rfl, hc, -⟩, hk⟩ := hm
      have hn := ((Loose.owns_bytes a (unpack64 u)) c hc).1 y |>.mp hy
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hn
      rw [Heap.KMatches.union_left hk y z hz, List.getElem?_eq_getElem (by rw [hl]; exact hy)]
      simp
    · rw [List.getElem?_eq_none (by rw [hl]; omega), Option.none_or]
  · rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, hg y, List.getElem?_eq_none (by rw [hl]; unfold InRegion at hy; omega), Option.none_or]

/-- One memory, one word. -/
theorem word_agree {m : DataMem} (h : m ⊨ (a ↦₆₄ u) ∗ F) (h' : m ⊨ (a ↦₆₄ v) ∗ G) : u = v := by
  rw [pointsTo64_eq_pointsToBytes] at h h'
  have l1 := loadBytes_of_sat h
  have l2 := loadBytes_of_sat h'
  rw [unpack64_length] at l1 l2
  have e := l1.symm.trans l2
  refine unpack64_inj (List.ext_getElem rfl fun i h1 h2 => ?_)
  have e2 := congrArg (fun l => l[i]?) (Option.some.inj e)
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at e2
  have e3 := congrArg UInt8.toBitVec e2
  simpa using e3

/-- **The word that a memory holds at mapped addresses**, beside a heap that the memory matches and that has no cell there. -/
theorem word_read {m : DataMem} {f : Heap} (hf : f.KMatches m) (hm : ∀ y, InRegion a 8 y → y ∈ m ∧ f.phys y = none) : ∃ u, m ⊨ (a ↦₆₄ u) ∗ exactly f := by
  let g : Heap := ⟨fun y => if InRegion a 8 y then m[y]?.map fun b => .rw b.toBitVec else f.phys y, f.mapped⟩
  have hc : ∀ y, InRegion a (8 * 1) y → ∃ b, g.phys y = some (.rw b) := fun y hy => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.isSome_getElem?_iff_mem.mpr (hm y hy).1)
    exact ⟨b.toBitVec, by show (if InRegion a 8 y then _ else _) = _; rw [if_pos hy, hb]; rfl⟩
  obtain ⟨ws, hl, he⟩ := exactly_words (k := 1) (by decide) hc
  obtain ⟨u, rfl⟩ : ∃ v, ws = [v] := by
    match ws, hl with
    | [v], _ => exact ⟨v, rfl⟩
  rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp] at he
  refine ⟨u, g, ?_, fun y z hz => ?_⟩
  · have : without g a (8 * 1) = f := Heap.ext (funext fun y => by
      show (if InRegion a (8 * 1) y then none else if InRegion a 8 y then _ else f.phys y) = _
      by_cases hy : InRegion a 8 y
      · rw [if_pos hy, (hm y hy).2]
      · rw [if_neg hy, if_neg hy]) rfl
    rw [← this, ← he]; exact rfl
  · have hz' : (if InRegion a 8 y then m[y]?.map fun b => HeapCell.rw b.toBitVec else f.phys y) = some z := hz
    by_cases hy : InRegion a 8 y
    · rw [if_pos hy] at hz'
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hz'
      rw [Std.ExtHashMap.get?_eq_getElem?, hb]; rfl
    · rw [if_neg hy] at hz'; exact hf y z hz'

/-! ## A word beside an exact heap -/

/-- The heap of an exact word and an exact rest, with another word. -/
theorem word_heap {K h : Heap} (h0 : ((a ↦₆₄ u) ∗ exactly K).holds h) (v : BitVec 64) {c : Heap} (hc : (a ↦₆₄ v).holds c) : ((a ↦₆₄ v) ∗ exactly K).holds (c.union K) := by
  obtain ⟨c0, K', hd, -, h1, rfl⟩ := h0
  exact ⟨c, K', disj_swap (Loose.owns_word64 a u) (Loose.owns_word64 a v) hd h1 hc, rfl, hc, rfl⟩

theorem word_inj {c : Heap} (h1 : (a ↦₆₄ u).holds c) (h2 : (a ↦₆₄ v).holds c) : u = v := by
  rw [pointsTo64_eq_pointsToBytes] at h1 h2
  have e1 := pointsToBytes_holds.mp h1
  have e2 := pointsToBytes_holds.mp h2
  have hm : (a ↦ₛ unpack64 u).holds c := h1
  have : unpack64 u = unpack64 v := by
    refine List.ext_getElem rfl fun i hi1 hi2 => ?_
    have a1 := Heap.bytesK_phys_at .rw a (unpack64 u) i hi1 e1.1
    have a2 := Heap.bytesK_phys_at .rw a (unpack64 v) i hi2 e2.1
    rw [← e1.2, e2.2, a2] at a1
    exact (HeapCell.rw.inj (Option.some.inj a1)).symm
  exact unpack64_inj this

/-- One word fixes the split. -/
theorem word_same {K h : Heap} (h0 : ((a ↦₆₄ u) ∗ exactly K).holds h) (h1 : ((a ↦₆₄ v) ∗ Z).holds h) : u = v ∧ Z.holds K := by
  obtain ⟨c, K', hd, rfl, hc, rfl⟩ := h0
  obtain ⟨c', k, hd', hu, hc', hk⟩ := h1
  have o1 := (Loose.owns_word64 a u) c hc
  have o2 := (Loose.owns_word64 a v) c' hc'
  have hp : ∀ y, (c.phys y).or (K'.phys y) = (c'.phys y).or (k.phys y) := fun y => congrFun (congrArg Heap.phys hu) y
  have hmm : ∀ y, (c.mapped y || K'.mapped y) = (c'.mapped y || k.mapped y) := fun y => congrFun (congrArg Heap.mapped hu) y
  have e : c = c' := Heap.ext (funext fun y => by
    by_cases hy : InRegion a 8 y
    · obtain ⟨z1, e1⟩ := Option.ne_none_iff_exists'.mp ((o1.1 y).mp hy)
      obtain ⟨z2, e2⟩ := Option.ne_none_iff_exists'.mp ((o2.1 y).mp hy)
      have := hp y; rw [e1, e2] at this ⊢; exact this
    · rw [Classical.byContradiction fun h => hy ((o1.1 y).mpr h), Classical.byContradiction fun h => hy ((o2.1 y).mpr h)]) (funext fun y => by rw [o1.2.2 y, o2.2.2 y])
  subst e
  refine ⟨word_inj hc hc', ?_⟩
  have : K' = k := Heap.ext (funext fun y => by
    have := hp y
    rcases hd.1 y with e | e | ⟨b, e, -⟩
    · rw [e] at this; exact this
    · rcases hd'.1 y with e' | e' | ⟨b, e', -⟩
      · rw [e'] at this; exact this
      · rw [e, e']
      · exact absurd e' (o1.2.1 y b)
    · exact absurd e (o1.2.1 y b)) (funext fun y => by have := hmm y; rw [o1.2.2 y] at this; exact this)
  rwa [this]

/-- No heap of `A` has a cell in the eight bytes at `a`. -/
def Off (a : BitVec 64) (A : SepProp) : Prop := ∀ p, A.holds p → ∀ y, InRegion a 8 y → p.phys y = none

theorem Off.of {D : BitVec 64 → Prop} (hA : Owns A D) (hD : ∀ y, InRegion a 8 y → ¬ D y) : Off a A :=
  fun p hp y hy => Classical.byContradiction fun e => hD y hy (((hA p hp).1 y).mpr e)

theorem Off.sep {B : SepProp} (h1 : Off a A) (h2 : Off a B) : Off a (A ∗ B) := by
  rintro _ ⟨g1, g2, -, rfl, k1, k2⟩ y hy
  show (g1.phys y).or (g2.phys y) = none
  rw [h1 g1 k1 y hy, h2 g2 k2 y hy]; rfl

/-- **The word lies in the second part**, when the first part has no cell there. -/
theorem word_right (hA : Off a A) {K h : Heap} (h0 : ((a ↦₆₄ u) ∗ exactly K).holds h) (h1 : (A ∗ Z).holds h) :
    ∃ g : Heap, (exactly K ⊢ A ∗ exactly g) ∧ ((a ↦₆₄ u) ∗ exactly g ⊢ Z) := by
  obtain ⟨c, K', hd, rfl, hc, rfl⟩ := h0
  obtain ⟨p, k, hd', hu, hp, hk⟩ := h1
  have o1 := (Loose.owns_word64 a u) c hc
  have hph : ∀ y, (c.phys y).or (K'.phys y) = (p.phys y).or (k.phys y) := fun y => congrFun (congrArg Heap.phys hu) y
  have hmm : ∀ y, (c.mapped y || K'.mapped y) = (p.mapped y || k.mapped y) := fun y => congrFun (congrArg Heap.mapped hu) y
  let g : Heap := ⟨fun y => if InRegion a 8 y then none else k.phys y, k.mapped⟩
  have hin : ∀ y, InRegion a 8 y → (∃ b, c.phys y = some (.rw b)) ∧ K'.phys y = none ∧ p.phys y = none := fun y hy => by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp ((o1.1 y).mp hy)
    refine ⟨?_, ?_, hA p hp y hy⟩
    · cases z with
      | rw b => exact ⟨b, hz⟩
      | ro b => exact absurd hz (o1.2.1 y b)
    · rcases hd.1 y with e | e | ⟨b, e, -⟩
      · exact absurd e ((o1.1 y).mp hy)
      · exact e
      · exact absurd e (o1.2.1 y b)
  have hout : ∀ y, ¬ InRegion a 8 y → c.phys y = none := fun y hy => Classical.byContradiction fun e => hy ((o1.1 y).mpr e)
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    rw [show x = K' from hx]
    refine ⟨p, g, ⟨fun y => ?_, hd'.2⟩, Heap.ext (funext fun y => ?_) (funext fun y => ?_), hp, rfl⟩
    · by_cases hy : InRegion a 8 y
      · exact Or.inl (hin y hy).2.2
      · show Heap.CellDisjoint _ (if _ then _ else _)
        rw [if_neg hy]; exact hd'.1 y
    · show K'.phys y = (p.phys y).or (if InRegion a 8 y then none else k.phys y)
      by_cases hy : InRegion a 8 y
      · rw [if_pos hy, (hin y hy).2.1, (hin y hy).2.2]; rfl
      · have := hph y
        rw [hout y hy, Option.none_or] at this
        rw [if_neg hy]; exact this
    · have := hmm y
      rw [o1.2.2 y, Bool.false_or] at this; exact this
  · rintro x ⟨c2, g', -, rfl, hc2, hg⟩
    rw [show g' = g from hg]
    have e : c2 = c := by
      have h1 := hc2; have h2 := hc
      rw [pointsTo64_eq_pointsToBytes] at h1 h2
      exact (pointsToBytes_holds.mp h1).2.trans (pointsToBytes_holds.mp h2).2.symm
    subst e
    have : c2.union g = k := Heap.ext (funext fun y => by
      show (c2.phys y).or (if InRegion a 8 y then none else k.phys y) = k.phys y
      by_cases hy : InRegion a 8 y
      · have := hph y
        rw [(hin y hy).2.1, (hin y hy).2.2, Option.none_or, Option.or_none] at this
        rw [if_pos hy, Option.or_none]; exact this
      · rw [if_neg hy, hout y hy, Option.none_or]) (funext fun y => by
      show (c2.mapped y || k.mapped y) = k.mapped y
      rw [o1.2.2 y, Bool.false_or])
    rw [this]; exact hk

/-! ## The two places of the count -/

/-- The word `u` at 1200 of the state block `S`, and `v` at 1200 of its copy. -/
def Pair (S u v : BitVec 64) : SepProp := ((S + 1200#64) ↦₆₄ u) ∗ (((S + 57737216#64) + 1200#64) ↦₆₄ v)

/-- The places of the two. -/
def AtPair (S y : BitVec 64) : Prop := InRegion (S + 1200#64) 8 y ∨ InRegion ((S + 57737216#64) + 1200#64) 8 y

theorem owns_pair (S u v : BitVec 64) : Owns (Pair S u v) (AtPair S) := Loose.owns_sepConj (Loose.owns_word64 _ _) (Loose.owns_word64 _ _)

/-- Other counts. -/
theorem some_pair {S u v : BitVec 64} {m : DataMem} (hm : m ⊨ Pair S u v ∗ F) (u' v' : BitVec 64) : ∃ m' : DataMem, SameBut (AtPair S) m m' ∧ m' ⊨ Pair S u' v' ∗ F := by
  unfold Pair at hm
  rw [sepConj_assoc] at hm
  obtain ⟨m1, h1, k1⟩ := some_word hm u'
  rw [sepConj_left_comm] at k1
  obtain ⟨m2, h2, k2⟩ := some_word k1 v'
  refine ⟨m2, h1.trans h2, ?_⟩
  unfold Pair
  rw [sepConj_assoc, sepConj_left_comm]; exact k2

theorem other_pair {S u v u' v' : BitVec 64} {m m' : DataMem} (h : SameBut (AtPair S) m m') (hm : m ⊨ Pair S u v ∗ F) (hm' : m' ⊨ Pair S u' v' ∗ G) : m' ⊨ Pair S u' v' ∗ F :=
  other_word (owns_pair S u v) (owns_pair S u' v') h hm hm'

theorem same_word {m m' : DataMem} (h : m ⊨ (a ↦₆₄ u) ∗ F) (h' : m' ⊨ (a ↦₆₄ u) ∗ G) {y : BitVec 64} (hy : InRegion a 8 y) : m'[y]? = m[y]? := by
  have e : (a ↦₆₄ u) = (a ↦₆₄* [u]) := by rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [e] at h h'
  exact Loose.agree_words64 h h' hy

theorem same_pair {S u v : BitVec 64} {m m' : DataMem} (h : m ⊨ Pair S u v ∗ F) (h' : m' ⊨ Pair S u v ∗ G) {y : BitVec 64} (hy : AtPair S y) : m'[y]? = m[y]? := by
  unfold Pair at h h'
  rcases hy with hy | hy
  · rw [sepConj_assoc] at h h'; exact same_word h h' hy
  · rw [sepConj_assoc, sepConj_left_comm] at h h'; exact same_word h h' hy

theorem pair_fst {S u v : BitVec 64} {m : DataMem} (h : m ⊨ Pair S u v ∗ F) : m ⊨ ((S + 1200#64) ↦₆₄ u) ∗ anyHeap := by
  unfold Pair at h; rw [sepConj_assoc] at h; exact Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h

theorem pair_snd {S u v : BitVec 64} {m : DataMem} (h : m ⊨ Pair S u v ∗ F) : m ⊨ (((S + 57737216#64) + 1200#64) ↦₆₄ v) ∗ anyHeap := by
  unfold Pair at h; rw [sepConj_assoc, sepConj_left_comm] at h; exact Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h

/-- Two steps of a run over the lowered memories, seen over the raised ones: what stays the same there stays the same here. -/
theorem raised_keys {S : BitVec 64} {m m' n n' : DataMem} (h : SameBut (AtPair S) m n) (h' : SameBut (AtPair S) m' n') (hk : SameKeys m m') : SameKeys n n' :=
  fun y => (h'.keys y).trans ((hk y).trans (h.keys y).symm)

theorem raised_out {S u v : BitVec 64} {W : Nat → Prop} {m m' n n' : DataMem} (h : SameBut (AtPair S) m n) (h' : SameBut (AtPair S) m' n') (hn : n ⊨ Pair S u v ∗ F) (hn' : n' ⊨ Pair S u v ∗ G)
    (hk : ConLecheX86.Isa.OutKeep.SameOut W m m') : ConLecheX86.Isa.OutKeep.SameOut W n n' := fun y hy => by
  by_cases hp : AtPair S y
  · exact same_pair hn hn' hp
  · rw [h'.out y hp, h.out y hp]; exact hk y hy

/-! ## A word of a list -/

/-- A word of a list of words, taken out; the rest does not depend on it. -/
theorem word_at (i : Nat) : ∀ (p : BitVec 64) (ws : List (BitVec 64)), i < ws.length → ∃ K : SepProp, ∀ u, (p ↦₆₄* ws.set i u) = ((p + BitVec.ofNat 64 (8 * i)) ↦₆₄ u) ∗ K := by
  induction i with
  | zero =>
    intro p ws hi
    match ws, hi with
    | w :: ws, _ => exact ⟨(p + 8#64) ↦₆₄* ws, fun u => by rw [List.set_cons_zero, pointsToWords64_cons, show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero _]⟩
  | succ i ih =>
    intro p ws hi
    match ws, hi with
    | w :: ws, hi =>
      obtain ⟨K, hK⟩ := ih (p + 8#64) ws (Nat.lt_of_succ_lt_succ hi)
      refine ⟨(p ↦₆₄ w) ∗ K, fun u => ?_⟩
      rw [List.set_cons_succ, pointsToWords64_cons, hK, show p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2; omega]
      ac_rfl

/-- Two lists of words at one place of one memory. -/
theorem words_agree {p : BitVec 64} {ws vs : List (BitVec 64)} (hl : ws.length = vs.length) {m : DataMem} (h : m ⊨ (p ↦₆₄* ws) ∗ F) (h' : m ⊨ (p ↦₆₄* vs) ∗ G) : ws = vs := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  obtain ⟨K1, e1⟩ := word_at i p ws h1
  obtain ⟨K2, e2⟩ := word_at i p vs h2
  have e1 := e1 ws[i]
  have e2 := e2 vs[i]
  rw [List.set_getElem_self] at e1 e2
  rw [e1, sepConj_assoc] at h
  rw [e2, sepConj_assoc] at h'
  exact word_agree h h'

theorem set_same (ws : List (BitVec 64)) {i : Nat} (hi : i < ws.length) : ws.set i (ws.getD i 0#64) = ws := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.set_getElem_self hi

end Doppio.Par.EntryR

#print axioms Doppio.Par.EntryR.other_word
#print axioms Doppio.Par.EntryR.some_word
#print axioms Doppio.Par.EntryR.word_same
#print axioms Doppio.Par.EntryR.word_right
#print axioms Doppio.Par.EntryR.word_at
#print axioms Doppio.Par.EntryR.words_agree
#print axioms Doppio.Par.EntryR.word_read
