import ConLecheX86.F2.Again.GoTail
import ConLecheX86.F2.Entries.BridgeProof
import ConLecheX86.F2.Entries.JunctionAreas
import ConLecheX86.F2.Walk.Support
import ConLecheX86.F2.Again.Mark
import ConLecheX86.F2.Compose.FrPost.AreasJunction
import ConLecheX86.Isa.Carve
import ConLecheX86.F2.Again.Restart.Areas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Compose.FrPost.AreasZero (meet AreasZ)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE)
open ConLecheX86.Isa
open ConLecheX86.Isa.Loose (Owns)

namespace ConLecheX86.F2.Again

/-! ## Exact heaps -/

theorem exactly_of {A : SepProp} {h : Heap} (ha : A.holds h) : exactly h ⊢ A := by
  rintro g rfl; exact ha

theorem exactly_union {h1 h2 : Heap} (hd : h1.Disjoint h2) : exactly (h1.union h2) = exactly h1 ∗ exactly h2 := by
  refine SepProp.Entails.antisymm ?_ ?_
  · rintro g rfl; exact ⟨h1, h2, hd, rfl, rfl, rfl⟩
  · rintro g ⟨_, _, -, rfl, rfl, rfl⟩; rfl

/-- A heap without a stretch. -/
def without (h : Heap) (a : BitVec 64) (n : Nat) : Heap := { phys := fun x => if InRegion a n x then none else h.phys x, mapped := h.mapped }

/-- **A heap that owns a stretch of words is these words beside the rest of it.** -/
theorem exactly_words {h : Heap} {a : BitVec 64} {k : Nat} (hk : 8 * k ≤ 2 ^ 64) (hc : ∀ x, InRegion a (8 * k) x → ∃ b, h.phys x = some (.rw b)) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ exactly h = (a ↦₆₄* ws) ∗ exactly (without h a (8 * k)) := by
  let f : BitVec 64 → BitVec 8 := fun x => ((h.phys x).map HeapCell.byte).getD 0#8
  have hf : ∀ x, InRegion a (8 * k) x → h.phys x = some (.rw (f x)) := fun x hx => by
    obtain ⟨b, hb⟩ := hc x hx
    show h.phys x = some (.rw (((h.phys x).map HeapCell.byte).getD 0#8))
    rw [hb]; rfl
  obtain ⟨ws, hw⟩ := ConLecheX86.F2.Again.Restart.region_words k a hk (regionHeap a (8 * k) f) ⟨f, rfl⟩
  dsimp only at hw
  rw [pure_sepConj] at hw
  obtain ⟨hl, hw⟩ := hw
  have hd : (regionHeap a (8 * k) f).Disjoint (without h a (8 * k)) := by
    refine ⟨fun x => ?_, fun x => Or.inl rfl⟩
    by_cases hx : InRegion a (8 * k) x
    · exact Or.inr (Or.inl (ite_eq_left hx))
    · exact Or.inl (ite_eq_right hx)
  have hu : h = (regionHeap a (8 * k) f).union (without h a (8 * k)) := by
    refine Heap.ext (funext fun x => ?_) (funext fun x => ?_)
    · show h.phys x = (if InRegion a (8 * k) x then some (HeapCell.rw (f x)) else none).or (if InRegion a (8 * k) x then none else h.phys x)
      by_cases hx : InRegion a (8 * k) x
      · rw [ite_eq_left hx, ite_eq_left hx, Option.or_none]; exact hf x hx
      · rw [ite_eq_right hx, ite_eq_right hx, Option.none_or]
    · show h.mapped x = (false || h.mapped x); rw [Bool.false_or]
  refine ⟨ws, hl, ?_⟩
  have hone : (a ↦₆₄* ws) = exactly (regionHeap a (8 * k) f) := by
    rw [pointsToWords64_eq_pointsToBytes] at hw ⊢
    refine SepProp.Entails.antisymm (fun g hg => ?_) (exactly_of hw)
    exact (pointsToBytes_holds.mp hg).2.trans (pointsToBytes_holds.mp hw).2.symm
  rw [hone, ← exactly_union hd, ← hu]

/-! ## The junction -/

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The fold's view, with all that the reading says of its witness, and the tiers' words. -/
def View {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs) : SepProp :=
  FrontOutRQ (P.M a).I (P.Q a) a.b a.pb (Wof a) (P.B a) (P.lo a) (P.top a - 8#64) ∗ P.TierIn a

/-- The view as a fold asks for it. -/
def FoldView {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs) : SepProp :=
  FrontOutRE (P.M a).I (P.E a) a.b a.pb (Wof a) (P.B a) (P.lo a) (P.top a - 8#64) ∗ P.TierIn a

/-- The places of the copy and of the flag, with anything in them. -/
def AgainPlace (S : BitVec 64) : SepProp := memRegion (S + 57737216#64) 4096 ∗ (∃∗ v : BitVec 64, Flag S v)

/-- **The junction of the two entries as the fold with a second try wants it.** -/
def JAgain {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs) : SepProp :=
  ⌜P.ElOK a⌝ ∗ (meet (View P a ∗ anyHeap) (AreasZ a ∗ anyHeap) ∗ (ExtraCells a (P.top a) (P.B a) ∗ AgainPlace (Wof a)))

/-- It is the junction with the areas (`JA`). -/
theorem ja_again {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs) : JA P a = JAgain P a := rfl

/-- The addresses that the junction names beside the view. -/
def Named (S top : BitVec 64) (x : BitVec 64) : Prop :=
  InRegion S 56 x ∨ InRegion (S + 1216#64) 8 x ∨ InRegion (S + 2144#64) 8 x ∨ InRegion (S + 4088#64) 8 x ∨ InRegion (S + 512#64) 8 x ∨ InRegion (S + 1208#64) 8 x ∨
    InRegion (S + 1408#64) 8 x ∨ InRegion (S + 520#64) 8 x ∨ InRegion (top - 8#64) 8 x ∨ InRegion (S + 57737216#64) 4096 x ∨ InRegion (S + 57741312#64) 8 x

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem owns_named (a : CallArgs) (top B : BitVec 64) : Owns (ExtraCells a top B ∗ AgainPlace (Wof a)) (Named (Wof a) top) := by
  unfold ExtraCells AgainPlace
  refine Owns.congr (Loose.owns_sepConj (Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_region _ _) <|
    Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <|
    Loose.owns_sepConj (Loose.owns_word64 _ _) (Loose.owns_region _ _)) (Loose.owns_sepConj (Loose.owns_region _ _) (Loose.owns_exists fun v => Loose.owns_word64 _ _))) fun x => ?_
  unfold Named
  constructor
  · rintro ((h | h | h | h | h | h | h | h | h) | (h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- A stretch inside a writable one is writable. -/
theorem wrOK_inside {a p : BitVec 64} {n k : Nat} (h : WrOK a n) (hin : ∀ x, InRegion p k x → InRegion a n x) (hk : k ≤ 2 ^ 64) : WrOK p k := by
  intro j hj
  have hx : InRegion p k (p + BitVec.ofNat 64 j) := by
    show (p + BitVec.ofNat 64 j - p).toNat < k
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hj
  have hy := h _ (hin _ hx)
  have e : (a.toNat + (p + BitVec.ofNat 64 j - a).toNat) % 2 ^ 64 = (p.toNat + j) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt; have := p.isLt
    omega
  rwa [e] at hy

/-! ## The cells of the read-only parts -/

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The cells of read-only bytes lie in their block. -/
theorem supp_bytesRO {Q : BitVec 64 → HeapCell → Prop} : ∀ (bs : List (BitVec 8)) (p : BitVec 64), (∀ (x : BitVec 64) b, InBlock p bs.length x.toNat → Q x (.ro b)) → ConLecheX86.F2.Walk.Support.Supp Q (pointsToBytesRO p bs)
  | [], _, _ => by
    rintro _ rfl
    exact ⟨fun x c hc => (by cases hc), fun x => rfl⟩
  | b :: bs, p, hq => by
    refine ConLecheX86.F2.Walk.Support.supp_sepConj (P1 := pointsTo8RO p b) ?_ (supp_bytesRO bs (p + 1#64) fun x b' ⟨i, hi, hx⟩ => hq x b' ⟨i + 1, by rw [List.length_cons]; omega, ?_⟩)
    · rintro _ rfl
      refine ⟨fun x c hc => ?_, fun x => rfl⟩
      simp only [Heap.singletonRO] at hc
      split at hc
      · rename_i hx
        cases hc
        rw [hx]
        exact hq p b ⟨0, by rw [List.length_cons]; omega, by rw [Nat.add_zero, Nat.mod_eq_of_lt p.isLt]⟩
      · cases hc
    · rw [hx, BitVec.toNat_add, Nat.mod_add_mod, show (1#64).toNat = 1 from rfl, Nat.add_assoc, Nat.add_comm 1 i]

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The cells of the image of a list of directives lie at their addresses. -/
theorem supp_imageFrom [Kraken.Labels] {Q : BitVec 64 → HeapCell → Prop} (addr : Nat → Int64) : ∀ (ds : Program) (i0 : Nat),
    (∀ (i : Nat) d, ds[i]? = some d → ∀ (x : BitVec 64) b, InBlock (addr (i0 + i)).toBitVec (ConLecheX86.Check.dirImage d (addr (i0 + i))).length x.toNat → Q x (.ro b)) →
    ConLecheX86.F2.Walk.Support.Supp Q (ConLecheX86.Check.imageFrom addr ds i0)
  | [], _, _ => by
    rintro _ rfl
    exact ⟨fun x c hc => (by cases hc), fun x => rfl⟩
  | d :: ds, i0, hq => by
    refine ConLecheX86.F2.Walk.Support.supp_sepConj (P1 := pointsToBytesRO (addr i0).toBitVec (ConLecheX86.Check.dirImage d (addr i0))) (supp_bytesRO _ _ fun x b hx => hq 0 d rfl x b hx) ?_
    refine supp_imageFrom addr ds (i0 + 1) fun i d' hd x b hx => hq (i + 1) d' (by simpa using hd) x b ?_
    rwa [show i0 + (i + 1) = i0 + 1 + i by omega]

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The cells of the read-only parts lie in the pin data and in the text's image. -/
theorem supp_RO2 [Host] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) : ConLecheX86.F2.Walk.Support.Supp (RegionCell code ro k0 k1 a) (RO2 code ro k0 k1 a) := by
  refine ConLecheX86.F2.Walk.Support.supp_sepConj (supp_bytesRO _ _ fun x b hx => Or.inl ?_) (ConLecheX86.F2.Walk.Support.supp_sepConj ?_ ?_)
  · rwa [ConLecheX86.F2.Entries.BridgeProof.bytesOf_length] at hx
  · exact supp_imageFrom _ _ _ fun i d hd x b hx => Or.inr (Or.inl ⟨i, d, hd, by rwa [Nat.zero_add] at hx⟩)
  · exact supp_imageFrom _ _ _ fun i d hd x b hx => Or.inr (Or.inr ⟨i, d, hd, by rwa [Nat.zero_add] at hx⟩)

/-- **What the walk knows of the heap `hT`** that it carries through: it holds the view and the areas, and every byte of the work region that the junction does not name. -/
structure Whole {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs) (hT : Heap) : Prop where
  el : P.ElOK a
  view : exactly hT ⊢ View P a ∗ anyHeap
  areas : exactly hT ⊢ AreasZ a ∗ anyHeap
  own : ∀ x, InRegion a.work a.wlen x → Named (Wof a) (P.top a) x ∨ ∃ b, hT.phys x = some (.rw b)
  /-- every cell of it is a cell of the region the fold may be handed -/
  reg : ∀ x c, hT.phys x = some c → RegionCell code ro k0 k1 a x c
  /-- what the junction names lies in the work region -/
  inside : ∀ x, Named (Wof a) (P.top a) x → InRegion a.work a.wlen x

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The read-only parts hold no read-write cell. -/
theorem ro_only {code ro : Program} [Host] {k0 k1 : Nat} {a : CallArgs} {h : Heap} (hh : (RO2 code ro k0 k1 a).holds h) (x : BitVec 64) (b : BitVec 8) : h.phys x ≠ some (.rw b) := by
  intro e
  obtain ⟨b', hb'⟩ := (((ROPlain.pointsToBytesRO a.pins (bytesOf a.pb)).sepConj (ConLecheX86.Engine.TopHeap.roPlain_textImage _ _ _ _)) h hh).1 x _ e
  cases hb'

/-- **The second call's memory, opened**: one heap with the view, the areas and all that is not named, beside the named words, the lent table and the read-only parts. -/
theorem open_fold {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (a : CallArgs) (Inv : CallArgs → List (BitVec 8) → Prop)
    (hI : ∀ w, Inv a w → pointsToBytes a.work w ∗ pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1 ⊢ JAgain P a ∗ anyHeap)
    (htbl : RO2 code ro k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 a) :
    callPreFold code ro k0 k1 Inv a ⊢ ∃∗ hT : Heap, ⌜Whole P a hT⌝ ∗
      (exactly hT ∗ ((ExtraCells a (P.top a) (P.B a) ∗ AgainPlace (Wof a)) ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 a))) := by
  have hdup : RO2 code ro k0 k1 a ⊢ RO2 code ro k0 k1 a ∗ RO2 code ro k0 k1 a :=
    Lend.dup ((ROPlain.pointsToBytesRO _ _).sepConj (ConLecheX86.Engine.TopHeap.roPlain_textImage _ _ _ _))
  have e1 : callPreFold code ro k0 k1 Inv a = RO2 code ro k0 k1 a ∗ (∃∗ w : List (BitVec 8), ⌜w.length = a.wlen ∧ Inv a w⌝ ∗ pointsToBytes a.work w) := by
    unfold callPreFold RO2; ac_rfl
  have key : RO2 code ro k0 k1 a ∗ (∃∗ w : List (BitVec 8), ⌜w.length = a.wlen ∧ Inv a w⌝ ∗ pointsToBytes a.work w) ⊢
      ∃∗ hT : Heap, ⌜Whole P a hT⌝ ∗ (exactly hT ∗ (ExtraCells a (P.top a) (P.B a) ∗ AgainPlace (Wof a))) := by
    rintro h ⟨hr, hw', hd, rfl, hro, w, hw⟩
    dsimp only at hw
    rw [pure_sepConj] at hw
    obtain ⟨⟨hl, hinv⟩, hw⟩ := hw
    have hj : (JAgain P a ∗ anyHeap).holds (hr.union hw') := by
      rw [Heap.union_comm hd]
      exact hI w hinv _ ⟨hw', hr, hd.symm, rfl, hw, hro⟩
    have hj2 : ((⌜P.ElOK a⌝ ∗ (meet (View P a ∗ anyHeap) (AreasZ a ∗ anyHeap) ∗ anyHeap)) ∗ (ExtraCells a (P.top a) (P.B a) ∗ AgainPlace (Wof a))).holds (hr.union hw') :=
      Entails.of_eq (by unfold JAgain; ac_rfl) _ hj
    obtain ⟨hT, hN, hd2, hu, h1, h2⟩ := hj2
    rw [pure_sepConj] at h1
    obtain ⟨hel, h1⟩ := h1
    refine ⟨hT, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨⟨hel, ?_, ?_, fun x hx => ?_, fun x c hc => ?_, fun x hx => ?_⟩, hT, hN, hd2, hu, rfl, h2⟩
    · refine entails_trans (exactly_of h1) (entails_trans (sepConj_mono_left (ConLecheX86.F2.Compose.FrPost.AreasZero.meet_left _ _)) ?_)
      rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)
    · refine entails_trans (exactly_of h1) (entails_trans (sepConj_mono_left (ConLecheX86.F2.Compose.FrPost.AreasZero.meet_right _ _)) ?_)
      rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)
    · by_cases hn : hN.phys x = none
      · right
        have hb := ((Loose.owns_bytes a.work w) hw' hw).1 x
        rw [hl] at hb
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hb.mp hx)
        have hrw := ((Loose.owns_bytes a.work w) hw' hw).2.1 x
        have hcr : ∃ b, c = .rw b := by
          rcases c with b | b
          · exact ⟨b, rfl⟩
          · exact absurd hc (hrw b)
        obtain ⟨b, rfl⟩ := hcr
        refine ⟨b, ?_⟩
        have e := congrFun (congrArg Heap.phys hu) x
        have e' : (hr.phys x).or (hw'.phys x) = (hT.phys x).or (hN.phys x) := e
        rcases hd.1 x with e0 | e0 | ⟨b', e0, e0'⟩
        · rw [e0, Option.none_or, hn, Option.or_none, hc] at e'; exact e'.symm
        · rw [e0] at hc; cases hc
        · rw [e0'] at hc; cases hc
      · exact Or.inl ((((owns_named a (P.top a) (P.B a)) hN h2).1 x).mpr hn)
    ·
      have e : (hr.phys x).or (hw'.phys x) = (hT.phys x).or (hN.phys x) := congrFun (congrArg Heap.phys hu) x
      rw [hc, Option.some_or] at e
      rcases Option.or_eq_some_iff.mp e with e | ⟨-, e⟩
      · exact (supp_RO2 a hr hro).1 x c e
      · have hb := (Loose.owns_bytes a.work w) hw' hw
        have hx := (hb.1 x).mpr (by rw [e]; exact fun h => by cases h)
        rw [hl] at hx
        rcases c with b | b
        · refine ⟨(x - a.work).toNat, hx, ?_⟩
          exact ConLecheX86.F2.Walk.Support.toNat_eq_add_sub x a.work
        · exact absurd e (hb.2.1 x b)
    ·
      obtain ⟨o1, o2, -⟩ := (owns_named a (P.top a) (P.B a)) hN h2
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((o1 x).mp hx)
      have hcr : ∃ b, c = .rw b := by
        rcases c with b | b
        · exact ⟨b, rfl⟩
        · exact absurd hc (o2 x b)
      obtain ⟨b, rfl⟩ := hcr
      have e' : (hr.phys x).or (hw'.phys x) = (hT.phys x).or (hN.phys x) := congrFun (congrArg Heap.phys hu) x
      have hT0 : hT.phys x = none := by
        rcases hd2.1 x with e | e | ⟨b', -, e⟩
        · exact e
        · rw [e] at hc; cases hc
        · rw [e] at hc; cases hc
      rw [hT0, Option.none_or, hc] at e'
      have hro' : ∀ b', hr.phys x ≠ some (.rw b') := ro_only hro x
      have hw0 : hw'.phys x ≠ none := by
        intro e
        rw [e, Option.or_none] at e'
        exact hro' b e'
      have hb := ((Loose.owns_bytes a.work w) hw' hw).1 x
      rw [hl] at hb
      exact hb.mpr hw0
  rw [e1]
  refine entails_trans (sepConj_mono_left (entails_trans hdup (sepConj_mono_left htbl))) ?_
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (RO2 code ro k0 k1 a ∗ (∃∗ w : List (BitVec 8), ⌜w.length = a.wlen ∧ Inv a w⌝ ∗ pointsToBytes a.work w)) ∗
    (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 a))) ?_
  refine entails_trans (sepConj_mono_left key) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun hT => entails_trans ?_ (sepExists_intro hT)
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Again
