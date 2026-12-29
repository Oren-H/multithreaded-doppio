import ConLecheX86.F2.Again.GoTail
import ConLecheX86.F2.Entries.BridgeProof
import ConLecheX86.F2.Entries.JunctionAreas
import ConLecheX86.F2.Walk.Support
import ConLecheX86.F2.Again.Mark
import ConLecheX86.F2.Compose.FrPost.AreasJunction
import ConLecheX86.Isa.Carve

/-!
# The memory at the entry, opened: the release's lemmas, once more

This file is a copy. It holds, word for word but for the namespace (and but for `block_words`, which here asks only for the two fields of
`Whole` that it uses), what the entry `rg_cl_fold` needs of
`ConLecheX86/F2/Again/Open.lean`, `ConLecheX86/F2/Again/FoldHead.lean` and (`region_words`, `wpS_openEx`) `ConLecheX86/F2/Again/Restart/Areas.lean`.
These files import, through `Restart/Areas.lean`, about 640 modules that need more than 13.8 GB of memory to build, and the
lemmas use none of them. On a larger machine the copy can give way to an import.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs bytesOf textImage SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Compose.FrPost.AreasZero (meet AreasZ)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.Isa
open ConLecheX86.Isa.Loose (Owns)
open ConLecheX86.F2.Again (Flag)

namespace Doppio.Par.EntryR

/-- An area of `8 n` bytes is `n` words. -/
theorem region_words : ∀ (n : Nat) (a : BitVec 64), 8 * n ≤ 2 ^ 64 → memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws)
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro [])
    rw [pointsToWords64_nil, sepConj_emp]
    exact Entails.pure_right_only rfl (SepProp.entails_refl _)
  | n + 1, a, h => by
    rw [show 8 * (n + 1) = 8 + 8 * n by lia, memRegion_split a 8 (8 * n) (by lia), memRegion_eight]
    refine SepProp.entails_trans (sepConj_mono_right (region_words n (a + BitVec.ofNat 64 8) (by lia))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: ws))
    rw [pointsToWords64_cons, sepConj_pure_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact SepProp.entails_refl _

/-- Ghost values under a pure fact in the memory, opened. -/
theorem wpS_openEx [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a))) : wpS p Q E s (Satisfies (∃∗ a, ⌜φ a⌝ ∗ C a)) := by
  rintro m ⟨g, ⟨a, hg⟩, hm⟩
  simp only [] at hg
  rw [pure_sepConj] at hg
  exact h a hg.1 m ⟨g, hg.2, hm⟩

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
  obtain ⟨ws, hw⟩ := region_words k a hk (regionHeap a (8 * k) f) ⟨f, rfl⟩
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
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; exact hj
  have hy := h _ (hin _ hx)
  have e : (a.toNat + (p + BitVec.ofNat 64 j - a).toNat) % 2 ^ 64 = (p.toNat + j) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt; have := p.isLt
    lia
  rwa [e] at hy

/-! ## The cells of the read-only parts -/

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The cells of read-only bytes lie in their block. -/
theorem supp_bytesRO {Q : BitVec 64 → HeapCell → Prop} : ∀ (bs : List (BitVec 8)) (p : BitVec 64), (∀ (x : BitVec 64) b, InBlock p bs.length x.toNat → Q x (.ro b)) → ConLecheX86.F2.Walk.Support.Supp Q (pointsToBytesRO p bs)
  | [], _, _ => by
    rintro _ rfl
    exact ⟨fun x c hc => (by cases hc), fun x => rfl⟩
  | b :: bs, p, hq => by
    refine ConLecheX86.F2.Walk.Support.supp_sepConj (P1 := pointsTo8RO p b) ?_ (supp_bytesRO bs (p + 1#64) fun x b' ⟨i, hi, hx⟩ => hq x b' ⟨i + 1, by rw [List.length_cons]; lia, ?_⟩)
    · rintro _ rfl
      refine ⟨fun x c hc => ?_, fun x => rfl⟩
      simp only [Heap.singletonRO] at hc
      split at hc
      · rename_i hx
        cases hc
        rw [hx]
        exact hq p b ⟨0, by rw [List.length_cons]; lia, by rw [Nat.add_zero, Nat.mod_eq_of_lt p.isLt]⟩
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
    rwa [show i0 + (i + 1) = i0 + 1 + i by lia]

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

/-- The state block's named words while the fold runs: the saved registers and what the two entries left. -/
def BlockWords (x : CallArgs) (w : Saved) (top B : BitVec 64) : SepProp :=
  ExitCells (Wof x) w ∗ ((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗ ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 512#64) ↦₆₄ Wof x) ∗
    ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗ ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size)

/-! ## The block's words, out of the two heaps -/

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem sub_of_seven {S y : BitVec 64} (h : InRegion S 56 y) : InRegion S 8 y ∨ InRegion (S + 8#64) 8 y ∨ InRegion (S + 16#64) 8 y ∨ InRegion (S + 24#64) 8 y ∨ InRegion (S + 32#64) 8 y ∨
    InRegion (S + 40#64) 8 y ∨ InRegion (S + 48#64) 8 y := by
  unfold InRegion at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The addresses of the named words. -/
def BlockAt (S y : BitVec 64) : Prop :=
  (InRegion S 8 y ∨ InRegion (S + 8#64) 8 y ∨ InRegion (S + 16#64) 8 y ∨ InRegion (S + 24#64) 8 y ∨ InRegion (S + 32#64) 8 y ∨ InRegion (S + 40#64) 8 y ∨ InRegion (S + 48#64) 8 y) ∨
    InRegion (S + 1216#64) 8 y ∨ InRegion (S + 2144#64) 8 y ∨ InRegion (S + 4088#64) 8 y ∨ InRegion (S + 512#64) 8 y ∨ InRegion (S + 1208#64) 8 y ∨ InRegion (S + 1408#64) 8 y ∨ InRegion (S + 520#64) 8 y

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem owns_block (x : CallArgs) (w : Saved) (top B : BitVec 64) : Loose.Owns (BlockWords x w top B) (BlockAt (Wof x)) := by
  unfold BlockWords ExitCells BlockAt
  exact Loose.owns_sepConj (Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <|
      Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) (Loose.owns_word64 _ _)) <|
    Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) <|
    Loose.owns_sepConj (Loose.owns_word64 _ _) <| Loose.owns_sepConj (Loose.owns_word64 _ _) (Loose.owns_word64 _ _)

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- A stretch that zero bytes give lies among them. -/
theorem in_zeros {A p y : BitVec 64} {n : Nat} {H : SepProp} (h : ConLecheX86.Prove.F9.ClCheck.zbytes A n ⊢ memRegion p 8 ∗ H) (hn : n ≤ 2 ^ 64) (hy : InRegion p 8 y) : InRegion A n y := by
  have hz : (A ↦ₛ List.replicate n 0#8).holds (Heap.bytesK .rw A (List.replicate n 0#8)) :=
    pointsToBytes_holds.mpr ⟨by rw [List.length_replicate]; exact hn, rfl⟩
  obtain ⟨h1, h2, -, hu, hr, -⟩ := h _ hz
  have e1 := ((Loose.owns_region p 8) h1 hr).1 y
  have e2 := ((Loose.owns_bytes A (List.replicate n 0#8)) _ hz).1 y
  rw [List.length_replicate] at e2
  refine e2.mpr ?_
  rw [hu]
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (e1.mp hy)
  show (h1.phys y).or (h2.phys y) ≠ none
  rw [hc]; exact Option.some_ne_none _

/-- The return cell below the stack's top lies behind the first 2 MiB of the region. -/
theorem top_behind {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) {x : CallArgs} (hb : BootOK x) (hel : P.ElOK x) (hl : Lof x ≤ 2 ^ 64) {y : BitVec 64} (hy : InRegion (P.top x - 8#64) 8 y) :
    InRegion (Wof x + 2097152#64) (Lof x - 2097152) y :=
  in_zeros (P.hole x hb hel) (Nat.le_trans (Nat.sub_le _ _) hl) hy

/-- **The two heaps hold the whole block, as 512 words.** -/
theorem block_words {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} {hT hE : Heap} (hel : P.ElOK x)
    (hown : ∀ x', InRegion x.work x.wlen x' → Named (Wof x) (P.top x) x' ∨ ∃ b, hT.phys x' = some (.rw b)) (hb : BootOK x) (hs : SliceOk x.work x.wlen) {w : Saved}
    (hw : (BlockWords x w (P.top x) (P.B x)).holds hE) (hd : hT.Disjoint hE) :
    ∃ ws : List (BitVec 64), ws.length = 512 ∧ exactly (hT.union hE) = (Wof x ↦₆₄* ws) ∗ exactly (without (hT.union hE) (Wof x) 4096) := by
  refine exactly_words (k := 512) (by lia) fun y hy => ?_
  have hb' : (padOf x.work).toNat + 2097152 ≤ x.wlen := hb
  have hs' : x.work.toNat + x.wlen ≤ 2 ^ 64 := hs
  have hL : Lof x = x.wlen - (padOf x.work).toNat := rfl
  have hWn : (Wof x).toNat = x.work.toNat + (padOf x.work).toNat := by show (x.work + padOf x.work).toNat = _; rw [BitVec.toNat_add]; lia
  have hy' : (y - Wof x).toNat < 4096 := hy
  have hyn : y.toNat = (Wof x).toNat + (y - Wof x).toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hreg : InRegion x.work x.wlen y := by unfold InRegion; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have inE : BlockAt (Wof x) y → ∃ b, (hT.union hE).phys y = some (.rw b) := fun h => by
    obtain ⟨h1, h2, -⟩ := (owns_block x w (P.top x) (P.B x)) hE hw
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((h1 y).mp h)
    rcases c with b | b
    · refine ⟨b, ?_⟩
      show (hT.phys y).or (hE.phys y) = _
      rcases hd.1 y with e | e | ⟨b', -, e⟩
      · rw [e, Option.none_or, hc]
      · rw [e] at hc; cases hc
      · rw [e] at hc; cases hc
    · exact absurd hc (h2 y b)
  rcases hown y hreg with hn | ⟨b, hbT⟩
  · unfold Named at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h | h
    · exact inE (Or.inl (sub_of_seven h))
    · exact inE (Or.inr (Or.inl h))
    · exact inE (Or.inr (Or.inr (Or.inl h)))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact inE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · exfalso
      have := top_behind P hb hel (by lia) h
      unfold InRegion at this
      have h3 : (y - (Wof x + 2097152#64)).toNat = 2 ^ 64 + (y - Wof x).toNat - 2097152 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    · exfalso; unfold InRegion at h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exfalso; unfold InRegion at h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · refine ⟨b, ?_⟩
    show (hT.phys y).or (hE.phys y) = _
    rw [hbT]; rfl

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The two facts in front. -/
theorem pull (φ ψ : Prop) (r X E C T O R : SepProp) : r ∗ ((⌜φ⌝ ∗ (X ∗ ((E ∗ (⌜ψ⌝ ∗ C)) ∗ (T ∗ O)))) ∗ R) ⊢ ⌜φ ∧ ψ⌝ ∗ (r ∗ (E ∗ C ∗ X ∗ T ∗ O) ∗ R) := by
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ⌜φ⌝ ∗ (⌜ψ⌝ ∗ (r ∗ (E ∗ C ∗ X ∗ T ∗ O) ∗ R)))) ?_
  exact pure_elim fun h1 => pure_elim fun h2 => pure_intro ⟨h1, h2⟩

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- Named words beside an exact heap, as an exact heap of their own. -/
theorem exact_beside (A : SepProp) (hT : Heap) : exactly hT ∗ A ⊢ ∃∗ hE : Heap, ⌜A.holds hE ∧ hT.Disjoint hE⌝ ∗ (exactly hT ∗ exactly hE) := by
  rintro g ⟨a, b, hd, rfl, rfl, hb⟩
  refine ⟨b, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨hb, hd⟩, _, _, hd, rfl, rfl, rfl⟩

/-- The copy and the flag with their contents. A name of its own, so that no proof compares the two addresses by computing. -/
def AgainAt (S v : BitVec 64) (ws : List (BitVec 64)) : SepProp := ((S + 57737216#64) ↦₆₄* ws) ∗ Flag S v

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The places of the copy and of the flag, their contents named. -/
theorem again_open (S : BitVec 64) : AgainPlace S ⊢ ∃∗ y : BitVec 64 × List (BitVec 64), ⌜y.2.length = 512⌝ ∗ AgainAt S y.1 y.2 := by
  unfold AgainPlace AgainAt
  refine entails_trans (sepConj_mono_left (region_words 512 (S + 57737216#64) (by lia))) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun ws => ?_
  rw [sepConj_sepExists]
  refine sepExists_elim fun v => entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepExists_intro (P := fun y : BitVec 64 × List (BitVec 64) =>
    ⌜y.2.length = 512⌝ ∗ (((S + 57737216#64) ↦₆₄* y.2) ∗ Flag S y.1)) (v, ws))

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
set_option maxRecDepth 100000 in
/-- The words as the walk leaves them, put together as `BlockWords`. -/
theorem block_regroup (x : CallArgs) (w : Saved) (top B : BitVec 64) (r M C F T O R X : SepProp) :
    ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 48#64) ↦₆₄ w.r15) ∗ ((Wof x + 40#64) ↦₆₄ w.r14) ∗ ((Wof x + 32#64) ↦₆₄ w.r13) ∗ ((Wof x + 24#64) ↦₆₄ w.r12) ∗ ((Wof x + 16#64) ↦₆₄ w.rbp) ∗
      ((Wof x + 8#64) ↦₆₄ w.rbx) ∗ (Wof x ↦₆₄ w.ersp) ∗ r ∗ (((Wof x + 512#64) ↦₆₄ Wof x) ∗ ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗
        ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗ ((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗ M ∗ (C ∗ F) ∗ X ∗ T ∗ O) ∗ R =
      M ∗ ((X ∗ BlockWords x w top B) ∗ (C ∗ F) ∗ (T ∗ O ∗ r ∗ R)) := by
  unfold BlockWords ExitCells
  ac_rfl

/-- The saved registers of the entry's caller. -/
def savedOf (t : MachineData) : Saved :=
  ⟨t.regs.rsp.toBitVec, t.regs.rbx.toBitVec, t.regs.rbp.toBitVec, t.regs.r12.toBitVec, t.regs.r13.toBitVec, t.regs.r14.toBitVec, t.regs.r15.toBitVec⟩

end Doppio.Par.EntryR

#print axioms Doppio.Par.EntryR.open_fold
#print axioms Doppio.Par.EntryR.block_words
