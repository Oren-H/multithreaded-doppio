import DoppioParAsm.OpenLight
import DoppioParAsm.CutClaim
import DoppioParAsm.AreasApart
import ConLecheX86.F2.Prove.F9.ClCheck

/-!
# The two numbers that `rg_cl_fold` writes

The release's `cl_fold` finds the front's view in one heap `hT` (`Whole`) and leaves it as it is. `rg_cl_fold` writes two of its
words: the number of records at 1200, which belongs to the view, and the word at 2560, which no part of the view names. This
file says what the heap is afterwards (`Lowered`): it holds the view of the first `n` records and `lo` at 2560, and it covers the
work region as before.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck (gapOffs)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Walk.Support (Supp)
open ConLecheX86.Isa
open ConLecheX86.Isa.Loose (Owns)

namespace Doppio.Par.EntryR

/-- **2560 is one of the gaps** of the state block: a word that is zero at the call and that the entry's layout does not write. -/
theorem lo_gap : 2560 ∈ gapOffs := by decide +kernel

/-! ## A word as a heap -/

theorem word_exact {a v : BitVec 64} {h : Heap} (hh : (a ↦₆₄ v).holds h) : exactly h = (a ↦₆₄ v) := by
  have e : (a ↦₆₄ v) = (a ↦₆₄* [v]) := by rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  refine SepProp.Entails.antisymm (exactly_of hh) (fun g hg => ?_)
  rw [e, pointsToWords64_eq_pointsToBytes] at hh hg
  exact (pointsToBytes_holds.mp hg).2.trans (pointsToBytes_holds.mp hh).2.symm

/-- The place of the two words. -/
def TwoAt (S x : BitVec 64) : Prop := InRegion (S + 1200#64) 8 x ∨ InRegion (S + 2560#64) 8 x

/-- The two words: `m` records, and `v` at 2560. -/
def Two (S m v : BitVec 64) : SepProp := ((S + 1200#64) ↦₆₄ m) ∗ ((S + 2560#64) ↦₆₄ v)

theorem owns_two (S m v : BitVec 64) : Owns (Two S m v) (TwoAt S) := Loose.owns_sepConj (Loose.owns_word64 _ _) (Loose.owns_word64 _ _)

theorem two_exact {S m v : BitVec 64} {h : Heap} (hh : (Two S m v).holds h) : exactly h = Two S m v := by
  obtain ⟨h1, h2, hd, rfl, a, b⟩ := hh
  rw [exactly_union hd, word_exact a, word_exact b, Two]

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}

/-- **The front's view leaves the word at 2560 alone**: it has no read-write cell there. (Its read-only cells, the pin data and
two tables of the text, may lie anywhere as far as the view says.) A hypothesis of the entry's theorem, which holds at
every parts that read as the release's: `loFree_of` in `Release/ViewFree.lean`. -/
def LoFree (P : PartsF2 code ro k0 k1) (x : CallArgs) : Prop :=
  Supp (fun y c => InRegion (Wof x + 2560#64) 8 y → ∃ b, c = .ro b) (View P x)

/-- The view without the number of records, at the ghost `q`; `os` are the order's numbers. -/
def Rest (P : PartsF2 code ro k0 k1) (x : CallArgs) (q : FrontGhost (P.M x).I) (os : List (BitVec 32)) : SepProp :=
  ((Cells (P.M x).I (Wof x) (P.B x) q.d q.σ0 q.g0 ∗ (((Wof x + 1192#64) ↦₆₄ q.ob) ∗ (q.ob ↦₃₂* os))) ∗
    memRegion (P.lo x) ((P.top x - 8#64).toNat - (P.lo x).toNat)) ∗ P.TierIn x

/-- What the view says of its ghost. -/
def Pure (P : PartsF2 code ro k0 k1) (x : CallArgs) (q : FrontGhost (P.M x).I) : Prop :=
  ((P.M x).I.P.front x.b x.pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV (P.M x).I q.d q.os q.rs q.σ0 ∧
    (∀ r ∈ q.rs, (P.M x).I.Live q.σ0 q.g0 r) ∧ (P.M x).I.LoOK q.g0 (P.lo x) ∧ AccD (P.M x).I (Wof x) (P.B x) q.d ∧ RdOK q.ob (4 * q.os.length)) ∧ P.Q x q

theorem view_eq (P : PartsF2 code ro k0 k1) (x : CallArgs) :
    View P x = ∃∗ q : FrontGhost (P.M x).I, ⌜Pure P x q⌝ ∗ (((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 q.os.length) ∗ Rest P x q q.os) := by
  unfold View ConLecheX86.F2.Entries.FrontOutRQ ConLecheX86.F2.Compose.HostT2.FrontAtQ
  rw [sepExists_sepConj]
  refine congrArg SepProp.sepExists (funext fun q => ?_)
  unfold OrderCells Rest Pure
  ac_rfl

/-- **The heap behind the two writes.** -/
structure Lowered (P : PartsF2 code ro k0 k1) (x : CallArgs) (lo : BitVec 64) (n : Nat) (hT : Heap) : Prop where
  el : P.ElOK x
  view : exactly hT ⊢ CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (CntCell (Wof x) lo ∗ anyHeap))
  own : ∀ y, InRegion x.work x.wlen y → Named (Wof x) (P.top x) y ∨ ∃ b, hT.phys y = some (.rw b)
  /-- the same heap with the front's own number `m` at 1200: there it is what the release's `cl_fold` carries -/
  full : ∃ (hF hR : Heap) (m : Nat), Whole P x hF ∧ m < 2 ^ 32 ∧ exactly hF = Two (Wof x) (BitVec.ofNat 64 m) lo ∗ exactly hR ∧
    exactly hT = Two (Wof x) (BitVec.ofNat 64 (min n m)) lo ∗ exactly hR

/-- **The heap `hT` with its two words beside the rest `hR`**: `m` records, and `v` at 2560. -/
structure Counts (P : PartsF2 code ro k0 k1) (x : CallArgs) (hT hR : Heap) (m : Nat) (v : BitVec 64) : Prop where
  split : exactly hT = Two (Wof x) (BitVec.ofNat 64 m) v ∗ exactly hR
  small : m < 2 ^ 32
  low : ∀ lo hi : BitVec 64, Two (Wof x) (BitVec.ofNat 64 (min hi.toNat m)) lo ∗ exactly hR ⊢ ∃∗ hT' : Heap, ⌜Lowered P x lo hi.toNat hT'⌝ ∗ exactly hT'

/-- The cut view at the ghost of the whole one. -/
theorem rest_low (P : PartsF2 code ro k0 k1) (x : CallArgs) {q : FrontGhost (P.M x).I} (hq : Pure P x q) (n : Nat) :
    ((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 (min n q.os.length)) ∗ Rest P x q q.os ⊢
      CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ anyHeap) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hQ⟩ := hq
  have e : (q.ob ↦₃₂* q.os) ⊢ (q.ob ↦₃₂* q.os.take n) ∗ anyHeap := by
    have := WordList.words32_append q.ob (q.os.take n) (q.os.drop n)
    rw [List.take_append_drop] at this
    exact entails_trans (show (q.ob ↦₃₂* q.os) ⊢ _ from Entails.of_eq this) (sepConj_mono_right (entails_anyHeap _))
  unfold Rest
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right e))))) ?_
  unfold CutView ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE
  rw [sepExists_sepConj]
  refine entails_trans ?_ (sepExists_intro (⟨q.σ0, q.g0, q.rs.take n, q.d, q.ob, q.os.take n⟩ : FrontGhost (cutI (P.M x).I n)))
  dsimp only
  refine entails_trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
  rw [pure_sepConj]
  intro h hh
  refine ⟨⟨⟨cut_front h1, h2, Nat.lt_of_le_of_lt (List.length_take_le' _ _) h3, recsV_take h4 n, fun r hr => h5 r (List.mem_of_mem_take hr), h6, h7, ?_⟩,
    P.Q_E x q hQ, q, rfl, h1, h2, h3, h4, h5, h7, h8⟩, ?_⟩
  · refine h8.within ?_
    rw [BitVec.sub_self, BitVec.toNat_zero, List.length_take]; lia
  · unfold OrderCells
    rw [List.length_take]
    exact Entails.of_eq (by
      show _ = ((Cells (P.M x).I (Wof x) (P.B x) q.d q.σ0 q.g0 ∗ _) ∗ _) ∗ _
      ac_rfl) h hh

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- Another heap at the same addresses stands beside the same rest. -/
theorem disj_swap {A A' : SepProp} {D : BitVec 64 → Prop} (hA : Owns A D) (hA' : Owns A' D) {h1 h1' h2 : Heap} (hd : h1.Disjoint h2) (a : A.holds h1) (a' : A'.holds h1') :
    h1'.Disjoint h2 := by
  obtain ⟨o1, r1, -⟩ := hA h1 a
  obtain ⟨o2, -, m2⟩ := hA' h1' a'
  refine ⟨fun y => ?_, fun y => Or.inl (m2 y)⟩
  by_cases hy : h1'.phys y = none
  · exact Or.inl hy
  · rcases hd.1 y with e | e | ⟨b, e, -⟩
    · exact absurd e ((o1 y).mp ((o2 y).mpr hy))
    · exact Or.inr (Or.inl e)
    · exact absurd e (r1 y b)

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- An assertion that a heap satisfies in read-write cells which another heap has too, the other satisfies as well. -/
theorem sub_heap {A : SepProp} {h1 h : Heap} (ha : A.holds h1) (hm : ∀ y, h1.mapped y = false) (hs : ∀ y c, h1.phys y = some c → (∃ b, c = .rw b) ∧ h.phys y = some c) :
    exactly h ⊢ A ∗ anyHeap := by
  intro g hg
  rw [show g = h from hg]
  refine ⟨h1, ⟨fun y => if h1.phys y = none then h.phys y else none, h.mapped⟩, ⟨fun y => ?_, fun y => Or.inl (hm y)⟩, ?_, ha, trivial⟩
  · dsimp only
    split
    · exact Or.inl (by assumption)
    · exact Or.inr (Or.inl rfl)
  · refine Heap.ext (funext fun y => ?_) (funext fun y => ?_)
    · show h.phys y = (h1.phys y).or (if h1.phys y = none then h.phys y else none)
      cases e : h1.phys y with
      | none => simp
      | some c => simp only [Option.some_or]; exact (hs y c e).2
    · show h.mapped y = (h1.mapped y || h.mapped y)
      rw [hm y, Bool.false_or]

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The two words lie below 2568. -/
theorem two_below {S y : BitVec 64} (h : TwoAt S y) : (y - S).toNat < 2568 := by
  unfold TwoAt InRegion at h
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **The two words, taken out of the heap.** -/
theorem counts_open {P : PartsF2 code ro k0 k1} {x : CallArgs} {hT : Heap} (hW : Whole P x hT) (hF : LoFree P x)
    (hin : ∀ y, InRegion (Wof x + 2560#64) 8 y → InRegion x.work x.wlen y ∧ ¬ Named (Wof x) (P.top x) y) :
    ∃ (hR : Heap) (m : Nat) (v : BitVec 64), Counts P x hT hR m v := by
  obtain ⟨hV, hA, hd, rfl, hv, -⟩ := hW.view hT rfl
  -- the word at 2560 stands in the part beside the view
  have hc : ∀ y, InRegion (Wof x + 2560#64) (8 * 1) y → ∃ b, hA.phys y = some (.rw b) := fun y hy => by
    obtain ⟨h1, h2⟩ := hin y hy
    obtain ⟨b, hb⟩ := (hW.own y h1).resolve_left h2
    refine ⟨b, ?_⟩
    have e : (hV.phys y).or (hA.phys y) = some (.rw b) := hb
    have hn : hV.phys y = none := by
      cases e' : hV.phys y with
      | none => rfl
      | some c =>
        obtain ⟨b', rfl⟩ := (hF hV hv).1 y c e' hy
        rw [e'] at e
        cases e
    rwa [hn, Option.none_or] at e
  obtain ⟨ws, hl, he⟩ := exactly_words (k := 1) (by decide) hc
  obtain ⟨v, rfl⟩ : ∃ v, ws = [v] := by
    match ws, hl with
    | [v], _ => exact ⟨v, rfl⟩
  rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp] at he
  rw [view_eq] at hv
  obtain ⟨q, hv⟩ := hv
  dsimp only at hv
  rw [pure_sepConj] at hv
  obtain ⟨hq, hc, hr, hd1, rfl, h1, h2⟩ := hv
  have hs : exactly ((hc.union hr).union hA) = Two (Wof x) (BitVec.ofNat 64 q.os.length) v ∗ (exactly hr ∗ exactly (without hA (Wof x + 2560#64) (8 * 1))) := by
    rw [exactly_union hd, exactly_union hd1, he, word_exact h1, Two]
    ac_rfl
  obtain ⟨g1, g2, hd2, hu, k1, k2⟩ : (Two (Wof x) (BitVec.ofNat 64 q.os.length) v ∗ (exactly hr ∗ exactly (without hA (Wof x + 2560#64) (8 * 1)))).holds ((hc.union hr).union hA) := by
    rw [← hs]; exact rfl
  have hR : exactly g2 = exactly hr ∗ exactly (without hA (Wof x + 2560#64) (8 * 1)) := by
    obtain ⟨a1, a2, ad, rfl, rfl, rfl⟩ := k2
    exact exactly_union ad
  refine ⟨g2, q.os.length, v, ⟨by rw [hs, hR], hq.1.2.2.1, fun lo hi => ?_⟩⟩
  rintro g ⟨c, r, hd3, rfl, hc3, rfl⟩
  refine ⟨c.union r, ?_⟩
  dsimp only
  rw [pure_sepConj]
  have hfull : ∃ (hF hR : Heap) (m : Nat), Whole P x hF ∧ m < 2 ^ 32 ∧ exactly hF = Two (Wof x) (BitVec.ofNat 64 m) lo ∗ exactly hR ∧
      exactly (c.union r) = Two (Wof x) (BitVec.ofNat 64 (min hi.toNat m)) lo ∗ exactly hR := by
    obtain ⟨p1, p2, pd, rfl, a1, a2⟩ := k1
    obtain ⟨c1, c2, cd, rfl, b1, b2⟩ := hc3
    have h12 : p1.Disjoint c2 := disj_swap (Loose.owns_word64 _ _) (Loose.owns_word64 _ _) cd b1 a1
    have hF : (Two (Wof x) (BitVec.ofNat 64 q.os.length) lo).holds (p1.union c2) := ⟨p1, c2, h12, rfl, a1, b2⟩
    have hdF : (p1.union c2).Disjoint r := disj_swap (owns_two _ _ _) (owns_two _ _ _) hd3 ⟨c1, c2, cd, rfl, b1, b2⟩ hF
    have o1 := owns_two (Wof x) _ _ _ (⟨p1, p2, pd, rfl, a1, a2⟩ : (Two (Wof x) (BitVec.ofNat 64 q.os.length) v).holds _)
    have o2 := owns_two (Wof x) _ _ _ hF
    refine ⟨(p1.union c2).union r, r, q.os.length, ⟨hW.el, ?_, ?_, fun y hy => ?_, fun y z hz => ?_, hW.inside⟩, hq.1.2.2.1, by rw [exactly_union hdF, two_exact hF],
      by rw [exactly_union hd3, two_exact ⟨c1, c2, cd, rfl, b1, b2⟩]⟩
    · rw [exactly_union hdF, two_exact hF, hR]
      refine entails_trans (sepConj_mono_right (sepConj_mono (exactly_of h2) (entails_anyHeap _))) ?_
      unfold Two
      refine entails_trans (Entails.of_eq (by ac_rfl : _ = (((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 q.os.length) ∗ Rest P x q q.os) ∗ (((Wof x + 2560#64) ↦₆₄ lo) ∗ anyHeap))) ?_
      refine sepConj_mono ?_ (entails_anyHeap _)
      rw [view_eq]
      exact fun z hz => ⟨q, by dsimp only; rw [pure_sepConj]; exact ⟨hq, hz⟩⟩
    · obtain ⟨hz, ho, hdz, hzo, az, -⟩ := hW.areas _ rfl
      obtain ⟨s1, s2⟩ := areas_supp x hz az
      refine sub_heap az s2 fun y z hy => ?_
      obtain ⟨hb, hlow⟩ := s1 y z hy
      refine ⟨hb, ?_⟩
      have ht : ¬ TwoAt (Wof x) y := fun h => by have := two_below h; lia
      have n1 : (p1.union p2).phys y = none := Classical.byContradiction fun h => ht ((o1.1 y).mpr h)
      have n2 : (p1.union c2).phys y = none := Classical.byContradiction fun h => ht ((o2.1 y).mpr h)
      have e : ((hc.union hr).union hA).phys y = some z := by rw [hzo]; show (hz.phys y).or _ = _; rw [hy]; rfl
      rw [hu] at e
      have e' : ((p1.union p2).phys y).or (r.phys y) = some z := e
      rw [n1, Option.none_or] at e'
      show ((p1.union c2).phys y).or (r.phys y) = some z
      rw [n2, Option.none_or]; exact e'
    · refine (hW.own y hy).imp_right fun ⟨b, hb⟩ => ?_
      rw [hu] at hb
      have hb' : ((p1.union p2).phys y).or (r.phys y) = some (.rw b) := hb
      show ∃ b, ((p1.union c2).phys y).or (r.phys y) = some (.rw b)
      by_cases ht : TwoAt (Wof x) y
      · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp ((o2.1 y).mp ht)
        cases z with
        | rw b' => exact ⟨b', by rw [hz]; rfl⟩
        | ro b' => exact absurd hz (o2.2.1 y b')
      · have n1 : (p1.union p2).phys y = none := Classical.byContradiction fun h => ht ((o1.1 y).mpr h)
        have n2 : (p1.union c2).phys y = none := Classical.byContradiction fun h => ht ((o2.1 y).mpr h)
        rw [n1, Option.none_or] at hb'
        exact ⟨b, by rw [n2, Option.none_or]; exact hb'⟩
    · have hz' : ((p1.union c2).phys y).or (r.phys y) = some z := hz
      by_cases ht : TwoAt (Wof x) y
      · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ((o1.1 y).mp ht)
        have hold := hW.reg y w (by rw [hu]; show ((p1.union p2).phys y).or _ = _; rw [hw]; rfl)
        obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp ((o2.1 y).mp ht)
        rw [hw'] at hz'
        obtain rfl : w' = z := Option.some.inj hz'
        cases w with
        | ro b => exact absurd hw (o1.2.1 y b)
        | rw b => cases w' with
          | ro b' => exact absurd hw' (o2.2.1 y b')
          | rw b' => exact hold
      · have n1 : (p1.union p2).phys y = none := Classical.byContradiction fun h => ht ((o1.1 y).mpr h)
        have n2 : (p1.union c2).phys y = none := Classical.byContradiction fun h => ht ((o2.1 y).mpr h)
        rw [n2, Option.none_or] at hz'
        exact hW.reg y z (by rw [hu]; show ((p1.union p2).phys y).or _ = _; rw [n1, Option.none_or]; exact hz')
  refine ⟨⟨hW.el, ?_, fun y hy => ?_, hfull⟩, rfl⟩
  · rw [exactly_union hd3, two_exact hc3, hR]
    refine entails_trans (sepConj_mono_right (sepConj_mono (exactly_of h2) (entails_anyHeap _))) ?_
    unfold Two CntCell
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = (((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 (min hi.toNat q.os.length)) ∗ Rest P x q q.os) ∗ (((Wof x + 2560#64) ↦₆₄ lo) ∗ anyHeap))) ?_
    refine entails_trans (sepConj_mono_left (rest_low P x hq hi.toNat)) ?_
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = CutView (P.M x).I (P.E x) hi.toNat x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (((Wof x + 2560#64) ↦₆₄ lo) ∗ (anyHeap ∗ anyHeap))))) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _)))
  · refine (hW.own y hy).imp_right fun ⟨b, hb⟩ => ?_
    have o1 := owns_two (Wof x) _ _ g1 k1
    have o2 := owns_two (Wof x) _ _ c hc3
    rw [hu] at hb
    have hb' : (g1.phys y).or (r.phys y) = some (.rw b) := hb
    show ∃ b, (c.phys y).or (r.phys y) = some (.rw b)
    by_cases ht : TwoAt (Wof x) y
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp ((o2.1 y).mp ht)
      cases z with
      | rw b' => exact ⟨b', by rw [hz]; rfl⟩
      | ro b' => exact absurd hz (o2.2.1 y b')
    · have n1 : g1.phys y = none := Classical.byContradiction fun h => ht ((o1.1 y).mpr h)
      have n2 : c.phys y = none := Classical.byContradiction fun h => ht ((o2.1 y).mpr h)
      rw [n1, Option.none_or] at hb'
      exact ⟨b, by rw [n2, Option.none_or]; exact hb'⟩

end Doppio.Par.EntryR

#print axioms Doppio.Par.EntryR.lo_gap
#print axioms Doppio.Par.EntryR.counts_open
