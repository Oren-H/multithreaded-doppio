import ConLecheX86.F2.Again.FoldHead
import ConLecheX86.F2.Again.HeadFrame
import ConLecheX86.F2.Again.AtGoSame
import ConLecheX86.Isa.Loose

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.Isa.Loose

namespace ConLecheX86.F2.Again

/-! ## A given heap inside the exact frame -/

/-- **A given heap inside the exact frame.** -/
theorem over_frame {mg : DataMem} {A : SepProp} {D : BitVec 64 → Prop} {hR hQ : Heap} (hA : Owns A D) (h : mg ⊨ A ∗ exactly hR) (hQm : hQ.KMatches mg) (hd : ∀ x, D x → hQ.phys x = none) :
    ∃ hR' : Heap, mg ⊨ A ∗ exactly hR' ∧ (exactly hR' ⊢ exactly hQ ∗ anyHeap) ∧ ∀ x, hR.phys x ≠ none → hR'.phys x ≠ none := by
  obtain ⟨_, ⟨a, r, hdis, rfl, ha, rfl⟩, hm⟩ := h
  obtain ⟨o1, o2, o3⟩ := hA a ha
  let s : Heap := { phys := fun x => if hQ.phys x = none then r.phys x else none, mapped := fun _ => false }
  have hs : hQ.Disjoint s := ⟨fun x => by
    by_cases e : hQ.phys x = none
    · exact Or.inl e
    · exact Or.inr (Or.inl (ite_eq_right e)), fun _ => Or.inr rfl⟩
  have hsm : s.KMatches mg := fun x c hc => by
    have hc' : (if hQ.phys x = none then r.phys x else none) = some c := hc
    by_cases e : hQ.phys x = none
    · rw [ite_eq_left e] at hc'
      exact Heap.KMatches.union_right hdis hm x c hc'
    · rw [ite_eq_right e] at hc'; cases hc'
  have hphys : ∀ x, (hQ.union s).phys x = none → r.phys x = none := fun x hx => by
    have hx' : (hQ.phys x).or (if hQ.phys x = none then r.phys x else none) = none := hx
    by_cases e : hQ.phys x = none
    · rw [ite_eq_left e, e, Option.none_or] at hx'; exact hx'
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp e
      rw [hc] at hx'; cases hx'
  refine ⟨hQ.union s, ⟨_, ⟨a, hQ.union s, ⟨fun x => ?_, fun x => Or.inl (o3 x)⟩, rfl, ha, rfl⟩, Heap.KMatches.union (Heap.KMatches.union_left hm) (Heap.KMatches.union hQm hsm)⟩, ?_,
    fun x hx hn => hx (hphys x hn)⟩
  · by_cases hx : D x
    · refine Or.inr (Or.inl ?_)
      show (hQ.phys x).or (if hQ.phys x = none then r.phys x else none) = none
      rw [hd x hx, Option.none_or, ite_eq_left rfl]
      rcases hdis.1 x with e | e | ⟨b, e, -⟩
      · exact absurd e ((o1 x).mp hx)
      · exact e
      · exact absurd e (o2 x b)
    · exact Or.inl (Classical.byContradiction fun hn => hx ((o1 x).mpr hn))
  · rintro g rfl
    exact ⟨hQ, s, hs, rfl, rfl, trivial⟩

/-- The comparison with the first start needs of the frame only which addresses it has. -/
theorem Since.frame_mono {x : HeadArgs} {p : Places} {m0 mg : DataMem} {hF hF' : Heap} (h : Since x p m0 mg hF) (hs : ∀ y, hF.phys y ≠ none → hF'.phys y ≠ none) : Since x p m0 mg hF' :=
  { h with frame := fun a ha hm => (h.frame a ha hm).imp_right (hs a) }

/-! ## The first start's memory in two parts -/

/-- The words of the first fold's frame that lie in the work region. -/
def InsideCells (S top v : BitVec 64) (hE : Heap) (ws : List (BitVec 64)) : SepProp :=
  memRegion (top - 8#64) 8 ∗ (exactly hE ∗ (((S + 57737216#64) ↦₆₄* ws) ∗ Flag S v))

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The rest of it: the lent table, the read-only parts, the caller's return cell and memory. -/
def BesideCells (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra : BitVec 64) (R : SepProp) : SepProp :=
  ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ (RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ R))

/-- **The first start's memory**: the view's heap `hT`, the words in the region, and a heap `hB` for the rest that has no cell in the work region; `hR` is the caller's part of it. -/
structure Parted (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra : BitVec 64) (R : SepProp) (hT hE hF : Heap) (ws : List (BitVec 64)) (top v : BitVec 64) (m0 : DataMem) (hB hR : Heap) : Prop where
  mem : m0 ⊨ exactly hT ∗ (InsideCells (Wof x) top v hE ws ∗ exactly hB)
  holds : (BesideCells code ro k0 k1 x w ra (exactly hR)).holds hB
  own : R.holds hR
  /-- the rest has no cell in the region -/
  out : ∀ y, InRegion x.work x.wlen y → hB.phys y = none
  /-- the caller's part is in the frame, and does not have the return cell -/
  sub : ∀ m : DataMem, hF.KMatches m → hR.KMatches m
  cell : ∀ y, InRegion w.ersp 8 y → hR.phys y = none
  outR : ∀ y, InRegion x.work x.wlen y → hR.phys y = none
  ret : ∀ y, InRegion w.ersp 8 y → ¬ InRegion x.work x.wlen y
  frame : (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR)).holds hF

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- A read-write cell is in one of two disjoint heaps alone. -/
theorem rw_alone {h1 h2 : Heap} (hd : h1.Disjoint h2) {y : BitVec 64} {b : BitVec 8} (h : h1.phys y = some (.rw b)) : h2.phys y = none := by
  rcases hd.1 y with e | e | ⟨c, e, -⟩
  · rw [h] at e; cases e
  · exact e
  · rw [h] at e; cases e

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- What a satisfied assertion owns is a read-write cell. -/
theorem owned_rw {A : SepProp} {D : BitVec 64 → Prop} (hA : Owns A D) {h : Heap} (hh : A.holds h) {y : BitVec 64} (hy : D y) : ∃ b, h.phys y = some (.rw b) := by
  obtain ⟨o1, o2, -⟩ := hA h hh
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((o1 y).mp hy)
  rcases c with b | b
  · exact ⟨b, hc⟩
  · exact absurd hc (o2 y b)

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The named words' addresses, in the first fold's frame. -/
theorem owns_blockWords (x : CallArgs) (w : Saved) (top B : BitVec 64) : Owns (BlockWords x w top B) fun y => InRegion (Wof x) 56 y ∨ InRegion (Wof x + 1216#64) 8 y ∨ InRegion (Wof x + 2144#64) 8 y ∨
    InRegion (Wof x + 4088#64) 8 y ∨ InRegion (Wof x + 512#64) 8 y ∨ InRegion (Wof x + 1208#64) 8 y ∨ InRegion (Wof x + 1408#64) 8 y ∨ InRegion (Wof x + 520#64) 8 y := by
  have h7 : Owns (ExitCells (Wof x) w) (InRegion (Wof x) 56) := by
    unfold ExitCells
    refine (owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <|
      owns_sepConj (owns_word64 _ _) (owns_word64 _ _)).congr fun y => ⟨?_, fun h => sub_of_seven h⟩
    generalize Wof x = S
    unfold InRegion
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold BlockWords
  exact owns_sepConj h7 <| owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <| owns_sepConj (owns_word64 _ _) <|
    owns_sepConj (owns_word64 _ _) (owns_word64 _ _)

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The words in the region own what `Named` names. -/
theorem owns_inside {x : CallArgs} {w : Saved} {top B v : BitVec 64} {hE : Heap} {ws : List (BitVec 64)} (hw : (BlockWords x w top B).holds hE) (hl : ws.length = 512) {h : Heap}
    (hh : (InsideCells (Wof x) top v hE ws).holds h) {y : BitVec 64} (hy : Named (Wof x) top y) : ∃ b, h.phys y = some (.rw b) := by
  have ho := owns_sepConj (owns_region (top - 8#64) 8) (owns_sepConj (owns_blockWords x w top B) (owns_sepConj (owns_words64 (Wof x + 57737216#64) ws) (owns_word64 (Wof x + 57741312#64) v)))
  have hh' : (memRegion (top - 8#64) 8 ∗ (BlockWords x w top B ∗ (((Wof x + 57737216#64) ↦₆₄* ws) ∗ ((Wof x + 57741312#64) ↦₆₄ v)))).holds h :=
    (sepConj_mono_right (sepConj_mono_left (exactly_of hw)) : InsideCells (Wof x) top v hE ws ⊢ _) h hh
  refine owned_rw ho hh' ?_
  rw [hl]
  unfold Named at hy
  rcases hy with h | h | h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- Nothing in a union, nothing in its parts. -/
theorem union_none {h1 h2 : Heap} {y : BitVec 64} (h : (h1.union h2).phys y = none) : h1.phys y = none ∧ h2.phys y = none := by
  have h' : (h1.phys y).or (h2.phys y) = none := h
  exact Option.or_eq_none_iff.mp h'

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem ac_parts (T s t E c f o r q : SepProp) : (T ∗ s ∗ t) ∗ (E ∗ c ∗ f ∗ o ∗ (r ∗ q)) = (T ∗ (s ∗ (E ∗ (c ∗ f)))) ∗ (t ∗ (o ∗ (r ∗ q))) := by ac_rfl

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem frame_has {code ro : Program} {k0 k1 : Nat} {x : CallArgs} {w : Saved} {ra v : BitVec 64} {hE hR hF : Heap} {ws : List (BitVec 64)}
    (hf : (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR)).holds hF) {m : DataMem} (h : hF.KMatches m) : hR.KMatches m := by
  obtain ⟨e, r1, d1, rfl, he, c, r2, d2, rfl, hc, f, r3, d3, rfl, hfl, o, r4, d4, rfl, ho, rt, rr, d5, rfl, hrt, rfl⟩ := hf
  exact Heap.KMatches.union_right d5 (Heap.KMatches.union_right d4 (Heap.KMatches.union_right d3 (Heap.KMatches.union_right d2 (Heap.KMatches.union_right d1 h))))

/-- **The first start's memory, in its parts.** -/
theorem parted_of {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} {w : Saved} {ra v : BitVec 64} {R : SepProp} {hT hE hF : Heap} {ws : List (BitVec 64)} {m0 : DataMem}
    (hM : Marked1 P x w hT hE ws) (hf : (FirstFrame code ro k0 k1 x w ra v hE ws R).holds hF)
    (h0 : m0 ⊨ (exactly hT ∗ memRegion (P.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hF) :
    ∃ hB hR : Heap, Parted code ro k0 k1 x w ra R hT hE hF ws (P.top x) v m0 hB hR := by
  obtain ⟨e, r1, d1, rfl, he, c, r2, d2, rfl, hc, f, r3, d3, rfl, hfl, o, r4, d4, rfl, ho, rt, rr, d5, rfl, hrt, hrr⟩ := hf
  rw [show e = hE from he] at h0 d1 ⊢
  have hfr : (FirstFrame code ro k0 k1 x w ra v hE ws (exactly rr)).holds (hE.union (c.union (f.union (o.union (rt.union rr))))) :=
    ⟨hE, _, d1, rfl, rfl, c, _, d2, rfl, hc, f, _, d3, rfl, hfl, o, _, d4, rfl, ho, rt, rr, d5, rfl, hrt, rfl⟩
  have h1 : m0 ⊨ (exactly hT ∗ (InsideCells (Wof x) (P.top x) v hE ws)) ∗ BesideCells code ro k0 k1 x w ra (exactly rr) := by
    refine Satisfies.mono ?_ h0
    refine entails_trans (sepConj_mono_right (?_ : _ ⊢ exactly hE ∗ ((Wof x + 57737216#64) ↦₆₄* ws) ∗ Flag (Wof x) v ∗ RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ exactly rr))) (Entails.of_eq (ac_parts _ _ _ _ _ _ _ _ _))
    rintro g rfl
    exact ⟨hE, _, d1, rfl, rfl, c, _, d2, rfl, hc, f, _, d3, rfl, hfl, o, _, d4, rfl, ho, rt, rr, d5, rfl, hrt, rfl⟩
  obtain ⟨hB, hB1, -, hm⟩ : ∃ hB : Heap, (BesideCells code ro k0 k1 x w ra (exactly rr)).holds hB ∧ hB.KMatches m0 ∧ m0 ⊨ (exactly hT ∗ (InsideCells (Wof x) (P.top x) v hE ws)) ∗ exactly hB := by
    obtain ⟨_, ⟨g1, g2, hd, rfl, ha, hb⟩, hm⟩ := h1
    exact ⟨g2, hb, Heap.KMatches.union_right hd hm, _, ⟨g1, g2, hd, rfl, ha, rfl⟩, hm⟩
  have hret : ∀ y, InRegion w.ersp 8 y → rr.phys y = none := fun y hy => by
    obtain ⟨b, hb⟩ := owned_rw (owns_word64 w.ersp ra) hrt hy
    exact rw_alone d5 hb
  have hout : ∀ y, InRegion x.work x.wlen y → hB.phys y = none := fun y hy => by
    obtain ⟨_, ⟨_, _, hd, rfl, ⟨_, i, hd', rfl, rfl, hi⟩, rfl⟩, -⟩ := hm
    obtain ⟨hTB, hIB⟩ := (Heap.disjoint_union_left hd').mp hd
    rcases hM.whole.own y hy with hn | ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := owns_inside hM.words hM.len hi hn
      exact rw_alone hIB hb
    · exact rw_alone hTB hb
  have hin : ∀ y, hB.phys y = none → rt.phys y = none ∧ rr.phys y = none := fun y hy => by
    obtain ⟨t, _, -, rfl, -, o', _, -, rfl, -, rt', _, -, rfl, hrt', rfl⟩ := hB1
    have e := (union_none (union_none (union_none hy).2).2)
    refine ⟨?_, e.2⟩
    have h3 : ¬ InRegion w.ersp 8 y := fun h => ((owns_word64 w.ersp ra) rt' hrt').1 y |>.mp h e.1
    exact Classical.byContradiction fun hn => h3 (((owns_word64 w.ersp ra) rt hrt).1 y |>.mpr hn)
  refine ⟨hB, rr, Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _)) hm, hB1, hrr, hout, fun m h => ?_, hret, fun y hy => (hin y (hout y hy)).2, fun y hy hr => ?_, hfr⟩
  · exact Heap.KMatches.union_right d5 (Heap.KMatches.union_right d4 (Heap.KMatches.union_right d3 (Heap.KMatches.union_right d2 (Heap.KMatches.union_right d1 h))))
  · exact (((owns_word64 w.ersp ra) rt hrt).1 y |>.mp hy) (hin y (hout y hr)).1

end ConLecheX86.F2.Again
