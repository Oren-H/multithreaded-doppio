import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.GenView

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- The children whose bits 11 to 15 `FvrW` reads, each with the property `P`. -/
def FvrKids (P : Nat → Prop) : Node → Prop
  | .e (.app f a) => P f ∧ P a
  | .e (.lam t b) => P t ∧ P b
  | .e (.forallE t b) => P t ∧ P b
  | .e (.letE t v b) => P t ∧ P v ∧ P b
  | .e (.proj _ _ e) => P e
  | _ => True

theorem FvrKids.mono {P Q : Nat → Prop} (hPQ : ∀ c, P c → Q c) {v : Node} (h : FvrKids P v) :
    FvrKids Q v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals simp only [FvrKids] at h ⊢
  all_goals first
    | trivial
    | exact ⟨hPQ _ h.1, hPQ _ h.2⟩
    | exact ⟨hPQ _ h.1, hPQ _ h.2.1, hPQ _ h.2.2⟩
    | exact hPQ _ h

theorem FvrKids.of_forall {P : Nat → Prop} (hP : ∀ c, P c) {v : Node} : FvrKids P v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals simp only [FvrKids]
  all_goals first
    | trivial
    | exact ⟨hP _, hP _⟩
    | exact ⟨hP _, hP _, hP _⟩
    | exact hP _

/-- Bits 11 to 15 of the header unit of node `j`, as one number. -/
def top5 (us : List (BitVec 32)) (j : Nat) : Nat := fld (hdrAt us j) 11 5

theorem top5_of_getD {us us' : List (BitVec 32)} {j : Nat} (h : us'.getD j 0 = us.getD j 0) : top5 us' j = top5 us j := by
  unfold top5 hdrAt; rw [h]

/-- Bit 11 is the lowest of the five. -/
theorem fld11_of_5 (w : BitVec 64) : fld w 11 1 = fld w 11 5 % 2 := by unfold fld; omega

/-- The height class is the upper four of the five. -/
theorem fld12_of_5 (w : BitVec 64) : fld w 12 4 = fld w 11 5 / 2 := by unfold fld; omega

theorem bit11_of_top5 {us us' : List (BitVec 32)} {j j' : Nat} (h : top5 us' j' = top5 us j) : bit11 us' j' = bit11 us j := by
  unfold bit11; rw [fld11_of_5, fld11_of_5]; unfold top5 at h; rw [h]

theorem cls_of_top5 {us us' : List (BitVec 32)} {j j' : Nat} (h : top5 us' j' = top5 us j) : cls us' j' = cls us j := by
  unfold cls; rw [fld12_of_5, fld12_of_5]; unfold top5 at h; rw [h]

theorem top5_of {us us' : List (BitVec 32)} {j j' : Nat} (hb : bit11 us' j' = bit11 us j) (hc : cls us' j' = cls us j) : top5 us' j' = top5 us j := by
  unfold bit11 at hb; unfold cls at hc; unfold top5
  rw [fld12_of_5, fld12_of_5] at hc
  rw [fld11_of_5, fld11_of_5, decide_eq_decide] at hb
  omega

/-- **`Bit11W` reads bit 11 of the word and of the children only.** -/
theorem Bit11W.congr {w w' : BitVec 64} {us us' : List (BitVec 32)} {v : Node}
    (hw : decide (fld w' 11 1 = 1) = decide (fld w 11 1 = 1))
    (hk : FvrKids (fun c => bit11 us' c = bit11 us c) v) (h : Bit11W w us v) : Bit11W w' us' v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals simp only [Bit11W, FvrKids] at h hk ⊢
  all_goals first
    | trivial
    | (rw [hw]; exact h)
    | (rw [hw, hk.1, hk.2]; exact h)
    | (rw [hw, hk.1, hk.2.1, hk.2.2]; exact h)
    | (rw [hw, hk]; exact h)

/-- **`ClsW` reads the class of the word and of the children only.** -/
theorem ClsW.congr {w w' : BitVec 64} {us us' : List (BitVec 32)} {v : Node} (hw : fld w' 12 4 = fld w 12 4)
    (hk : FvrKids (fun c => cls us' c = cls us c) v) (h : ClsW w us v) : ClsW w' us' v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals simp only [ClsW, FvrKids] at h hk ⊢
  all_goals first
    | trivial
    | (rw [hw]; exact h)
    | (rw [hw, hk.1, hk.2]; exact h)
    | (rw [hw, hk.1, hk.2.1, hk.2.2]; exact h)
    | (rw [hw, hk]; exact h)

/-- **`FvrW` reads bits 11 to 15 of the word and of the children only.** -/
theorem FvrW.congr {w w' : BitVec 64} {us us' : List (BitVec 32)} {v : Node} (hw : fld w' 11 5 = fld w 11 5)
    (hk : FvrKids (fun c => top5 us' c = top5 us c) v) (h : FvrW w us v) : FvrW w' us' v :=
  .of (h.bit.congr (by rw [fld11_of_5, fld11_of_5, hw]) (hk.mono fun _ => bit11_of_top5))
    (h.cls.congr (by rw [fld12_of_5, fld12_of_5, hw]) (hk.mono fun _ => cls_of_top5))

/-- The clause carries over to a word with the same bits 11 to 15. -/
theorem FvrW.of_word {w w' : BitVec 64} {us : List (BitVec 32)} {v : Node} (hw : fld w' 11 5 = fld w 11 5) (h : FvrW w us v) : FvrW w' us v :=
  FvrW.congr hw (FvrKids.of_forall fun _ => rfl) h

/-- A word below `2^32` + bits from 12 on with bit 11 clear: the clause `false`. -/
theorem decide_fld11_false {w : BitVec 64} (h : w.toNat / 2048 % 2 = 0) : decide (fld w 11 1 = 1) = false := by
  rw [decide_eq_false_iff_not]
  unfold fld
  simp only [Nat.reducePow]
  omega

/-- The children `KidsOK` admits decode. -/
theorem fvrKids_of_kidsOK {st : Store} {v : Node} (hk : st.KidsOK v) :
    FvrKids (fun c => (st.decodeE c).isSome) v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals simp only [FvrKids, Store.KidsOK] at hk ⊢
  all_goals first
    | trivial
    | exact hk
    | exact ⟨hk.1, hk.2⟩
    | exact ⟨hk.1, hk.2.1, hk.2.2⟩
    | exact hk.2

/-- A child that decodes is a node, below the top. -/
theorem lt_top_of_decodeE {st : Store} (hwf : st.WF) {c : Handle} (hc : (st.decodeE c).isSome) :
    ∃ ent, st.nodes[c]? = some ent ∧ c < st.top := by
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.isSome_nodes_of_decodeE hc)
  exact ⟨ent, he, hwf.lt_top he⟩

/-- **The children of a node of a `WF` store decode and lie below it.** -/
theorem fvrKids_of_node {st : Store} (hwf : st.WF) {h : Handle} {ent : Entry} (hent : st.nodes[h]? = some ent) :
    FvrKids (fun c => c < h ∧ (st.decodeE c).isSome) ent.node := by
  have hn : st.node? h = some ent.node := by unfold Store.node?; rw [hent]; rfl
  have hlt := hwf.kids_lt hn
  have hd := hwf.decodes h ent hent
  rcases hv : ent.node with (w|w|us|w|x)
  · rw [hv] at hn hlt hd
    have hview : st.viewE? h = some w := ConLecheX86.Link.viewE_of_node hn
    simp only [Store.Decodes] at hd
    rw [ConLecheX86.Link.decodeE_of_view hwf hview] at hd
    cases w
    all_goals simp only [FvrKids]
    all_goals simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hlt
    all_goals simp only [ConLecheX86.Link.opt2_isSome, ConLecheX86.Link.opt3_isSome, Bool.and_eq_true] at hd
    all_goals first
      | trivial
      | exact ⟨⟨hlt.1, hd.1⟩, ⟨hlt.2, hd.2⟩⟩
      | exact ⟨⟨hlt.1, hd.1.1⟩, ⟨hlt.2.1, hd.1.2⟩, ⟨hlt.2.2, hd.2⟩⟩
      | exact ⟨hlt.2, hd.2⟩
  all_goals simp only [FvrKids]

/-- **The clause of every node carries over** when the units agree in bits 11 to 15 at every node handle (every child of a
node is a node). -/
theorem fvr_frame_bit {st : Store} (hwf : st.WF) {us us' : List (BitVec 32)}
    (hb : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → top5 us' g = top5 us g)
    {h : Handle} {ent : Entry} (hent : st.nodes[h]? = some ent) (hF : FvrW (hdrAt us h) us ent.node) :
    FvrW (hdrAt us' h) us' ent.node := by
  refine FvrW.congr (hb h ent hent) ((fvrKids_of_node hwf hent).mono fun c hc => ?_) hF
  obtain ⟨ec, hec, -⟩ := lt_top_of_decodeE hwf hc.2
  exact hb c ec hec

/-- **The clause of every node carries over** when the units are equal at every node handle. -/
theorem fvr_frame {st : Store} (hwf : st.WF) {us us' : List (BitVec 32)}
    (hb : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → us'.getD g 0 = us.getD g 0)
    {h : Handle} {ent : Entry} (hent : st.nodes[h]? = some ent) (hF : FvrW (hdrAt us h) us ent.node) :
    FvrW (hdrAt us' h) us' ent.node :=
  fvr_frame_bit hwf (fun g e he => top5_of_getD (hb g e he)) hent hF

/-- The clause of every node of the arena carries over when the units below the top are unchanged. -/
theorem ArenaOK2.fvr_old {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us)
    (hold : ∀ m, m < st.top → us'.getD m 0 = us.getD m 0) {h : Handle} {ent : Entry}
    (hent : st.nodes[h]? = some ent) : FvrW (hdrAt us' h) us' ent.node :=
  fvr_frame hwf (fun g _ he => hold g (hwf.lt_top he)) hent (har.fvr h ent hent)

theorem FvrW.of_kidsOK {st : Store} (hwf : st.WF) {v : Node} (hk : st.KidsOK v) {us us' : List (BitVec 32)}
    (hold : ∀ m, m < st.top → us'.getD m 0 = us.getD m 0) {w w' : BitVec 64}
    (hw : fld w' 11 5 = fld w 11 5) (h : FvrW w us v) : FvrW w' us' v := by
  refine FvrW.congr hw ((fvrKids_of_kidsOK hk).mono fun c hc => ?_) h
  obtain ⟨-, -, hlt⟩ := lt_top_of_decodeE hwf hc
  exact top5_of_getD (hold c hlt)

/-- A natural literal's clause is its F_BIGNAT fact (`NatBitOK`) and its class, 1. -/
theorem FvrW.of_natBit {w : BitVec 64} {us : List (BitVec 32)} {n : Nat} (h : NatBitOK w (.e (.natLit n))) (hc : fld w 12 4 = 1) :
    FvrW w us (.e (.natLit n)) := by
  refine ⟨?_, hc⟩
  simp only [Bit11W]
  simp only [NatBitOK] at h
  exact decide_eq_decide.mpr (Eq.to_iff h)

/-- The children of a variable-size chunk node (a level list, a string, a big literal): none that `FvrW` reads. -/
theorem fvrKids_of_genVar {P : Nat → Prop} {v : Node} (hv : genVar v = true) : FvrKids P v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals first
    | (simp [genVar] at hv; done)
    | (simp only [FvrKids])

/-- The clause of a variable-size chunk node is its F_BIGNAT fact (`NatBitOK`) and, for a literal, its class, 1. -/
theorem FvrW.of_genVar {w : BitVec 64} {us : List (BitVec 32)} {v : Node} (hv : genVar v = true)
    (h : NatBitOK w v) (hc : ∀ n, v = .e (.natLit n) → fld w 12 4 = 1) : FvrW w us v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals first
    | (simp [genVar] at hv; done)
    | exact FvrW.of_natBit h (hc _ rfl)
    | (simp only [FvrW])

/-- Clearing bit 10 (F_RES's mark) keeps bits 11 to 15. -/
theorem fld5_and_not1024 (w : BitVec 64) : fld (w &&& ~~~1024#64) 11 5 = fld w 11 5 := by
  unfold fld
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 5
  · have h : (w &&& ~~~1024#64).toNat.testBit (i + 11) = w.toNat.testBit (i + 11) := by
      show (w &&& ~~~1024#64).getLsbD (i + 11) = w.getLsbD (i + 11)
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
      have : (1024#64).getLsbD (i + 11) = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [this, decide_eq_true (by omega : i + 11 < 64)]
      simp
    rw [h]
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- **Two clauses of one expression node** with children that agree in bit 11 give the same bit 11 of the words. -/
theorem Bit11W.bit_eq {w w' : BitVec 64} {us us' : List (BitVec 32)} {e : NodeE}
    (h : Bit11W w us (.e e)) (h' : Bit11W w' us' (.e e)) (hk : FvrKids (fun c => bit11 us' c = bit11 us c) (.e e)) :
    decide (fld w' 11 1 = 1) = decide (fld w 11 1 = 1) := by
  cases e
  all_goals simp only [Bit11W, FvrKids] at h h' hk
  all_goals first
    | (rw [h', h, hk.1, hk.2.1, hk.2.2])
    | (rw [h', h, hk.1, hk.2])
    | (rw [h', h, hk])
    | (rw [h', h])

/-- Two clauses of one expression node with children of the same class give the same class of the words. -/
theorem ClsW.cls_eq {w w' : BitVec 64} {us us' : List (BitVec 32)} {e : NodeE}
    (h : ClsW w us (.e e)) (h' : ClsW w' us' (.e e)) (hk : FvrKids (fun c => cls us' c = cls us c) (.e e)) : fld w' 12 4 = fld w 12 4 := by
  cases e
  all_goals simp only [ClsW, FvrKids] at h h' hk
  all_goals first
    | (rw [h', h, hk.1, hk.2.1, hk.2.2])
    | (rw [h', h, hk.1, hk.2])
    | (rw [h', h, hk])
    | (rw [h', h])

/-- A node that decodes as an expression is an expression node. -/
theorem node_e_of_decodeE {st : Store} {c : Handle} {ent : Entry} (hent : st.nodes[c]? = some ent)
    (hc : (st.decodeE c).isSome) : ∃ e, ent.node = .e e := by
  cases h1 : st.viewE? c with
  | none =>
    rw [Store.decodeE.eq_def, h1] at hc
    simp at hc
  | some e =>
    obtain ⟨ent', hent', hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE h1)
    rw [hent] at hent'
    cases hent'
    exact ⟨e, hn⟩

/-- **Two unit lists agree in bits 11 to 15 at every expression node below `P`** when the clauses of both hold at every node
below `P` (the bits of a node are the function of its children's, and the children are below it). -/
theorem top5_agree_below {st : Store} (hwf : st.WF) {us us' : List (BitVec 32)} {P : Nat}
    (hF : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < P → FvrW (hdrAt us h) us ent.node)
    (hF' : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < P → FvrW (hdrAt us' h) us' ent.node) :
    ∀ c, c < P → (st.decodeE c).isSome → top5 us' c = top5 us c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hcP hc
    obtain ⟨ent, hent, -⟩ := lt_top_of_decodeE hwf hc
    obtain ⟨e, he⟩ := node_e_of_decodeE hent hc
    have hk := fvrKids_of_node hwf hent
    have h1 := hF c ent hent hcP
    have h2 := hF' c ent hent hcP
    rw [he] at hk h1 h2
    have hK := hk.mono fun k hk' => ih k hk'.1 (by omega) hk'.2
    exact top5_of (Bit11W.bit_eq h1.1 h2.1 (hK.mono fun _ => bit11_of_top5)) (ClsW.cls_eq h1.2 h2.2 (hK.mono fun _ => cls_of_top5))

/-! ## The way down by the height class -/

/-- An expression node's class is at least 1. -/
theorem ClsW.pos {w : BitVec 64} {us : List (BitVec 32)} {e : NodeE} (h : ClsW w us (.e e)) : 1 ≤ fld w 12 4 := by
  cases e <;> simp only [ClsW] at h <;> omega

/-- **Where the class is below 15, each child that is an expression has a smaller one.** -/
theorem ClsW.kid_lt {w : BitVec 64} {us : List (BitVec 32)} {v : Node} (h : ClsW w us v) (h15 : fld w 12 4 < 15) :
    FvrKids (fun c => cls us c < fld w 12 4) v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals simp only [ClsW, FvrKids] at h ⊢
  all_goals first
    | trivial
    | omega

/-- A step down in the store: from an expression node to one of its children that is an expression. -/
def StepDown (st : Store) (h c : Handle) : Prop := ∃ ent, st.nodes[h]? = some ent ∧ ¬ FvrKids (fun k => k ≠ c) ent.node

/-- **The class at a step down from a class below 15**: the child's is smaller, and at least 1. -/
theorem ArenaOK2.cls_step {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h c : Handle} (hs : StepDown st h c)
    (h15 : cls us h < 15) : cls us c < cls us h ∧ 1 ≤ cls us c := by
  obtain ⟨ent, hent, hc⟩ := hs
  have hlt := (har.fvr h ent hent).cls.kid_lt h15
  have hd := fvrKids_of_node hwf hent
  suffices H : ∀ {P : Nat → Prop}, FvrKids P ent.node → P c by
    have hlc : cls us c < cls us h := H hlt
    refine ⟨hlc, ?_⟩
    have hdc := (H hd).2
    obtain ⟨ec, hec, -⟩ := lt_top_of_decodeE hwf hdc
    obtain ⟨e, he⟩ := node_e_of_decodeE hec hdc
    have := har.fvr c ec hec
    rw [he] at this
    exact this.cls.pos
  intro P hP
  exact Classical.byContradiction fun hn => hc (FvrKids.mono (Q := fun k => k ≠ c) (fun k hk hkc => hn (hkc ▸ hk)) hP)

end ConLecheX86.Prove.Store
