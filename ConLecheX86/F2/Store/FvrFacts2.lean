import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.GenView

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- The children whose bit 11 `FvrW` reads, each with the property `P`. -/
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

/-- `bit11` of equal units. -/
theorem bit11_of_getD {us us' : List (BitVec 32)} {j : Nat} (h : us'.getD j 0 = us.getD j 0) :
    bit11 us' j = bit11 us j := by
  unfold bit11 hdrAt; rw [h]

/-- **`FvrW` reads bit 11 of the word and of the children only.** -/
theorem FvrW.congr {w w' : BitVec 64} {us us' : List (BitVec 32)} {v : Node}
    (hw : decide (fld w' 11 1 = 1) = decide (fld w 11 1 = 1))
    (hk : FvrKids (fun c => bit11 us' c = bit11 us c) v) (h : FvrW w us v) : FvrW w' us' v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals simp only [FvrW, FvrKids] at h hk ⊢
  all_goals first
    | trivial
    | (rw [hw]; exact h)
    | (rw [hw, hk.1, hk.2]; exact h)
    | (rw [hw, hk.1, hk.2.1, hk.2.2]; exact h)
    | (rw [hw, hk]; exact h)

/-- The clause carries over to a word with the same bit 11. -/
theorem FvrW.of_word {w w' : BitVec 64} {us : List (BitVec 32)} {v : Node}
    (hw : decide (fld w' 11 1 = 1) = decide (fld w 11 1 = 1)) (h : FvrW w us v) : FvrW w' us v :=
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

/-- **The clause of every node carries over** when the units agree in bit 11 at every node handle (every child of a
node is a node). -/
theorem fvr_frame_bit {st : Store} (hwf : st.WF) {us us' : List (BitVec 32)}
    (hb : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → bit11 us' g = bit11 us g)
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
  fvr_frame_bit hwf (fun g e he => bit11_of_getD (hb g e he)) hent hF

/-- The clause of every node of the arena carries over when the units below the top are unchanged. -/
theorem ArenaOK2.fvr_old {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us)
    (hold : ∀ m, m < st.top → us'.getD m 0 = us.getD m 0) {h : Handle} {ent : Entry}
    (hent : st.nodes[h]? = some ent) : FvrW (hdrAt us' h) us' ent.node :=
  fvr_frame hwf (fun g _ he => hold g (hwf.lt_top he)) hent (har.fvr h ent hent)

theorem FvrW.of_kidsOK {st : Store} (hwf : st.WF) {v : Node} (hk : st.KidsOK v) {us us' : List (BitVec 32)}
    (hold : ∀ m, m < st.top → us'.getD m 0 = us.getD m 0) {w w' : BitVec 64}
    (hw : decide (fld w' 11 1 = 1) = decide (fld w 11 1 = 1)) (h : FvrW w us v) : FvrW w' us' v := by
  refine FvrW.congr hw ((fvrKids_of_kidsOK hk).mono fun c hc => ?_) h
  obtain ⟨-, -, hlt⟩ := lt_top_of_decodeE hwf hc
  exact bit11_of_getD (hold c hlt)

/-- A natural literal's clause is its F_BIGNAT fact (`NatBitOK`). -/
theorem FvrW.of_natBit {w : BitVec 64} {us : List (BitVec 32)} {n : Nat} (h : NatBitOK w (.e (.natLit n))) :
    FvrW w us (.e (.natLit n)) := by
  simp only [FvrW]
  simp only [NatBitOK] at h
  exact decide_eq_decide.mpr (Eq.to_iff h)

/-- The children of a variable-size chunk node (a level list, a string, a big literal): none that `FvrW` reads. -/
theorem fvrKids_of_genVar {P : Nat → Prop} {v : Node} (hv : genVar v = true) : FvrKids P v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals first
    | (simp [genVar] at hv; done)
    | (simp only [FvrKids])

/-- The clause of a variable-size chunk node is its F_BIGNAT fact (`NatBitOK`). -/
theorem FvrW.of_genVar {w : BitVec 64} {us : List (BitVec 32)} {v : Node} (hv : genVar v = true)
    (h : NatBitOK w v) : FvrW w us v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_)
  all_goals first
    | (simp [genVar] at hv; done)
    | exact FvrW.of_natBit h
    | (simp only [FvrW])

/-- Bit 11 of a word as its bit. -/
theorem decide_fld11 (w : BitVec 64) : decide (fld w 11 1 = 1) = w.getLsbD 11 := by
  unfold fld
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

/-- Clearing bit 10 (F_RES's mark) keeps bit 11. -/
theorem decide_fld11_and_not1024 (w : BitVec 64) :
    decide (fld (w &&& ~~~1024#64) 11 1 = 1) = decide (fld w 11 1 = 1) := by
  rw [decide_fld11, decide_fld11, BitVec.getLsbD_and, BitVec.getLsbD_not]
  have : (1024#64).getLsbD 11 = false := by decide
  rw [this]
  simp

/-- **Two clauses of one expression node** with children that agree in bit 11 give the same bit 11 of the words. -/
theorem FvrW.bit_eq {w w' : BitVec 64} {us us' : List (BitVec 32)} {e : NodeE}
    (h : FvrW w us (.e e)) (h' : FvrW w' us' (.e e)) (hk : FvrKids (fun c => bit11 us' c = bit11 us c) (.e e)) :
    decide (fld w' 11 1 = 1) = decide (fld w 11 1 = 1) := by
  cases e
  all_goals simp only [FvrW, FvrKids] at h h' hk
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

/-- **Two unit lists agree in bit 11 at every expression node below `P`** when the clauses of both hold at every node
below `P` (the bit of a node is the function of its children's, and the children are below it). -/
theorem bit11_agree_below {st : Store} (hwf : st.WF) {us us' : List (BitVec 32)} {P : Nat}
    (hF : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < P → FvrW (hdrAt us h) us ent.node)
    (hF' : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < P → FvrW (hdrAt us' h) us' ent.node) :
    ∀ c, c < P → (st.decodeE c).isSome → bit11 us' c = bit11 us c := by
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
    exact FvrW.bit_eq h1 h2 (hk.mono fun k hk' => ih k hk'.1 (by omega) hk'.2)

end ConLecheX86.Prove.Store
