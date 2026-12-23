import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Tbl.RecFireModel

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

/-! ## The model's views, forward -/

section Views

variable (I : IndCtx RState)

end Views

/-! ## The runs of `recFire`, one per exit of the text -/

section Runs

variable (I : IndCtx RState)

theorem recFire_plain0 {p : BlockShape} {rc : RecShape} {σ0 : RState} (h : rc.tgt < p.k) :
    @recFireF2 RState I p rc σ0 = .ok (.plain, σ0) := by
  unfold recFireF2; rw [if_pos h]; rfl

theorem recFire_plain_none {p : BlockShape} {rc : RecShape} {σ0 σ1 : RState} (hk : ¬ rc.tgt < p.k)
    (h1 : @stripPis RState I rc.mI rc.cvR.type σ0 = .ok (none, σ1)) :
    @recFireF2 RState I p rc σ0 = .ok (.plain, σ1) := by
  unfold recFireF2; rw [if_neg hk, RM.bind_ok h1]; rfl

theorem recFire_plain_notpi {p : BlockShape} {rc : RecShape} {σ0 σ1 : RState} {q : List Handle × Handle}
    {v : NodeE} (hk : ¬ rc.tgt < p.k)
    (h1 : @stripPis RState I rc.mI rc.cvR.type σ0 = .ok (some q, σ1))
    (hv : (I.store σ1).viewE? q.2 = some v) (hnp : ∀ ty b, v ≠ .forallE ty b) :
    @recFireF2 RState I p rc σ0 = .ok (.plain, σ1) := by
  unfold recFireF2; rw [if_neg hk, RM.bind_ok h1]
  dsimp only
  rw [RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.tagOf_ok I hv)]
  have : (ConLecheX86.Prove.F11.Tbl.RecFire.tagV v == ETag.forallE) = false := by
    cases v <;> first | rfl | exact absurd rfl (hnp _ _)
  simp only [this, Bool.false_eq_true, ↓reduceIte]; rfl

theorem recFire_plain_notconst {p : BlockShape} {rc : RecShape} {σ0 σ1 : RState} {q : List Handle × Handle}
    {dom bd hd : Handle} {v : NodeE} (hk : ¬ rc.tgt < p.k)
    (h1 : @stripPis RState I rc.mI rc.cvR.type σ0 = .ok (some q, σ1))
    (hv : (I.store σ1).viewE? q.2 = some (.forallE dom bd))
    (hfn : @getAppFn RState I coreWalkFuel dom σ1 = .ok (hd, σ1))
    (hvh : (I.store σ1).viewE? hd = some v) (hnc : ∀ n us, v ≠ .const n us) :
    @recFireF2 RState I p rc σ0 = .ok (.plain, σ1) := by
  unfold recFireF2; rw [if_neg hk, RM.bind_ok h1]
  dsimp only
  rw [RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.tagOf_ok I hv)]
  dsimp only [ConLecheX86.Prove.F11.Tbl.RecFire.tagV]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.viewBind_ok_pi I hv)]
  dsimp only
  rw [RM.bind_ok hfn, RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.tagOf_ok I hvh)]
  have : (ConLecheX86.Prove.F11.Tbl.RecFire.tagV v == ETag.const) = false := by
    cases v <;> first | rfl | exact absurd rfl (hnc _ _)
  simp only [this, Bool.false_eq_true, ↓reduceIte]; rfl

theorem recFire_nested {p : BlockShape} {rc : RecShape} {σ0 σ1 : RState} {q : List Handle × Handle}
    {dom bd hd n us : Handle} {lvls args : List Handle} (hk : ¬ rc.tgt < p.k)
    (h1 : @stripPis RState I rc.mI rc.cvR.type σ0 = .ok (some q, σ1))
    (hv : (I.store σ1).viewE? q.2 = some (.forallE dom bd))
    (hfn : @getAppFn RState I coreWalkFuel dom σ1 = .ok (hd, σ1))
    (hvh : (I.store σ1).viewE? hd = some (.const n us))
    (hls : (I.store σ1).viewLs? us = some lvls)
    (hargs : @getAppArgs RState I coreWalkFuel dom σ1 = .ok (args, σ1))
    {ps : List Handle} {σ' : RState}
    (hps : (args.take (args.length - (rc.mI - rc.rP))).mapM (@exprDropVarsF2 RState I (rc.mI - rc.rP)) σ1 =
      .ok (ps, σ')) :
    @recFireF2 RState I p rc σ0 = .ok (.nested lvls ps, σ') := by
  unfold recFireF2; rw [if_neg hk, RM.bind_ok h1]
  dsimp only
  rw [RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.tagOf_ok I hv)]
  dsimp only [ConLecheX86.Prove.F11.Tbl.RecFire.tagV]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.viewBind_ok_pi I hv)]
  dsimp only
  rw [RM.bind_ok hfn, RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.tagOf_ok I hvh)]
  dsimp only [ConLecheX86.Prove.F11.Tbl.RecFire.tagV]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.viewConst_ok I hvh)]
  dsimp only
  rw [RM.bind_ok (ConLecheX86.Prove.F11.Tbl.RecFire.viewLs_ok I hls), RM.bind_ok hargs, RM.bind_ok hps]
  rfl

/-! ### The callees' models, taken apart -/

end Runs

theorem entry_of_viewE' {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v :=
  ConLecheX86.F2.Roots.ViewE.entry_of_viewE hv

theorem node_of_viewE' {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE' hv
  unfold Store.node?; rw [he]; simp [hn]

/-- An expression node takes at least three units (a 12-byte node three, every other node twice its words). -/
theorem units_e_ge' (v : NodeE) : 3 ≤ (Node.e v).units := by
  cases hs : (Node.e v).small
  · rw [ConLecheX86.Prove.Store.units_big hs]
    have : 3 ≤ (Node.e v).words := by cases v <;> simp [Node.words] <;> (try split) <;> omega
    omega
  · simp [ConLecheX86.Prove.Store.units_small hs]

theorem viewE_span' {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) : 2 ≤ h ∧ h + (Node.e v).units ≤ us.length :=
  ConLecheX86.F2.Roots.ViewE.viewE_span2 hwf har hv

theorem viewE_tag' {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) :=
  ConLecheX86.F2.Roots.ViewE.tag_word2 har hv

theorem viewE_fields' {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK2 us h (.e v) :=
  ConLecheX86.F2.Roots.ViewE.fields_of_view2 har hv

/-- The two children of a `forallE` node are expression nodes. -/
theorem pi_kids {st : Store} (hwf : st.WF2) {h f a : Handle} (hv : st.viewE? h = some (.forallE f a)) :
    (st.viewE? f).isSome ∧ (st.viewE? a).isSome := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
  rw [ConLecheX86.Link.decodeE_of_view hwf.toWF hv] at hd
  have hfa : (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
    cases h1 : st.decodeE f <;> cases h2 : st.decodeE a <;> simp_all [opt2]
  exact ⟨ConLecheX86.Prove.F11.Tbl.RecFire.viewE_of_decodeE' hfa.1, ConLecheX86.Prove.F11.Tbl.RecFire.viewE_of_decodeE' hfa.2⟩

/-- **An expression node read through the arena's units**: its tag byte, its fields, its place. -/
theorem enode {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) :
    (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK2 us h (.e v) ∧
      h + 3 ≤ us.length ∧ h < 2 ^ 32 := by
  obtain ⟨-, hsp⟩ := viewE_span' hwf har hv
  have h3 := units_e_ge' v
  have hl : LiveE st h := by unfold LiveE; rw [hv]; rfl
  exact ⟨viewE_tag' har hv, viewE_fields' har hv, Nat.le_trans (Nat.add_le_add_left h3 h) hsp,
    ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hl⟩

/-- **The domain of a `forallE` node**: unit `h + 1`, a live node. -/
theorem pi_dom {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h dom bd : Handle}
    (hv : st.viewE? h = some (.forallE dom bd)) :
    (us.getD (h + 1) 0).toNat = dom ∧ LiveE st dom := by
  obtain ⟨hdl, -⟩ := pi_kids hwf hv
  have hfl : us.getD (h + 1) 0 = BitVec.ofNat 32 dom ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 bd :=
    viewE_fields' har hv
  rw [hfl.1, BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hdl), hdl⟩

/-- **The level list of a `const` node**: unit `h + 3` (the high half of `u64At us (h + 2)`), a level-list node. -/
theorem const_us {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h n ls : Handle}
    (hv : st.viewE? h = some (.const n ls)) :
    (us.getD (h + 3) 0).toNat = ls ∧ ∃ lvls, st.viewLs? ls = some lvls := by
  have hfl : u64At us (h + 2) = pack n ls := viewE_fields' har hv
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
  have hlt : ls < h := hwf.toWF.kids_lt (node_of_viewE' hv) ls (by simp [Node.kids])
  have hn32 : n < h := hwf.toWF.kids_lt (node_of_viewE' hv) n (by simp [Node.kids])
  have hh32 : h < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf (by unfold LiveE; rw [hv]; rfl)
  rw [ConLecheX86.Link.decodeE_of_view hwf.toWF hv] at hd
  have hus : (st.decodeLs ls).isSome := by
    cases h1 : st.decodeN n <;> cases h2 : st.decodeLs ls <;> simp_all [opt2]
  obtain ⟨l, hls⟩ := Option.isSome_iff_exists.mp hus
  obtain ⟨hs, hvs, -, -⟩ := ConLecheX86.Link.decodeLs_inv hls
  refine ⟨?_, hs, hvs⟩
  have hhi := ConLecheX86.Prove.Store.WordsU.u64At_hi us (h + 2)
  rw [hfl, ConLecheX86.Prove.Store.pack_hiU (Nat.lt_trans hn32 hh32)] at hhi
  have e : us.getD (h + 3) 0 = BitVec.ofNat 32 ls := hhi.symm
  rw [e, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlt hh32)

/-- **An L_LIST node read through the arena's units**: the count (`u64At us (h + 2)`), the handles as the units from
`h + 4`, its place; the count below `2^32` (`fits`). -/
theorem lsnode {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {ls : List Handle} (hv : st.viewLs? h = some ls) :
    u64At us (h + 2) = BitVec.ofNat 64 ls.length ∧
      (∀ i (hi : i < ls.length), (us.getD (h + 4 + i) 0).toNat = ls[i]) ∧
      h + 4 + ls.length ≤ us.length ∧ ls.length < 2 ^ 32 ∧ 2 ≤ h :=
  ConLecheX86.F2.Roots.ViewE.lsnode2 hwf har hv

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
