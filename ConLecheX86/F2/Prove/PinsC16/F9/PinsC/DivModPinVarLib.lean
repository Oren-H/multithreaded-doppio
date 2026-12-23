import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.Prove.F9.PinsC.SubstMemo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F9.ArmsBase2
import X86WP.Mech.CallRoom
import ConLecheX86.Prove.F9.PinsC.DivModPinVarLib
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Walk (MemoOK StampsLe clearStamps aWords)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinVar

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-! ## `pn_variant`'s answer is the parsed record -/

/-- A variant `pnVariant` returns at `k` is the parsed record `k` of the new pin state. -/
theorem pnVariant_parsed {anonH lzH k : Nat} {st st' : Store} {ps ps' : Pins.PinSt} {p : Pins.PinSetH}
    (h : Pins.pnVariantF2 anonH lzH k st ps = .ok (some p, st', ps')) : ps'.parsed[k]? = some p := by
  unfold Pins.pnVariantF2 at h
  split at h
  · next hk =>
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Array.getElem?_eq_getElem hk
  · split at h
    · next hk =>
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · next p' st'' _ =>
              simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              rw [hk]
              simp
    · simp at h

/-! ## The op block of a parsed record -/

abbrev blkW (k f : Nat) : Nat := 256 * k + 16 + 16 * f

theorem blkAddr_eq (W : BitVec 64) (k f : Nat) : ConLecheX86.Prove.F9.PinsC.C16.blkAddr W k f = W + BitVec.ofNat 64 (8 * blkW k f) := by
  unfold ConLecheX86.Prove.F9.PinsC.C16.blkAddr blkW; congr 2; omega

/-- The op block `f` of the parsed record `k`. -/
theorem opblk_ok {ps : Pins.PinSt} {recs : List (BitVec 64)} {k f : Nat} {q : Pins.PinSetH}
    (hR : ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK ps recs) (hq : ps.parsed[k]? = some q) (hf : f < 11) :
    ConLecheX86.Prove.Pins.OpBlockOK recs (blkW k f) (q.pins.getD f 0) (q.proofs.getD f [])
      (q.typePins.getD f []) := by
  obtain ⟨_, _, hrec⟩ := hR
  have hk : k < ps.parsed.size := by
    rcases Nat.lt_or_ge k ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : ps.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have := (hrec k hk).2.2.2.2 f hf
  rw [he] at this
  exact this

/-- The record index of a parsed variant is below 8. -/
theorem parsed_lt8 {ps : Pins.PinSt} {recs : List (BitVec 64)} {k : Nat} {q : Pins.PinSetH}
    (hR : ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK ps recs) (hq : ps.parsed[k]? = some q) : k < 8 := by
  have hk : k < ps.parsed.size := by
    rcases Nat.lt_or_ge k ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have := hR.2.1; omega

/-- The words the text reads lie inside PNSET's 2048 words. -/
theorem blkW_lt {k f j : Nat} (hk : k < 8) (hf : f < 11) (hj : j < 16) : blkW k f + j < 2048 := by
  unfold blkW; omega

/-! ## Store steps in a row -/

theorem cacheWordsQ_lt {v : Node} {w : Nat} (hw : w ∈ cacheWordsQ2 v) : v.small = false ∧ w < v.words := by
  unfold cacheWordsQ2 at hw
  cases hs : v.small with
  | true => rw [if_pos hs] at hw; simp at hw
  | false =>
    rw [if_neg (by simp [hs])] at hw
    exact ⟨rfl, ConLecheX86.Prove.F9.PinsC.DivModPinVar.cacheWordsQ_lt hw⟩

/-- **Two store steps are one** (the middle image stands for its store). -/
theorem storeStepQ_trans {st₀ st₁ st₂ : Store} {i₀ i₁ i₂ : StoreImg2} (h1 : StoreStepQ st₀ st₁ i₀ i₁)
    (hr1 : StoreImgOK2 st₁ i₁) (h2 : StoreStepQ st₁ st₂ i₁ i₂) : StoreStepQ st₀ st₂ i₀ i₂ := by
  obtain ⟨x1, g1, c1, d1, n1, s1, r1, p1⟩ := h1
  obtain ⟨x2, g2, c2, d2, n2, s2, r2, p2⟩ := h2
  refine ⟨Store.Ext.trans x1 x2, Grow2.trans g1 g2, ?_, d2.trans d1, n2.trans n1, s2.trans s1,
    ConLecheX86.Prove.View.StoreStepR.trans x1 d1 n1 s1 r1 r2, fun hp => p2 (p1 hp)⟩
  intro h ent h2s h0n w hw
  cases h1s : st₁.nodes[h]? with
  | none => exact c2 h ent h2s h1s w hw
  | some ent' =>
    have he : ent' = ent := by
      have := x2.nodes h ent' h1s
      rw [h2s] at this; exact (Option.some.inj this).symm
    subst he
    have hsp : h + ent'.node.units ≤ st₁.top := (hr1.wf2.span h ent' h1s).2
    obtain ⟨hsm, hlt⟩ := cacheWordsQ_lt hw
    have hu : ent'.node.units = 2 * ent'.node.words := by simp [Node.units, hsm]
    have hsp' : h + 2 * ent'.node.words ≤ i₁.top := by rw [hr1.top, ← hu]; exact hsp
    have hlt2 : 2 * w + 1 < 2 * ent'.node.words := by omega
    have hin1 : h + 2 * w + 1 < i₁.top := by
      have := Nat.add_lt_add_left hlt2 h
      rw [← Nat.add_assoc] at this
      exact Nat.lt_of_lt_of_le this hsp'
    have hin0 : h + 2 * w < i₁.top := Nat.lt_of_succ_lt hin1
    have hc := c1 h ent' h1s h0n w hw
    unfold u64At at hc ⊢
    rw [g2.old _ hin1, g2.old _ hin0]; exact hc

/-- **Two store functions' steps are one** (the middle ghost's image stands for its store: `QRep`). -/
theorem makeStep_trans {T : Tables2} {x₀ x₁ x₂ : QX T} (h1 : MakeStep x₀ x₁) (hr1 : StoreImgOK2 x₁.st x₁.img)
    (h2 : MakeStep x₁ x₂) : MakeStep x₀ x₂ := by
  obtain ⟨a1, b1, s1, v1, e1, i1, h1', f1, l1, w1, o1, t1, r1⟩ := h1
  obtain ⟨a2, b2, s2, v2, e2, i2, h2', f2, l2, w2, o2, t2, r2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, storeStepQ_trans s1 hr1 s2, v2.trans v1, e2.trans e1, i2.trans i1,
    h2'.trans h1', Nat.le_trans f2 f1, l2.trans l1, w2.trans w1, o2.trans o1, fun h => t2 (t1 h), r2.trans r1⟩

/-- A store step that makes nothing. -/
theorem storeStepQ_refl (st : Store) (img : StoreImg2) : StoreStepQ st st img img :=
  ⟨Store.Ext.refl st, Grow2.refl img, (fun _ _ h h' => by rw [h] at h'; cases h'), rfl, rfl, rfl,
    ConLecheX86.Prove.View.StoreStepR.refl st, id⟩

/-- **A change of the walk memo alone is a store function's step** (the walk begin, `walk_wrap`). -/
theorem makeStep_walk {T : Tables2} (x : QX T) (gen : BitVec 32) (ws : List (BitVec 64)) :
    MakeStep x { x with gen := gen, ws := ws } :=
  ⟨rfl, rfl, storeStepQ_refl _ _, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, id, rfl⟩

/-! ## The walk begin (`addl $1, 532(%r14)`; `walk_wrap` on the carry) -/

/-- No carry: the cells stand for the same state with the generation up. -/
theorem QRep.bump {T : Tables2} {x : QX T} (h : QRep x) (hnc : x.gen.toNat + 1 < 2 ^ 32) :
    QRep { x with gen := x.gen + 1#32 } :=
  { h with stamps := (ConLecheX86.Prove.Walk.memo_bump h.stamps hnc).2.1 }

/-- After `walk_wrap`: the cells stand for the same state with the generation 1 and every stamp cleared. -/
theorem QRep.wrap {T : Tables2} {x : QX T} (h : QRep x) :
    QRep { x with gen := 1#32, ws := clearStamps x.ws } :=
  { h with
    wlen := by rw [ConLecheX86.Prove.Walk.length_clearStamps]; exact h.wlen
    stamps := (ConLecheX86.Prove.Walk.memo_wrap h.wlen).2.1 }

/-- No carry: the memo of kind 15 holds any predicate at the new generation. -/
theorem memo15_bump {T : Tables2} {x : QX T} (h : QRep x) (hnc : x.gen.toNat + 1 < 2 ^ 32)
    (P : BitVec 64 → BitVec 32 → Prop) : MemoOK P kSall (x.gen + 1#32) x.ws :=
  (ConLecheX86.Prove.Walk.memo_bump h.stamps hnc).1 P kSall (by decide)

/-- After `walk_wrap`: the memo of kind 15 holds any predicate. -/
theorem memo15_wrap {T : Tables2} {x : QX T} (h : QRep x) (P : BitVec 64 → BitVec 32 → Prop) :
    MemoOK P kSall 1#32 (clearStamps x.ws) :=
  (ConLecheX86.Prove.Walk.memo_wrap h.wlen).1 P kSall (by decide)

/-! ## The machine's subst loop: a chain of `scaM` calls -/

/-- **The machine's walks of a list** (`subst_const_all` on each element, the store threaded; each call's memo
invariant is the machine's, its result the empty-memo walk's: `substConstAllC`). -/
def scaList (n r : Nat) : List Nat → Store → Option (List Nat × Store)
  | [], st => some ([], st)
  | e :: es, st =>
    match scaM n r st e with
    | some (e', st₁) =>
      match scaList n r es st₁ with
      | some (es', st₂) => some (e' :: es', st₂)
      | none => none
    | none => none

/-- One more walk at the end of the chain. -/
theorem scaList_snoc {n r : Nat} : ∀ (es : List Nat) {st st₁ st₂ : Store} {hs : List Nat} {e e' : Nat},
    scaList n r es st = some (hs, st₁) → scaM n r st₁ e = some (e', st₂) →
    scaList n r (es ++ [e]) st = some (hs ++ [e'], st₂)
  | [], st, st₁, st₂, hs, e, e', h1, h2 => by
    simp only [scaList, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [List.nil_append, scaList, h2, List.nil_append]
  | a :: es, st, st₁, st₂, hs, e, e', h1, h2 => by
    simp only [scaList] at h1
    split at h1
    · next a' sa ha =>
      split at h1
      · next hs' sb hb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have ih := scaList_snoc es hb h2
        simp only [List.cons_append, scaList, ha, ih]
      · simp at h1
    · simp at h1

/-- The chain on a prefix one longer. -/
theorem scaList_take_succ {n r : Nat} {es : List Nat} {i : Nat} (hi : i < es.length) {st st₁ st₂ : Store}
    {hs : List Nat} {e' : Nat} (h1 : scaList n r (es.take i) st = some (hs, st₁))
    (h2 : scaM n r st₁ es[i] = some (e', st₂)) : scaList n r (es.take (i + 1)) st = some (hs ++ [e'], st₂) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  exact scaList_snoc _ h1 h2

/-- **The machine's chain is the memo-free list walk** (SubstMemo's `substAllFList`; with
`substConstAllListH_eq_F` it is the model's `substConstAllListH`). -/
theorem scaList_eq_F {n r : Nat} {N : Name} {R : Expr} : ∀ (es : List Nat) {st : Store}, st.WF →
    st.decodeN n = some N → st.decodeE r = some R → scaList n r es st = substAllFList n r es st
  | [], st, _, _, _ => rfl
  | e :: es, st, hwf, hn, hr => by
    have h1 : scaM n r st e = substAllF n r st e := scaM'_eq_F hwf hn hr e
    simp only [scaList, substAllFList, h1]
    cases hF : substAllF n r st e with
    | none => rfl
    | some p =>
      obtain ⟨e', st₁⟩ := p
      obtain ⟨hwf₁, hx⟩ := (substAllF_grows hwf hn hr hF).wf_ext hwf
      dsimp only
      rw [scaList_eq_F es hwf₁ (decodeN_ext hx hn) (decodeE_ext hx hr)]
      cases substAllFList n r es st₁ with
      | none => rfl
      | some p => rfl

/-! ## The call of `pn_variant` through `PinsVI.pv` -/

section Call

variable [XHost] (A : ArmsI)

end Call

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinVar
