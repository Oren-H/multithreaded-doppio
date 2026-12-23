import ConLecheX86.Prove.F11.DgenLive
import ConLecheX86.Prove.F11.Drv.PassRec

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

/-- **A slot's handles are of the store** (`GenLive`'s last conjunct, one slot): a motive's class name a name that
decodes, its levels a level list, its ds expressions; a minor's constructor a name. -/
def SlotLive (st : Store) : ClassSlot → Prop
  | .motive k => Leaf.LiveNm st k.ind ∧ (st.decodeLs k.lvls).isSome ∧ ∀ h ∈ k.ds, LiveE st h
  | .minor _ cn _ => Leaf.LiveNm st cn

/-- **The part of `GenLive` that the pass's answer determines**: `GenLive`'s conjuncts 1-4 and 6-9, in its order. -/
def GenLiveQ (st : Store) (p : BlockShape) (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead)
    (ms : List TargetMajor) : Prop :=
  G2.ShapeLive st p ∧ (st.decodeL p.resSort).isSome ∧
    (∀ rc ∈ p.recs, G2.CVLiveN st rc.cvR ∧ ∀ r ∈ rc.rules, LiveE st r.rhs ∧ Leaf.LiveNm st r.ctor) ∧
    Leaf.LiveNm st p.elim ∧
    (∀ h ∈ params, LiveE st h) ∧ (∀ e ∈ tbl, NfLive st e) ∧ (∀ M ∈ ms, TmLiveG st M) ∧
    ∀ sl ∈ rd.slots, SlotLive st sl

/-- `GenLive`'s slot conjunct, one slot, is `SlotLive`. -/
theorem slotLive_iff (st : Store) (sl : ClassSlot) :
    SlotLive st sl ↔ (match sl with
      | .motive k => Leaf.LiveNm st k.ind ∧ (st.decodeLs k.lvls).isSome ∧ ∀ h ∈ k.ds, LiveE st h
      | .minor _ cn _ => Leaf.LiveNm st cn) := by
  cases sl <;> exact Iff.rfl

theorem genLive_iff (st : Store) (y : GenA) :
    GenLive st y ↔ GenLiveQ st y.p y.params y.tbl y.rd y.ms ∧ G4T.ParamLvlsAt st y.p.lps y.lv := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h1, h2, h3, h4, h6, h7, h8, fun sl hs => (slotLive_iff st sl).2 (h9 sl hs)⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, h4, h6, h7, h8, h9⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun sl hs => (slotLive_iff st sl).1 (h9 sl hs)⟩

theorem genLive_of_q {st : Store} {p : BlockShape} {params : List Handle} {tbl : List NestCtorNf}
    {rd : ClassRead} {ms : List TargetMajor} {lv : Handle}
    (hq : GenLiveQ st p params tbl rd ms) (hpl : G4T.ParamLvlsAt st p.lps lv) (y : GenA)
    (e1 : y.p = p) (e2 : y.params = params) (e3 : y.tbl = tbl) (e4 : y.rd = rd) (e5 : y.ms = ms)
    (e6 : y.lv = lv) : GenLive st y := by
  subst e1 e2 e3 e4 e5 e6
  exact (genLive_iff st y).2 ⟨hq, hpl⟩

/-- The converse: a `GenLive` record gives `GenLiveQ` at its fields. -/
theorem genLiveQ_of_genLive {st : Store} {y : GenA} (h : GenLive st y) :
    GenLiveQ st y.p y.params y.tbl y.rd y.ms :=
  ((genLive_iff st y).1 h).1

section Ext

variable {st st' : Store}

theorem slotLive_ext (hx : st.Ext st') {sl : ClassSlot} (h : SlotLive st sl) : SlotLive st' sl := by
  cases sl with
  | motive k => exact ⟨gm_LiveNm_ext hx h.1, gm_decodeLs_ext hx h.2.1, fun g hg => LiveE.ext hx (h.2.2 g hg)⟩
  | minor c cn ihs => exact gm_LiveNm_ext hx h

/-- **`GenLiveQ` survives the store's growth.** -/
theorem GenLiveQ.ext (hx : st.Ext st') {p : BlockShape} {params : List Handle} {tbl : List NestCtorNf}
    {rd : ClassRead} {ms : List TargetMajor} (h : GenLiveQ st p params tbl rd ms) :
    GenLiveQ st' p params tbl rd ms := by
  obtain ⟨hs, hr, hrc, he, hpa, ht, hms, hsl⟩ := h
  refine ⟨gm_ShapeLive_ext hx hs, gm_decodeL_ext hx hr, fun rc hm => ?_, gm_LiveNm_ext hx he,
    fun h hm => LiveE.ext hx (hpa h hm), fun e hm => gm_NfLive_ext hx (ht e hm),
    fun M hm => gm_TmLiveG_ext hx (hms M hm), fun sl hm => slotLive_ext hx (hsl sl hm)⟩
  obtain ⟨h1, h2⟩ := hrc rc hm
  exact ⟨gm_CVLiveN_ext hx h1, fun r hr => ⟨LiveE.ext hx (h2 r hr).1, gm_LiveNm_ext hx (h2 r hr).2⟩⟩

end Ext

/-! ## `GenLiveQ` from its parts -/

/-- **What `RcLive` lacks of `GenLive`'s recursor conjunct**: the recursor's name a node that decodes, its level
parameters names, and every rule's constructor a name. (`RcLive` has the type and the right-hand sides.) -/
def RcNames (st : Store) (rc : RecShape) : Prop :=
  LiveN st rc.cvR.name ∧ Leaf.LiveNm st rc.cvR.name ∧ (∀ n ∈ rc.cvR.lps, Leaf.LiveNm st n) ∧
    ∀ r ∈ rc.rules, Leaf.LiveNm st r.ctor

/-- `RcLive` and `RcNames` are `GenLive`'s recursor conjunct. -/
theorem rec_of_rcLive {st : Store} {rc : RecShape} (h1 : RcLive st rc) (h2 : RcNames st rc) :
    G2.CVLiveN st rc.cvR ∧ ∀ r ∈ rc.rules, LiveE st r.rhs ∧ Leaf.LiveNm st r.ctor :=
  ⟨⟨⟨h2.1, h1.1⟩, h2.2.1, h2.2.2.1⟩, fun r hr => ⟨h1.2 r hr, h2.2.2.2 r hr⟩⟩

theorem genLiveQ_of_parts {st : Store} {p : BlockShape} {params : List Handle} {tbl : List NestCtorNf}
    {rd : ClassRead} {ms : List TargetMajor}
    (hS : G2.ShapeLive st p) (hR : (st.decodeL p.resSort).isSome) (hRc : ∀ rc ∈ p.recs, RcLive st rc)
    (hRN : ∀ rc ∈ p.recs, RcNames st rc) (hel : Leaf.LiveNm st p.elim)
    (hpa : ∀ h ∈ params, LiveE st h) (ht : ∀ e ∈ tbl, NfLive st e) (hms : ∀ M ∈ ms, TmLiveG st M)
    (hsl : ∀ sl ∈ rd.slots, SlotLive st sl) : GenLiveQ st p params tbl rd ms :=
  ⟨hS, hR, fun rc hm => rec_of_rcLive (hRc rc hm) (hRN rc hm), hel, hpa, ht, hms, hsl⟩

/-- **At the pass's answer**: `TailStore` and the pass's `res` (`G2.ShapeLive`) give three of
the nine parts; the six that are left are the hypotheses. -/
theorem genLiveQ_of_tailStore {st : Store} {q : BlockPass} (hS : G2.ShapeLive st q.p)
    (hT : Drv.TailStore st q) (hRN : ∀ rc ∈ q.p.recs, RcNames st rc) (hel : Leaf.LiveNm st q.p.elim)
    (hpa : ∀ h ∈ q.params, LiveE st h) (ht : ∀ e ∈ q.tbl, NfLive st e) (hms : ∀ M ∈ q.cls, TmLiveG st M)
    (hsl : ∀ sl ∈ q.rd.slots, SlotLive st sl) : GenLiveQ st q.p q.params q.tbl q.rd q.cls :=
  genLiveQ_of_parts hS hT.2.1 hT.2.2 hRN hel hpa ht hms hsl

/-- `Drv.PassNames`' recursor half is `RcNames` of every recursor. -/
theorem rcNames_of_passNames {st : Store} {p : BlockShape} (h : Drv.PassNames st p) :
    ∀ rc ∈ p.recs, RcNames st rc :=
  fun rc hrc => ⟨(h.1 rc hrc).1.1.1, (h.1 rc hrc).1.2.1, (h.1 rc hrc).1.2.2, (h.1 rc hrc).2⟩

/-- **At the pass's answer, with `Drv.PassNames`** (what the pass carries from its entry SHAPE, `PassPSG`'s third
conjunct, to its answer by `Drv.PassNames.ext`): `TailStore`, the pass's `res` and `PassNames` give five of the
nine parts; the parameters, the nest table, the classes and the slots are the hypotheses. -/
theorem genLiveQ_of_passNames {st : Store} {q : BlockPass} (hS : G2.ShapeLive st q.p)
    (hT : Drv.TailStore st q) (hN : Drv.PassNames st q.p)
    (hpa : ∀ h ∈ q.params, LiveE st h) (ht : ∀ e ∈ q.tbl, NfLive st e) (hms : ∀ M ∈ q.cls, TmLiveG st M)
    (hsl : ∀ sl ∈ q.rd.slots, SlotLive st sl) : GenLiveQ st q.p q.params q.tbl q.rd q.cls :=
  genLiveQ_of_tailStore hS hT (rcNames_of_passNames hN) hN.2 hpa ht hms hsl

end ConLecheX86.Prove.F11.Dgen
