import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Flush.Below.Grow2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.View
open ConLecheX86.Compose.LinkF8 (e_ne_l SideRel.congr)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

/-- The entry behind a node of the store. -/
theorem entry_of_node? {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  have hv' : st.nodes[h]?.map Entry.node = some v := hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv'; simp at hv'
  · rw [he] at hv'; exact ⟨ent, rfl, by simpa using hv'⟩

/-- **No entry starts strictly inside another's footprint in units** (`WF2.apart`). -/
theorem not_start_inside {st : Store} (hwf : st.WF2) {a b : Nat} {ea eb : Entry}
    (ha : st.nodes[a]? = some ea) (hb : st.nodes[b]? = some eb) (h1 : a < b) (h2 : b < a + ea.node.units) :
    False := by
  have h3 : (a : Nat) + ea.node.units ≤ b := hwf.apart a ea b eb ha hb h1
  lia

theorem putWords_c3 {st : Store} (hwf : st.WF2) {us us' : List (BitVec 32)} (hw : ConLecheX86.F2.Compose.Bridge.Kept.PutWords st us us') {k : Nat}
    (hC : IsConstN st k) :
    us'.getD (k + 6) 0#32 = us.getD (k + 6) 0#32 ∧ us'.getD (k + 7) 0#32 = us.getD (k + 7) 0#32 := by
  obtain ⟨n, ls, hn⟩ := hC
  obtain ⟨ek, hek, hekn⟩ := entry_of_node? hn
  have hu : ek.node.units = 8 := by rw [hekn]; rfl
  have one : ∀ j, k + 6 ≤ j → j ≤ k + 7 → us'.getD j 0#32 = us.getD j 0#32 := by
    intro j hj1 hj2
    rcases hw.2 j with heq | ⟨hsome, -⟩ | ⟨h, hj, hE, -⟩
    · exact heq
    · exfalso
      rcases hv : st.node? j with _ | v
      · rw [hv] at hsome; cases hsome
      · obtain ⟨ej, hej, -⟩ := entry_of_node? hv
        exact not_start_inside hwf hek hej (by lia) (by lia)
    · exfalso
      obtain ⟨n2, hn2⟩ := hE
      obtain ⟨eh, heh, -⟩ := entry_of_node? hn2
      rcases Nat.lt_trichotomy k h with hlt | heq | hgt
      · exact not_start_inside hwf hek heh hlt (by lia)
      · lia
      · lia
  exact ⟨one _ (by lia) (by lia), one _ (by lia) (by lia)⟩

theorem putWords_l2 {st : Store} (hwf : st.WF2) {us us' : List (BitVec 32)} (hw : ConLecheX86.F2.Compose.Bridge.Kept.PutWords st us us') {k : Nat}
    (hL : IsLevelN st k) : us'.getD (k + 4) 0#32 = us.getD (k + 4) 0#32 := by
  obtain ⟨lv, hn⟩ := hL
  obtain ⟨ek, hek, hekn⟩ := entry_of_node? hn
  have hu : ek.node.units = 6 := by rw [hekn]; rfl
  rcases hw.2 (k + 4) with heq | ⟨hsome, -⟩ | ⟨h, hj, hE, hsm⟩
  · exact heq
  · exfalso
    rcases hv : st.node? (k + 4) with _ | v
    · rw [hv] at hsome; cases hsome
    · obtain ⟨ej, hej, -⟩ := entry_of_node? hv
      exact not_start_inside hwf hek hej (by lia) (by lia)
  · exfalso
    rcases hj with hj | hj
    · exact e_ne_l hE ⟨lv, hn⟩ (by lia)
    ·
      obtain ⟨n2, hn2⟩ := hE
      obtain ⟨eh, heh, hehn⟩ := entry_of_node? hn2
      have hsmall : eh.node.small = false := by
        have : st.smallAt h = eh.node.small := by unfold Store.smallAt; rw [hn2, hehn]
        rw [← this]; exact hsm
      have hu2 : 2 ≤ eh.node.units := by
        unfold Node.units; rw [hsmall]; have := Node.words_pos eh.node; simp; lia
      exact not_start_inside hwf heh hek (by lia) (by lia)

/-- **T8 / T9 through a put.** -/
theorem T89Rel.putStep {σ σ' : RState} {us us' : List (BitVec 32)} (hr : ConLecheX86.F2.Prove.View.T89Rel σ us) (hwf : σ.store.WF2)
    (hst : σ'.store = { σ.store with res := σ'.store.res }) (h1 : σ'.constTy = σ.constTy)
    (h2 : σ'.constVal = σ.constVal) (hw : ConLecheX86.F2.Compose.Bridge.Kept.PutWords σ.store us us') : ConLecheX86.F2.Prove.View.T89Rel σ' us' :=
  ConLecheX86.F2.Compose.LinkF8.T89Rel.grow hr h1 h2 (by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩)
    (fun _ hc => putWords_c3 hwf hw hc) (fun _ hc hc' => absurd (by rw [hst] at hc; exact hc) hc')

/-- **T11 through a put.** -/
theorem T11Rel.putStep {σ σ' : RState} {us us' : List (BitVec 32)} (hr : ConLecheX86.F2.Prove.View.T11Rel σ us) (hwf : σ.store.WF2)
    (hst : σ'.store = { σ.store with res := σ'.store.res }) (h1 : σ'.lsimp = σ.lsimp) (h2 : σ'.lnz = σ.lnz)
    (hw : ConLecheX86.F2.Compose.Bridge.Kept.PutWords σ.store us us') : ConLecheX86.F2.Prove.View.T11Rel σ' us' :=
  ConLecheX86.F2.Compose.LinkF8.T11Rel.grow hr h1 h2 (by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩)
    (fun _ hl => putWords_l2 hwf hw hl) (fun _ hl hl' => absurd (by rw [hst] at hl; exact hl) hl')

/-- **A put keeps the whole view's kept part**, with the new X-map, PAIR, T15 and side-table
images (T15's `LocRel` and the `KRel` of the new state are the caller's). -/
theorem keptOKW_putStep {L2 : Lim2} {fe : EnvV} {img img' : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ σ' : RState} {t : XImg}
    {p : PairImg} {h : ConLecheX86.F2.Prove.Kept.PairHome.HImg} {l : LImg} {m1 m2 : SideImg} (hk : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img k σ) (hok : StoreImgOK2 σ.store img)
    (hs : ConLecheX86.F2.Compose.Bridge.Kept.PutStep σ σ' img img') (hr : ConLecheX86.F2.Prove.Kept.KRel L2 σ' img'.us m1 m2 t p h) (hl : LocRel σ' l)
    (g1 : t.mbase = k.x.mbase) (g3 : (t.rbase, t.base2) = (k.x.rbase, k.x.base2)) (g5 : p.base = k.p.base)
    (g7 : l.base = k.l.base) (g9 : (m1.base, m1.bbase) = (k.t1m.base, k.t1m.bbase)) (g10 : m1.lg = k.t1m.lg)
    (g11 : m2.base = k.t2m.base) (g12 : m2.lg = k.t2m.lg)
    (hnb : h.num + fe.ovl.length ≤ ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT + C_OVL) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img' { k with x := t, p := p, l := l, t1m := m1, t2m := m2, mem := k.mem.setHome h } σ' := by
  obtain ⟨⟨hst, -, hw⟩, hσ⟩ := hs
  have hwf := hok.wf2
  have eTy : σ'.constTy = σ.constTy := by rw [hσ]
  have eVal : σ'.constVal = σ.constVal := by rw [hσ]
  have eLs : σ'.lsimp = σ.lsimp := by rw [hσ]
  have eLnz : σ'.lnz = σ.lnz := by rw [hσ]
  have eLog : σ'.sideLog = σ.sideLog := by rw [hσ]
  have eRule : σ'.ruleC = σ.ruleC := by rw [hσ]
  have eLeqv : σ'.leqvC = σ.leqvC := by rw [hσ]
  have eSpare : σ'.spareC = σ.spareC := by rw [hσ]
  have eInst : σ'.inst = σ.inst := by rw [hσ]
  have eGen : σ'.lgen = σ.lgen := by rw [hσ]
  exact
    { krel := hr
      t89 := T89Rel.putStep hk.t89 hwf hst eTy eVal hw
      t11 := T11Rel.putStep hk.t11 hwf hst eLs eLnz hw
      side := SideRel.congr hk.side eLog eRule eLeqv eSpare
      leqvVals := hk.leqvVals
      inst := fun key => by rw [eInst]; exact hk.inst key
      walkLen := hk.walkLen
      stamps := hk.stamps
      lrel := hl
      lbound := by
        show l.gen + fe.ovl.length ≤ LM_GEN_LIMIT + C_OVL
        rw [hl.gen, eGen, ← hk.lrel.gen]; exact hk.lbound
      hbound := ⟨hnb, hk.hbound.2⟩
      lbvLen := hk.lbvLen
      lbvFit := hk.lbvFit
      lbvOK := by
        rw [hst]
        exact ConLecheX86.F2.Prove.View.lbvOK_ext hk.lbvOK hwf ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
      geom :=
        ConLecheX86.F2.Prove.View.KeptGeomOK.of_parts hk.geom
          ⟨g1, (Prod.mk.inj g3).1, by rw [hr.x.lg, show σ'.xLog = σ.xLog from by rw [hσ], hk.krel.x.lg],
            by rw [hr.x.rlim, show σ'.xRecLim = σ.xRecLim from by rw [hσ], hk.krel.x.rlim]⟩
          ⟨g5, by rw [hr.pair.lg, show σ'.pairLog = σ.pairLog from by rw [hσ], hk.krel.pair.lg]⟩
          ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
          ⟨g7, by rw [hl.lg, show σ'.localLog = σ.localLog from by rw [hσ], hk.lrel.lg]⟩ rfl rfl
          ⟨(Prod.mk.inj g9).1, g10⟩ ⟨g11, g12⟩ }

/-- The kept geometry of a put: the new X-map, PAIR, T15 and side tables at the old places and sizes, the rest
unchanged. -/
theorem keptGeomW_put {k : ConLecheX86.F2.Prove.View.KeptW} {t : XImg} {p : PairImg} {h : ConLecheX86.F2.Prove.Kept.PairHome.HImg} {l : LImg} {m1 m2 : SideImg} (g1 : t.mbase = k.x.mbase)
    (g2 : t.slots.length = k.x.slots.length) (g3 : (t.rbase, t.base2) = (k.x.rbase, k.x.base2)) (g4 : t.recs.length = k.x.recs.length)
    (g5 : p.base = k.p.base) (g6 : p.ws.length = k.p.ws.length) (gh1 : h.base = k.mem.fr.home.base) (gh2 : h.ws.length = k.mem.fr.home.ws.length) (g7 : l.base = k.l.base)
    (g8 : l.ws.length = k.l.ws.length) (g9 : (m1.base, m1.bbase) = (k.t1m.base, k.t1m.bbase)) (g10 : m1.lg = k.t1m.lg)
    (g11 : m2.base = k.t2m.base) (g12 : m2.lg = k.t2m.lg) :
    ConLecheX86.F2.Prove.View.keptGeomW k { k with x := t, p := p, l := l, t1m := m1, t2m := m2, mem := k.mem.setHome h } :=
  ⟨g1, g2, g3, g4, g5, g6, rfl, rfl, rfl, rfl, rfl, rfl, g7, g8, rfl, g9, g10, g11, g12,
    ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.setHome _ gh1 gh2⟩

end ConLecheX86.F2.Compose.Bridge.Kept
