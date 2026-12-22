import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.Env.InstallV
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.Prove.Store.GenKeep
import ConLecheX86.F2.Prove.Store.GenKeep
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Compose.Bridge.KeptTblInst

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.QuotWhole
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.QuotWhole

/-! ## The install's store: the same nodes, a larger-or-equal store both ways -/

/-- The install's store has the nodes of the store before it (`setDecl` and `setLitRes` touch no node). -/
theorem gk_node? (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH) (h : Handle) :
    (Block.instStep wk (st, E) c).1.node? h = st.node? h := by
  unfold Block.instStep
  split <;> rfl

/-- The install's store extends the store before it (`Store.Ext`: the same entries, top and capacity). -/
theorem gk_ext (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH) :
    st.Ext (Block.instStep wk (st, E) c).1 := by
  unfold Block.instStep
  split
  · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl⟩
  · exact ⟨fun _ _ he => he, Nat.le_refl _, rfl⟩

/-! ## The store's other tables read only the nodes -/

theorem gk_bvarOK {st st' : Store} {b : BvarImg} (h : ∀ x, st'.node? x = st.node? x) (hb : BvarOK st b) :
    BvarOK st' b :=
  ⟨hb.len, fun i hi hs => by rw [h]; exact hb.sound i hi hs,
    fun g i hg => hb.complete g i (by rw [h] at hg; exact hg)⟩

theorem gk_genOK {st st' : Store} {t : GenImg} (h : ∀ x, st'.node? x = st.node? x) (hg : GenOK st t) :
    GenOK st' t :=
  { lg_pos := hg.lg_pos, lg_le := hg.lg_le, len := hg.len, count := hg.count, limit := hg.limit,
    limit_lt := hg.limit_lt
    sound := fun i hi hs => by rw [h]; exact hg.sound i hi hs
    complete := fun g v hv hin => hg.complete g v (by rw [h] at hv; exact hv) hin
    lg_ge3 := hg.lg_ge3, al8 := hg.al8, nowrap := hg.nowrap }

theorem gk_payloadOK {st st' : Store} {us : List (BitVec 32)} (h : ∀ x, st'.node? x = st.node? x)
    (hp : PayloadOK2 st us) : PayloadOK2 st' us :=
  ⟨fun g v hv hf => hp.fixW2 g v (by rw [h] at hv; exact hv) hf,
    fun g v hv hvar => hp.key2 g v (by rw [h] at hv; exact hv) hvar,
    fun g n hv hn => hp.bigLink2 g n (by rw [h] at hv; exact hv) hn,
    fun g v hv => hp.natBit2 g v (by rw [h] at hv; exact hv)⟩

theorem gk_payload_setNW {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (hp : PayloadOK2 st us) {n : Handle}
    {v : NodeN} (hn : st.node? n = some (.n v)) (o : Nat) :
    PayloadOK2 st (ConLecheX86.F2.Prove.Env.setNW us n o) :=
  hp.set_name2_unit hwf hn (Or.inl rfl) _

/-- A node other than the name node `n` has a start other than `n`. -/
theorem gk_ne_of_kind {st : Store} {n h : Handle} {v : NodeN} {u : Node} (hn : st.node? n = some (.n v))
    (hu : st.node? h = some u) (hk : ∀ w, u ≠ .n w) : h ≠ n := by
  intro e
  subst e
  rw [hn] at hu
  exact hk v (Option.some.inj hu).symm

variable [XHost]

/-- **The store's other tables across the install** (the bvar table, T_GEN, the payload units). -/
theorem wTok_install {st : Store} {img : StoreImg2} {vi : StoreTImg} {E : EnvT} {wk : Wk} {c : CInfoH} {v : NodeN}
    (hT : ConLecheX86.F2.Prove.View.wT.ok st img vi) (hok : StoreImgOK2 st img)
    (hn : st.node? c.cv.name = some (.n v)) (o : Nat) :
    ConLecheX86.F2.Prove.View.wT.ok (Block.instStep wk (st, E) c).1
      (ConLecheX86.F2.Prove.Env.nameImg img c.cv.name o) vi := by
  have hT' : BvarOK st vi.bv ∧ GenOK st vi.gen ∧ PayloadOK2 st img.us := hT
  obtain ⟨hb, hg, hp⟩ := hT'
  have hnd := gk_node? wk st E c
  show BvarOK _ vi.bv ∧ GenOK _ vi.gen ∧ PayloadOK2 _ (ConLecheX86.F2.Prove.Env.setNW img.us c.cv.name o)
  exact ⟨gk_bvarOK hnd hb, gk_genOK hnd hg, gk_payloadOK hnd (gk_payload_setNW hok.wf2 hp hn o)⟩

/-- **The H area across the install** (the well-known names are the same, the store's nodes are the same). -/
theorem hOKW_install {st : Store} {E : EnvT} {wk : Wk} {c : CInfoH} {hs : List (BitVec 32)}
    (hH : hOKW (EnvV.ofT E wk) st hs) :
    hOKW (EnvV.ofT (Block.instStep wk (st, E) c).2 wk) (Block.instStep wk (st, E) c).1 hs := by
  have h2 := hOKW_ext hH (gk_ext wk st E c)
  exact ⟨h2.wk, h2.wkOK, h2.bi⟩

/-- **The kept tables across the install**: the name word of a name node changes (unit `n + 4`; no expression,
level or constant node's cache unit), the store's nodes do not. The word `S_LIT_RES` after the install and its
meaning (`KeptMore.lit`) are the caller's `hlit`; the well-known handles are the same (`hw`, for
`KeptMore.bools`). The kept memo field's clause crosses the install by its laws (`KeptTblInst.keptTblOK_instStep_view`),
at a name not declared before (`hun`) and the two views' tables (`hb`, `hb'`). -/
theorem keptOKW_install {L2 : Lim2} {fe fe' : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} {E : EnvT} {wk : Wk} {c : CInfoH} {v : NodeN}
    (hK : ConLecheX86.F2.Prove.View.keptOKW L2 fe img k σ) (hok : StoreImgOK2 σ.store img)
    (hn : σ.store.node? c.cv.name = some (.n v)) (o : Nat)
    (lr' : BitVec 64) (hw : fe'.wk = fe.wk) (hov : fe'.ovl = fe.ovl)
    (hlit : LitBasisWk (Block.instStep wk (σ.store, E) c).1 fe' lr' ∧ LitResOK (Block.instStep wk (σ.store, E) c).1 lr')
    (hres : RBase (Block.instStep wk (σ.store, E) c).1 fe') (hhi : lr'.toNat % 2 ^ 8 < 8)
    (hun : σ.store.declOf c.cv.name = 0) (hb : fe.base = E) (hb' : fe'.base = (Block.instStep wk (σ.store, E) c).2) :
    ConLecheX86.F2.Prove.View.keptOKW L2 fe' (nameImg img c.cv.name o) { k with lr := lr' }
      { σ with store := (Block.instStep wk (σ.store, E) c).1 } := by
  obtain ⟨hk1, hk2⟩ := hK
  have hx : σ.store.Ext (Block.instStep wk (σ.store, E) c).1 := gk_ext wk σ.store E c
  have hnd := gk_node? wk σ.store E c
  have hwf := hok.wf2
  obtain ⟨en, hen, hen'⟩ := ConLecheX86.Prove.Env.entry_of_node? hn
  have hEold : ∀ h, ConLecheX86.Prove.Kept.IsE σ.store h → σ.store.smallAt h = false →
      (setNW img.us c.cv.name o).getD (h + 4) 0#32 = img.us.getD (h + 4) 0#32 ∧
        (setNW img.us c.cv.name o).getD (h + 5) 0#32 = img.us.getD (h + 5) 0#32 := by
    intro h hE hsm
    obtain ⟨u, hu⟩ := hE
    have hne := gk_ne_of_kind hn hu (fun w e => by cases e)
    obtain ⟨ent, hent, hnode⟩ := ConLecheX86.Prove.Env.entry_of_node? hu
    have hu5 := ConLecheX86.F2.Prove.View.five_lt_units_e u
      (ConLecheX86.F2.Prove.View.small_of_smallAt hu hsm)
    have h1 : h + 1 ≠ c.cv.name := ConLecheX86.F2.Prove.Env.start_not_inside hwf hen hent (m := h + 1)
      (by simp only [Handle] at *; omega) (by rw [hnode]; simp only [Handle] at *; omega)
    exact ⟨ConLecheX86.F2.Prove.Env.setNW_getD_ne (by simp only [Handle] at *; omega),
      ConLecheX86.F2.Prove.Env.setNW_getD_ne (by simp only [Handle] at *; omega)⟩
  have hLold : ∀ h, IsLevelN σ.store h →
      (setNW img.us c.cv.name o).getD (h + 4) 0#32 = img.us.getD (h + 4) 0#32 := by
    intro h hL
    obtain ⟨u, hu⟩ := hL
    have hne := gk_ne_of_kind hn hu (fun w e => by cases e)
    exact ConLecheX86.F2.Prove.Env.setNW_getD_ne (by simp only [Handle] at *; omega)
  have hCold : ∀ h, IsConstN σ.store h →
      (setNW img.us c.cv.name o).getD (h + 6) 0#32 = img.us.getD (h + 6) 0#32 ∧
        (setNW img.us c.cv.name o).getD (h + 7) 0#32 = img.us.getD (h + 7) 0#32 := by
    intro h hC
    obtain ⟨n', us, hu⟩ := hC
    obtain ⟨ent, hent, hnode⟩ := ConLecheX86.Prove.Env.entry_of_node? hu
    have h8 : ent.node.units = 8 := by rw [hnode]; exact ConLecheX86.F2.Prove.View.units_const n' us
    have h2 : h + 2 ≠ c.cv.name := ConLecheX86.F2.Prove.Env.start_not_inside hwf hen hent (m := h + 2)
      (by simp only [Handle] at *; omega) (by simp only [Handle] at *; omega)
    have h3 : h + 3 ≠ c.cv.name := ConLecheX86.F2.Prove.Env.start_not_inside hwf hen hent (m := h + 3)
      (by simp only [Handle] at *; omega) (by simp only [Handle] at *; omega)
    exact ⟨ConLecheX86.F2.Prove.Env.setNW_getD_ne (by simp only [Handle] at *; omega),
      ConLecheX86.F2.Prove.Env.setNW_getD_ne (by simp only [Handle] at *; omega)⟩
  have hEnew : ∀ h, ConLecheX86.Prove.Kept.IsE (Block.instStep wk (σ.store, E) c).1 h →
      ¬ ConLecheX86.Prove.Kept.IsE σ.store h → (Block.instStep wk (σ.store, E) c).1.smallAt h = false →
      (setNW img.us c.cv.name o).getD (h + 4) 0#32 = 0#32 ∧ (setNW img.us c.cv.name o).getD (h + 5) 0#32 = 0#32 := by
    intro h hE hE0 _
    obtain ⟨u, hu⟩ := hE
    rw [hnd] at hu
    exact absurd ⟨u, hu⟩ hE0
  have hLnew : ∀ h, IsLevelN (Block.instStep wk (σ.store, E) c).1 h → ¬ IsLevelN σ.store h →
      (setNW img.us c.cv.name o).getD (h + 4) 0#32 = 0#32 := by
    intro h hL hL0
    obtain ⟨u, hu⟩ := hL
    rw [hnd] at hu
    exact absurd ⟨u, hu⟩ hL0
  have hCnew : ∀ h, IsConstN (Block.instStep wk (σ.store, E) c).1 h → ¬ IsConstN σ.store h →
      (setNW img.us c.cv.name o).getD (h + 6) 0#32 = 0#32 ∧ (setNW img.us c.cv.name o).getD (h + 7) 0#32 = 0#32 := by
    intro h hC hC0
    obtain ⟨n', us, hu⟩ := hC
    rw [hnd] at hu
    exact absurd ⟨n', us, hu⟩ hC0
  have hsmk : ∀ g, (σ.t1.get? g ≠ none ∨ σ.t2.get? g ≠ none) →
      (Block.instStep wk (σ.store, E) c).1.smallAt g = σ.store.smallAt g := by
    intro g _
    unfold Store.smallAt
    rw [hnd]
  have hcnt := (RState.count_law L2 σ).2.2.2.2.1 (Block.instStep wk (σ.store, E) c).1 hsmk
  refine
    ⟨{ krel := ConLecheX86.F2.Prove.Kept.KRel.grow hk1.krel rfl rfl hcnt.1 hcnt.2 rfl rfl rfl rfl hx hEold hEnew
       t89 := ConLecheX86.F2.Compose.LinkF8.T89Rel.grow hk1.t89 rfl rfl hx hCold hCnew
       t11 := ConLecheX86.F2.Compose.LinkF8.T11Rel.grow hk1.t11 rfl rfl hx hLold hLnew
       side := ConLecheX86.Compose.LinkF8.SideRel.congr hk1.side rfl rfl rfl
       leqvVals := hk1.leqvVals
       inst := hk1.inst
       walkLen := hk1.walkLen
       stamps := hk1.stamps
       lrel := ConLecheX86.Prove.Kept.LocRel.of_eq hk1.lrel rfl rfl rfl
       lbound := by rw [hov]; exact hk1.lbound
       lbvLen := hk1.lbvLen
       lbvFit := hk1.lbvFit
       lbvOK := F2.Prove.View.lbvOK_ext hk1.lbvOK hok.wf2 hx
       geom := hk1.geom },
     { live := fun e sl key u hget => ConLecheX86.Prove.F7.LiveE.ext hx (hk2.live e sl key u hget)
       wfit := hk2.wfit
       lsBack := fun u u' hget => by
         obtain ⟨lu, h1, h2⟩ := hk2.lsBack u u' hget
         exact ⟨lu, ConLecheX86.Link.decodeL_ext hx h1, ConLecheX86.Link.decodeL_ext hx h2⟩
       liveT89 := fun h u hor => ConLecheX86.Prove.F7.LiveE.ext hx (hk2.liveT89 h u hor)
       liveRB := fun key u hget => ConLecheX86.Prove.F7.LiveE.ext hx (hk2.liveRB key u hget)
       maxNat := hk2.maxNat
       limbLen := hk2.limbLen
       bools := by
         obtain ⟨nil, h0, h1, h2⟩ := hk2.bools
         rw [hw]
         exact ⟨nil, hx.node? h0, hx.node? h1, hx.node? h2⟩
       lit := hlit
       res := hres
       lrHi := hhi
       llive := ConLecheX86.Prove.Kept.LocLive.of_loc hk2.llive rfl hx
       mem := ConLecheX86.F2.Compose.Bridge.KeptTblInst.keptTblOK_instStep_view hk2.mem hok.wf hun hb hb' }⟩

end ConLecheX86.F2.Compose.Bridge.QuotWhole

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
