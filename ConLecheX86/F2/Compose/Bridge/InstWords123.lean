import ConLecheX86.Compose.Bridge.InstWords123
import ConLecheX86.F2.Compose.Bridge.InstBridgeWhole
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Kept.ModelGrow
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Prove.Store.GenKeep
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Store.GenKeep
import ConLecheX86.F2.Flush.Below.Grow2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block
open ConLecheX86.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.InstWords123

variable [X86WP.XHost]

/-! ## The store after the installs -/

/-! ## The units `nwFold` keeps -/

theorem nwFold_other2 (ews : List (BitVec 64)) (j : Nat) : ∀ (offs : List Nat) (us : List (BitVec 32)),
    (∀ o ∈ offs, nameAt ews o + 4 ≠ j) →
    (ConLecheX86.F2.Prove.Env.Block.nwFold ews us offs).getD j 0 = us.getD j 0
  | [], _, _ => rfl
  | o :: offs, us, h => by
    show (ConLecheX86.F2.Prove.Env.Block.nwFold ews
      (ConLecheX86.F2.Prove.Env.Block.setNW us (nameAt ews o) o) offs).getD j 0 = _
    rw [nwFold_other2 ews j offs _ (fun o' ho' => h o' (by simp [ho'])),
      ConLecheX86.F2.Prove.Env.Block.setNW_def]
    exact getD_set_ne2 (h o (by simp))

/-- **Unit `i` of a live node `b` is kept by the name words' rewrite** when every rewritten unit is unit 4 of a name
node (`hnm`), unless `b` is itself a name and `i = 4`: another node's units lie apart from the name (`WF2`). -/
theorem nw_keep {st : Store} (hwf : st.WF2) {ews : List (BitVec 64)} {us : List (BitVec 32)} {offs : List Nat}
    (hnm : ∀ o ∈ offs, ∃ vn, st.node? (nameAt ews o) = some (.n vn))
    {b : Handle} {u : Node} (hb : st.node? b = some u) (i : Nat) (hi : i < u.units)
    (hbi : ∀ vn, u = .n vn → i ≠ 4) :
    (ConLecheX86.F2.Prove.Env.Block.nwFold ews us offs).getD (b + i) 0 = us.getD (b + i) 0 :=
  nwFold_other2 ews (b + i) offs us (fun o ho => by
    obtain ⟨vn, hv⟩ := hnm o ho
    by_cases e : nameAt ews o = b
    · rw [e, hb] at hv
      cases hv
      have := hbi vn rfl
      omega
    · have h4 : 4 < (Node.n vn).units := by
        rw [units_of_not_small2 rfl]; have := gen_name_words vn; omega
      exact gen_inside_ne2 hwf hv hb e (i := 4) (j := i) h4 hi)

/-! ## The store's other tables -/

theorem PayloadOK2.of_nwFold {st : Store} (hwf : st.WF2) {ews : List (BitVec 64)} {us : List (BitVec 32)}
    {offs : List Nat} (hnm : ∀ o ∈ offs, ∃ vn, st.node? (nameAt ews o) = some (.n vn)) (hp : PayloadOK2 st us) :
    PayloadOK2 st (ConLecheX86.F2.Prove.Env.Block.nwFold ews us offs) := by
  induction offs generalizing us with
  | nil => exact hp
  | cons o offs ih =>
    obtain ⟨vn, hv⟩ := hnm o (List.mem_cons_self ..)
    show PayloadOK2 st (ConLecheX86.F2.Prove.Env.Block.nwFold ews
      (ConLecheX86.F2.Prove.Env.Block.setNW us (nameAt ews o) o) offs)
    rw [ConLecheX86.F2.Prove.Env.Block.setNW_def]
    exact ih (fun o' ho' => hnm o' (List.mem_cons_of_mem _ ho')) (hp.set_name2_unit hwf hv (Or.inl rfl) _)

theorem PayloadOK2.of_nodes {st st' : Store} {us : List (BitVec 32)} (hn : ∀ h, st'.node? h = st.node? h)
    (hp : PayloadOK2 st us) : PayloadOK2 st' us :=
  ⟨fun h v hv => hp.fixW2 h v (by rw [← hn]; exact hv), fun h v hv => hp.key2 h v (by rw [← hn]; exact hv),
    fun h n hv => hp.bigLink2 h n (by rw [← hn]; exact hv), fun h v hv => hp.natBit2 h v (by rw [← hn]; exact hv)⟩

/-- **LBV soundness across a store step that adds no node.** `Prove.View.lbvOK_ext` carries
`LbvImg.OK` forward from the SOURCE store's `WF`, which `inst`'s callers do not hold: `InstKeptOKW` gives
`StoreImgOK` of the store AFTER the installs. Since the step is reversible here (`instAll_ext_rev`),
`looseBVarInS_ext` runs at the well-formed TARGET store instead, and its equation carries each claim's walk
the other way. The two `Ext`s are not interchangeable: the node map is equal, but only an `Ext` carries the
whole ENTRY, which the walk's header cut reads. -/
theorem lbvOK_of_rev {li : ConLecheX86.Prove.F5.Read.LbvImg} {st st' : Store} (hwf' : st'.WF2)
    (hx : st.Ext st') (hxr : st'.Ext st) (h : li.OK st) : li.OK st' := by
  intro i hi e c w a hc hw hs
  obtain ⟨hn, ha, hl⟩ := h i hi e c w a hc hw hs
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hn
  have hn' : (st'.nodes[e]?).isSome := Option.isSome_iff_exists.mpr ⟨ent, hx.nodes e ent he⟩
  refine ⟨?_, ha, ?_⟩
  · rw [hx.nodes e ent he]
    rfl
  · rw [← ConLecheX86.Model.looseBVarInS_ext hwf'.toWF hxr w e c hn']
    exact hl

/-! ## The kept tables' EQUAL STATE -/

theorem keptOKW_of_install {L2 : ConLecheX86.Model.Lim2} {fe fe' : EnvV} {img : StoreImg2}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} {st' : Store}
    {ews : List (BitVec 64)} {offs : List Nat} (lr : BitVec 64)
    (hwf : st'.WF2) (hx : σ.store.Ext st') (hxr : st'.Ext σ.store)
    (hn : ∀ h, st'.node? h = σ.store.node? h)
    (hnm : ∀ o ∈ offs, ∃ vn, st'.node? (nameAt ews o) = some (.n vn))
    (hov : fe'.ovl.length ≤ fe.ovl.length) (h : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img k σ) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe'
      { img with us := ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs } { k with lr := lr }
      { σ with store := st' } := by
  refine ⟨?_, ?_, ?_, ⟨h.side.rlg, h.side.qlg, h.side.rshape, h.side.qshape, h.side.rule, h.side.leqv⟩,
    h.leqvVals, h.inst, h.walkLen, h.stamps,
    ⟨h.lrel.ok, h.lrel.lg, h.lrel.gen, h.lrel.gen_lt, h.lrel.gen_pos, h.lrel.sets, h.lrel.big⟩,
    Nat.le_trans (Nat.add_le_add_left hov _) h.lbound,
    ⟨Nat.le_trans (Nat.add_le_add_left hov _) h.hbound.1, Nat.le_trans hov h.hbound.2⟩, h.lbvLen, h.lbvFit,
    lbvOK_of_rev hwf hx hxr h.lbvOK, h.geom⟩
  · have hsa : ∀ g, st'.smallAt g = σ.store.smallAt g := fun g => by unfold Store.smallAt; rw [hn]
    refine ConLecheX86.F2.Prove.Kept.KRel.grow h.krel rfl rfl
      (Memo.smallCount_congr (t := σ.t1) (fun g _ => hsa g)) (Memo.smallCount_congr (t := σ.t2) (fun g _ => hsa g))
      rfl rfl rfl rfl hx ?_ ?_
    · intro g hE hs
      obtain ⟨e, he⟩ := hE
      have he' : st'.node? g = some (.e e) := by rw [hn]; exact he
      have hsm : (Node.e e).small = false := by
        unfold Store.smallAt at hs; rw [he] at hs; exact hs
      have hu := units_of_not_small2 hsm
      have h3 := ConLecheX86.Compose.Bridge.InstWords123.words_e_ge3 e
      exact ⟨nw_keep hwf hnm (us := img.us) he' 4 (by omega) (fun _ h' => by cases h'),
        nw_keep hwf hnm (us := img.us) he' 5 (by omega) (fun _ h' => by cases h')⟩
    · intro g hE' hE _
      exact (hE (by obtain ⟨e, he⟩ := hE'; exact ⟨e, (hn g).symm.trans he⟩)).elim
  · refine ConLecheX86.F2.Compose.LinkF8.T89Rel.grow h.t89 rfl rfl hx ?_ ?_
    · intro g hC
      obtain ⟨c, ls, hc⟩ := hC
      have hc' : st'.node? g = some (.e (.const c ls)) := by rw [hn]; exact hc
      have hu : (Node.e (.const c ls)).units = 2 * (Node.e (.const c ls)).words := units_of_not_small2 rfl
      have hw : 3 < (Node.e (.const c ls)).words := by simp [Node.words]
      exact ⟨nw_keep hwf hnm (us := img.us) hc' 6 (by omega) (fun _ h' => by cases h'),
        nw_keep hwf hnm (us := img.us) hc' 7 (by omega) (fun _ h' => by cases h')⟩
    · intro g hC' hC
      exact (hC (by obtain ⟨c, ls, hc⟩ := hC'; exact ⟨c, ls, (hn g).symm.trans hc⟩)).elim
  · refine ConLecheX86.F2.Compose.LinkF8.T11Rel.grow h.t11 rfl rfl hx ?_ ?_
    · intro g hL
      obtain ⟨l, hl⟩ := hL
      have hl' : st'.node? g = some (.l l) := by rw [hn]; exact hl
      have hu : (Node.l l).units = 2 * (Node.l l).words := units_of_not_small2 rfl
      have hw : 2 < (Node.l l).words := by simp [Node.words]
      exact nw_keep hwf hnm (us := img.us) hl' 4 (by omega) (fun _ h' => by cases h')
    · intro g hL' hL
      exact (hL (by obtain ⟨l, hl⟩ := hL'; exact ⟨l, (hn g).symm.trans hl⟩)).elim

/-! ## The literal flags folded over the installs -/

/-! ## The literal basis after the installs (residue 3) -/

theorem litBasis_of_install {wk : Wk} {E : EnvT} {L : List CInfoH} {Q : List ProjTableH}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} (lr : BitVec 64)
    (hlt : ∀ h k, σ.store.declOf h = k + 1 → k < E.consts.size)
    (hv : LitView (instAll wk L (σ.store, E)).1 lr)
    (h : ConLecheX86.F2.Prove.View.KeptMore (EnvV.ofT E wk) k σ) :
    LitBasisWk (instAll wk L (σ.store, E)).1 (EnvV.ofT (envAfter wk σ.store E L Q) wk) lr := by
  obtain ⟨hfn, hfs⟩ := ConLecheX86.Compose.Bridge.InstWords123.flags_of_lit h.lit
  obtain ⟨hfn', hfs'⟩ := ConLecheX86.Compose.Bridge.InstWords123.instAll_lit wk L σ.store E hlt hfn hfs
  obtain ⟨h0, h1⟩ := ConLecheX86.Prove.F7.LitOk.litResOK_iff.mp (litResOK_of_litView hv)
  exact ⟨by rw [h0, hfn', ConLecheX86.Compose.Bridge.InstWords123.foundBaseWk_envAfter],
    by rw [h1, hfs', ConLecheX86.Compose.Bridge.InstWords123.foundBaseWk_envAfter, ConLecheX86.Compose.Bridge.InstWords123.foundBaseWk_envAfter]⟩

open ConLecheX86.F2.Compose.Bridge.InstBridgeWhole in
/-- **RESIDUE 1**: the payload words survive the name-word rewrites. -/
theorem instPayloadOK : InstPayloadOK := by
  unfold InstPayloadOK
  intro wk E cs σ img ews offs hp hnm hSI
  have hn : ∀ g, (instAll wk cs (σ.store, E)).1.node? g = σ.store.node? g :=
    fun g => instAll_node? wk cs (σ.store, E) g
  exact PayloadOK2.of_nwFold hSI.wf2 (fun o ho => by rw [hn]; exact hnm o ho) (PayloadOK2.of_nodes hn hp)

open ConLecheX86.F2.Compose.Bridge.InstBridgeWhole in
/-- **RESIDUE 2**: the kept tables' EQUAL STATE survives the same rewrites. -/
theorem instKeptOKW {L2 : ConLecheX86.Model.Lim2} : InstKeptOKW L2 := by
  unfold InstKeptOKW
  intro wk E cs Q σ img k ews offs lr hK hnm hSI
  have hn : ∀ g, (instAll wk cs (σ.store, E)).1.node? g = σ.store.node? g :=
    fun g => instAll_node? wk cs (σ.store, E) g
  exact keptOKW_of_install lr hSI.wf2 (ConLecheX86.Compose.Bridge.InstWords123.instAll_ext wk cs σ.store E)
    (ConLecheX86.Compose.Bridge.InstWords123.instAll_ext_rev wk cs σ.store E) hn
    (fun o ho => by rw [hn]; exact hnm o ho)
    (show (EnvV.ofT (envAfter wk σ.store E cs Q) wk).ovl.length ≤ (EnvV.ofT E wk).ovl.length from
      Nat.le_refl 0) hK

open ConLecheX86.F2.Compose.Bridge.InstBridgeWhole in
/-- **RESIDUE 3**: the literal basis after the installs. -/
theorem instKeptLitBasis : InstKeptLitBasis := by
  unfold InstKeptLitBasis
  intro wk E cs Q σ k lr hM hlt hv
  exact litBasis_of_install lr hlt hv hM

end ConLecheX86.F2.Compose.Bridge.InstWords123
