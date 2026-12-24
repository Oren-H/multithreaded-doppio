import ConLecheX86.F2.Prove.F9.ClCheckCapRetopAt
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopD
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopGaps
import ConLecheX86.F2.Flush.FlushWF2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Model2.Flush2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Flush.Tiers (scrBase)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-! ## Layout-free helpers -/

private theorem bvar_retop {st st' : ConLecheX86.Model.Store} {b : ConLecheX86.Prove.Store.BvarImg}
    (hn : ∀ h, st'.node? h = st.node? h) (hb : ConLecheX86.Prove.Store.BvarOK st b) :
    ConLecheX86.Prove.Store.BvarOK st' b :=
  ⟨hb.len, fun i hi h0 => by rw [hn]; exact hb.sound i hi h0,
    fun h i hv => hb.complete h i (by rw [← hn]; exact hv)⟩

private theorem gen_retop {st st' : ConLecheX86.Model.Store} {g : ConLecheX86.Prove.Store.GenImg}
    (hn : ∀ h, st'.node? h = st.node? h) (hg : ConLecheX86.Prove.Store.GenOKx st g) :
    ConLecheX86.Prove.Store.GenOKx st' g :=
  hg.congr hn

/-- The retopped store keeps every entry (node and header): below the old top by `restrict_nodes`, above it both
are empty (`WF`). -/
private theorem retop_entries {st : ConLecheX86.Model.Store} (hwf : st.WF) (t c : Nat) (h : Nat) :
    (st.restrict (fun h => decide (h < st.top)) t c).nodes[h]? = st.nodes[h]? := by
  rw [ConLecheX86.Link.restrict_nodes]
  split
  · rfl
  · rename_i hK
    cases he : st.nodes[h]? with
    | none => rfl
    | some ent => exact absurd (by simpa using hwf.lt_top he) hK

open ConLeche ConLecheX86.Link ConLecheX86.Model ConLecheX86.Model.Store in
/-- **The loose-bvar walk at a store with the same entries**. -/
private theorem looseBVarInS_entries {st st' : Store} (hwf : st.WF)
    (hx : ∀ g : ConLecheX86.Model.Handle, st'.nodes[g]? = st.nodes[g]?)
    (w : Nat) : ∀ (h : Handle) (d : Nat), (st.nodes[h]?).isSome →
      looseBVarInS st' w h d = looseBVarInS st w h d := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro d hpres
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hpres
    have he' : st'.nodes[h]? = some ent := (hx h).trans he
    have hnode : st.node? h = some ent.node := by unfold node?; rw [he]; rfl
    have hnode' : st'.node? h = some ent.node := by unfold node?; rw [he']; rfl
    have hview : st'.viewE? h = st.viewE? h := by unfold viewE?; rw [hnode, hnode']
    have hcut : lbrCut st' h d = lbrCut st h d := by
      unfold lbrCut Store.lbr hdrD hdr?; rw [he, he']
    rw [looseBVarInS.eq_def st' w h d, looseBVarInS.eq_def st w h d, hcut, hview]
    cases hv : st.viewE? h with
    | none => rfl
    | some v =>
      have hn := node?_of_viewE hv
      have hlt := hwf.kids_lt hn
      have hd : (st.decodeE h).isSome := hwf.decodes_node hn
      rw [decodeE_view_lt hv hlt] at hd
      have pres : ∀ {c : Handle}, (st.decodeE c).isSome → (st.nodes[c]?).isSome :=
        fun hc => isSome_nodes_of_decodeE hc
      cases v with
      | app f a =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih f hlt.1 d (pres hd.1), ih a hlt.2 d (pres hd.2)]
      | lam ty b =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih ty hlt.1 d (pres hd.1), ih b hlt.2 (d + 1) (pres hd.2)]
      | forallE ty b =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih ty hlt.1 d (pres hd.1), ih b hlt.2 (d + 1) (pres hd.2)]
      | letE ty v b =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt3_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih ty hlt.1 d (pres hd.1.1), ih v hlt.2.1 d (pres hd.1.2),
          ih b hlt.2.2 (d + 1) (pres hd.2)]
      | proj sn i e =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih e hlt.2 d (pres hd.2)]
      | _ => rfl

/-- LBV's soundness at a store with the same entries. -/
private theorem lbvOK_entries {li : ConLecheX86.Prove.F5.Read.LbvImg} {st st' : ConLecheX86.Model.Store}
    (h : li.OK st) (hwf : st.WF) (hx : ∀ g : ConLecheX86.Model.Handle, st'.nodes[g]? = st.nodes[g]?) :
    li.OK st' := by
  intro i hi e c w a hc hw hs
  obtain ⟨hn, ha, hl⟩ := h i hi e c w a hc hw hs
  refine ⟨by rw [hx e]; exact hn, ha, ?_⟩
  rw [looseBVarInS_entries hwf hx w e c hn]
  exact hl

private theorem dec_nodes {st st' : ConLecheX86.Model.Store} (hwf : st.WF)
    (hn : ∀ g, st'.node? g = st.node? g) (hc : st'.ctx = st.ctx) {h : ConLecheX86.Model.Handle} {v} (hd : ConLecheX86.Link.Dec st h v) :
    ConLecheX86.Link.Dec st' h v := by
  cases v with
  | s x => exact (ConLecheX86.Link.decodeS_congr (K := fun _ => true) (fun g _ => hn g) rfl).trans hd
  | n x =>
    exact (ConLecheX86.Link.decodeN_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
      (fun g _ => hn g) h rfl).trans hd
  | l x =>
    exact (ConLecheX86.Link.decodeL_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
      (fun g _ => hn g) h rfl).trans hd
  | ls x =>
    exact (ConLecheX86.Link.decodeLs_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
      (fun g _ => hn g) rfl).trans hd
  | e x =>
    exact (ConLecheX86.Link.decodeE_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
      (fun g _ => hn g) hc h rfl).trans hd
  | r x => exact hd

/-- A pinned slot's value at a store with the same nodes and the same open variables. -/
private theorem decAt_nodes {st st' : ConLecheX86.Model.Store} (hwf : st.WF)
    (hn : ∀ g, st'.node? g = st.node? g) (hc : st'.ctx = st.ctx) {h : ConLecheX86.Model.Handle} {v}
    (hd : ConLecheX86.Prove.F9.Pin.DecAt st h v) : ConLecheX86.Prove.F9.Pin.DecAt st' h v := by
  unfold ConLecheX86.Prove.F9.Pin.DecAt at hd ⊢
  split at hd
  · exact dec_nodes hwf hn hc hd
  · exact dec_nodes (st' := st'.withCtx []) (ConLecheX86.Link.wf_withCtx hwf []) (fun g => hn g) rfl hd

/-- **The H area's meaning at a store with the same nodes**. -/
private theorem hOKW_nodes {fe fe' : ConLecheX86.Model.EnvV} {st st' : ConLecheX86.Model.Store}
    {hs : List (BitVec 32)} (h : ConLecheX86.Prove.View.hOKW fe st hs) (hwf : st.WF)
    (hn : ∀ g, st'.node? g = st.node? g) (hc : st'.ctx = st.ctx) (hwk : fe'.wk = fe.wk) : ConLecheX86.Prove.View.hOKW fe' st' hs := by
  refine ⟨fun k => ?_, ?_, ⟨h.bi.1, fun i v hv => decAt_nodes hwf hn hc (h.bi.2 i v hv)⟩⟩
  · rw [hwk]; exact h.wk k
  · rw [hwk]
    intro k
    exact (ConLecheX86.Link.decodeN_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
      (fun g _ => hn g) _ rfl).trans (h.wkOK k)

/-! ## Unit helpers -/

private theorem getD_app2 {l₁ l₂ : List (BitVec 32)} {i : Nat} (d : BitVec 32) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem three_le_wordsE (n : ConLecheX86.Model.NodeE) : 3 ≤ (ConLecheX86.Model.Node.e n).words := by
  cases n <;> first
    | exact Nat.le_refl 3
    | exact Nat.le_succ 3
    | (show 3 ≤ ite _ _ _; split <;> omega)

private theorem three_le_units (v : ConLecheX86.Model.Node) : 3 ≤ v.units := by
  unfold ConLecheX86.Model.Node.units; split
  · exact Nat.le_refl 3
  · have := ConLecheX86.Prove.Store.two_le_words v; omega

private theorem six_le_unitsE {n : ConLecheX86.Model.NodeE} (hs : (ConLecheX86.Model.Node.e n).small = false) :
    6 ≤ (ConLecheX86.Model.Node.e n).units := by
  unfold ConLecheX86.Model.Node.units; rw [hs]
  have := three_le_wordsE n
  show 6 ≤ 2 * _
  omega

/-- A live node of a `WF2` store spans units `[h, h + units)` below the top. -/
private theorem span2 {st : ConLecheX86.Model.Store} (hwf : st.WF2) {g : Nat}
    {w : ConLecheX86.Model.Node} (hw : st.node? g = some w) : g + w.units ≤ st.top := by
  unfold ConLecheX86.Model.Store.node? at hw
  obtain ⟨ent, hent, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact (hwf.span g ent hent).2

private theorem payload2_retop {st st' : ConLecheX86.Model.Store} {us : List (BitVec 32)}
    (hn : ∀ h, st'.node? h = st.node? h) (hp : ConLecheX86.Prove.Store.PayloadOK2 st us) :
    ConLecheX86.Prove.Store.PayloadOK2 st' us :=
  ⟨fun h v hv => hp.fixW2 h v (by rw [← hn]; exact hv), fun h v hv => hp.key2 h v (by rw [← hn]; exact hv),
    fun h n hv => hp.bigLink2 h n (by rw [← hn]; exact hv), fun h v hv => hp.natBit2 h v (by rw [← hn]; exact hv)⟩

private theorem sideView_nodes {st st' : ConLecheX86.Model.Store} {m : ConLecheX86.Model.Handle → Option ConLecheX86.Model.Handle}
    {t : ConLecheX86.Prove.Store.SideImg} (h : ConLecheX86.Prove.Store.SideView st m t)
    (hn : ∀ g, st'.node? g = st.node? g) : ConLecheX86.Prove.Store.SideView st' m t :=
  ⟨h.ok, fun i hi h0 => by rw [hn]; exact h.small i hi h0,
    fun g v hv hs => h.get g v (by rw [← hn]; exact hv) hs, h.uniq⟩

/-! ## The kept tables at a store with the same nodes -/

/-- **The kept tables' EQUAL STATE at a store with the same nodes** and an arena unit list that agrees below the
old top (every other table of the state unchanged). -/
private theorem keptOKW_nodes {L2 : Lim2} {fe fe' : ConLecheX86.Model.EnvV}
    {img img' : ConLecheX86.Prove.Store.StoreImg2}
    {k : F2.Prove.View.KeptW} {s s' : ConLecheX86.Model.RState} {st' : ConLecheX86.Model.Store}
    (h : F2.Prove.View.KeptOKW L2 fe img k s) (hwf2 : s.store.WF2) (hs : s' = { s with store := st' })
    (hn : ∀ g, st'.node? g = s.store.node? g)
    (hx : ∀ g : ConLecheX86.Model.Handle, st'.nodes[g]? = s.store.nodes[g]?)
    (hov : fe'.ovl = fe.ovl)
    (hag : ∀ j, j < s.store.top → img'.us.getD j 0#32 = img.us.getD j 0#32) :
    F2.Prove.View.KeptOKW L2 fe' img' k s' := by
  subst hs
  have hwf := hwf2.toWF
  have hE : ∀ g, ConLecheX86.Prove.Kept.IsE st' g ↔ ConLecheX86.Prove.Kept.IsE s.store g := fun g => by
    rw [ConLecheX86.Prove.Kept.IsE_def, ConLecheX86.Prove.Kept.IsE_def, hn]
  have hC : ∀ g, ConLecheX86.Prove.View.IsConstN st' g ↔ ConLecheX86.Prove.View.IsConstN s.store g := fun g => by
    unfold ConLecheX86.Prove.View.IsConstN; rw [hn]
  have hL : ∀ g, ConLecheX86.Prove.View.IsLevelN st' g ↔ ConLecheX86.Prove.View.IsLevelN s.store g := fun g => by
    unfold ConLecheX86.Prove.View.IsLevelN; rw [hn]
  have hsm : ∀ g, st'.smallAt g = s.store.smallAt g := fun g => by
    unfold ConLecheX86.Model.Store.smallAt; rw [hn]
  have hw45E : ∀ g, ConLecheX86.Prove.Kept.IsE s.store g → s.store.smallAt g = false →
      img'.us.getD (g + 4) 0#32 = img.us.getD (g + 4) 0#32 ∧
        img'.us.getD (g + 5) 0#32 = img.us.getD (g + 5) 0#32 := by
    intro g hg hsg
    obtain ⟨n, hv⟩ := (ConLecheX86.Prove.Kept.IsE_def _ _).mp hg
    have h1 := span2 hwf2 hv
    have hsmall : (ConLecheX86.Model.Node.e n).small = false := by
      unfold ConLecheX86.Model.Store.smallAt at hsg; rw [hv] at hsg; exact hsg
    have h2 := six_le_unitsE hsmall
    exact ⟨hag _ (by omega), hag _ (by omega)⟩
  have hw67C : ∀ g, ConLecheX86.Prove.View.IsConstN s.store g →
      img'.us.getD (g + 6) 0#32 = img.us.getD (g + 6) 0#32 ∧
        img'.us.getD (g + 7) 0#32 = img.us.getD (g + 7) 0#32 := by
    intro g hg
    obtain ⟨n, us, hv⟩ := hg
    have h1 := span2 hwf2 hv
    have h2 : (ConLecheX86.Model.Node.e (.const n us)).units = 8 := rfl
    exact ⟨hag _ (by omega), hag _ (by omega)⟩
  have hw4L : ∀ g, ConLecheX86.Prove.View.IsLevelN s.store g →
      img'.us.getD (g + 4) 0#32 = img.us.getD (g + 4) 0#32 := by
    intro g hg
    obtain ⟨l, hv⟩ := hg
    have h1 := span2 hwf2 hv
    have h2 : (ConLecheX86.Model.Node.l l).units = 6 := by cases l <;> rfl
    exact hag _ (by omega)
  have hsm' : ∀ g, st'.smallAt g = false → s.store.smallAt g = false := fun g hg => by rw [← hsm g]; exact hg
  refine ⟨⟨⟨?_, ?_, ConLecheX86.F2.Prove.Kept.pl_congr h.krel.t12.pl rfl fun v hv => ⟨(ConLecheX86.F2.Prove.Kept.isFv_congr (hn v)).trans hv,
        (hw45E v (ConLecheX86.F2.Prove.Kept.isE_of_isFv hv).1 (ConLecheX86.F2.Prove.Kept.isE_of_isFv hv).2).2⟩, sideView_nodes h.krel.t12.side1 hn, sideView_nodes h.krel.t12.side2 hn,
      ?_, ?_, h.krel.t12.lim1, h.krel.t12.lim2, ?_, ?_, h.krel.t12.t1ok, h.krel.t12.sh2⟩,
      h.krel.x.congr rfl rfl, h.krel.pair.congr rfl rfl rfl⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, h.t11.lnz⟩,
    ⟨h.side.rlg, h.side.qlg, h.side.rshape, h.side.qshape, h.side.rule, h.side.leqv⟩,
    h.leqvVals, h.inst, h.walkLen, h.stamps,
    ⟨h.lrel.ok, h.lrel.lg, h.lrel.gen, h.lrel.gen_lt, h.lrel.gen_pos, h.lrel.sets, h.lrel.big⟩,
    (by rw [hov]; exact h.lbound), (by rw [hov]; exact h.hbound), h.lbvLen, h.lbvFit, lbvOK_entries h.lbvOK hwf hx, h.geom⟩
  · intro g hg hsg
    rw [(hw45E g ((hE g).mp hg) (hsm' g hsg)).1]
    exact h.krel.t12.t1 g ((hE g).mp hg) (hsm' g hsg)
  · intro g hg hsg
    rw [ConLecheX86.F2.Prove.Kept.w2hi_congr (hn g) (fun _ => (hw45E g ((hE g).mp hg) (hsm' g hsg)).2)]
    exact h.krel.t12.t2 g ((hE g).mp hg) (hsm' g hsg)
  ·
    show k.t1m.count = ConLecheX86.Model.Memo.smallCount st' s.t1
    rw [ConLecheX86.Model.Memo.smallCount_congr (fun g _ => hsm g)]
    exact h.krel.t12.cnt1
  · show k.t2m.count = ConLecheX86.Model.Memo.smallCount st' s.t2
    rw [ConLecheX86.Model.Memo.smallCount_congr (fun g _ => hsm g)]
    exact h.krel.t12.cnt2
  · intro g hg; exact (hE g).mpr (h.krel.t12.t1dom g hg)
  · intro g hg; exact (hE g).mpr (h.krel.t12.t2dom g hg)
  · intro g hg; rw [(hw67C g ((hC g).mp hg)).1]; exact h.t89.ty g ((hC g).mp hg)
  · intro g hg; rw [(hw67C g ((hC g).mp hg)).2]; exact h.t89.val g ((hC g).mp hg)
  · intro g hg; exact (hC g).mpr (h.t89.tydom g hg)
  · intro g hg; exact (hC g).mpr (h.t89.valdom g hg)
  · intro g hg; rw [hw4L g ((hL g).mp hg)]; exact h.t11.simp g ((hL g).mp hg)
  · intro g hg; exact (hL g).mpr (h.t11.dom g hg)

/-! ## Group (c) at a free store -/

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The state with its reduction state's store replaced (`retopSt`'s form, at a free store). -/
private def stWith {L2 : Lim2} (σ : St L2) (st : ConLecheX86.Model.Store) : St L2 :=
  { σ with core := { σ.core with store := st } }

private theorem retopSt_stWith {L2 : Lim2} (A : Nat) (σ : St L2) :
    retopSt A σ = stWith σ (σ.core.store.restrict (fun h => decide (h < σ.core.store.top))
      (scrBase σ.core.store.top) A) := rfl

/-- **Group (c) at a free store with the same nodes.** -/
private theorem retopC_at {M : LMap} {L2 : Lim2} {σ : St L2} {x : F2.Prove.View.WholeImg}
    {wt : List (BitVec 32)} {st' : ConLecheX86.Model.Store}
    (hh : ConLecheX86.Prove.View.hOKW (fvW σ) σ.rs.store x.hs)
    (hk : F2.Prove.View.KeptOKW L2 (fvW σ) x.img x.kept σ.rs)
    (hwf2 : σ.rs.store.WF2) (hn : ∀ g, st'.node? g = σ.rs.store.node? g)
    (hx : ∀ g : ConLecheX86.Model.Handle, st'.nodes[g]? = σ.rs.store.nodes[g]?) (hc : st'.ctx = σ.rs.store.ctx)
    (hag : ∀ j, j < σ.rs.store.top → (movedImg M x wt).img.us.getD j 0#32 = x.img.us.getD j 0#32) :
    ConLecheX86.Prove.View.hOKW (fvW (stWith σ st')) (stWith σ st').rs.store (movedImg M x wt).hs ∧
      F2.Prove.View.KeptOKW L2 (fvW (stWith σ st')) (movedImg M x wt).img (movedImg M x wt).kept
        (stWith σ st').rs :=
  ⟨hOKW_nodes hh hwf2.toWF hn hc rfl, keptOKW_nodes hk hwf2 rfl hn hx rfl hag⟩

/-! ## The four groups at the twin front -/

section
variable [XHost]

/-- Two writable runs end to end are one. -/
theorem wrOK_append {a : BitVec 64} {n m : Nat} (h1 : WrOK a n) (h2 : WrOK (a + BitVec.ofNat 64 n) m) :
    WrOK a (n + m) := by
  intro j hj
  by_cases hjn : j < n
  · exact h1 j hjn
  · have h := h2 (j - n) (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have e : ((a.toNat + n % 2 ^ 64) % 2 ^ 64 + (j - n)) % 2 ^ 64 = (a.toNat + j) % 2 ^ 64 := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      omega
    rw [e] at h
    exact h

theorem retopAAt (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState) :
    RetopAAt M L2 rd room cap preB ini := by
  intro S B σ x wt hR hacc hend
  rw [movedImg_eq]
  have hso := hR.rep.1
  have hwf2 := hso.wf2
  have hwf := hso.wf
  have hn : ∀ h, (retopSt M.arenaWords σ).rs.store.node? h = σ.rs.store.node? h := fun h => by
    rw [retopSt_store]; exact ConLecheX86.Link.retop_node? hwf _ _ h
  have hlen : x.img.us.length = M.arenaLimit := hso.arena.len.trans hR.cap
  have htop : σ.core.store.top ≤ x.img.us.length := by rw [hso.arena.len]; exact hwf2.top_le
  have hag : ∀ j, j < σ.core.store.top → (x.img.us ++ wt).getD j 0 = x.img.us.getD j 0 :=
    fun j hj => getD_app2 0 (Nat.lt_of_lt_of_le hj htop)
  have hw32 : M.arenaWords ≤ 2 ^ 32 := by
    have h := hR.words
    have e : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS = 4294967296 := rfl
    rw [e] at h
    exact h
  have hlenA : (x.img.us ++ wt).length = M.arenaWords := by
    rw [List.length_append, hlen, hR.room]
    have := hR.limit
    omega
  have htwo := hwf2.top_two
  have hrt : σ.rs.store.top = σ.core.store.top := rfl
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, hso.tapp.congr hn, hso.tlam.congr hn, hso.tpi.congr hn,
    ConLecheX86.Prove.Store.BehindOK.raise hwf2 hso.behind hn (by rw [List.length_append]; omega) hag (fun _ => ?_),
    Nat.le_trans hso.floor (Nat.le_add_right _ _), hso.tie_same hn⟩,
    ?_, ?_⟩
  ·
    rw [retopSt_store]
    exact ConLecheX86.Model.Store.retop_WF2 hwf2 (Nat.le_add_right _ _) hR.tier hw32
  ·
    exact hlenA
  ·
    show (x.img.us ++ wt).getD 0 0 = 0
    rw [hag 0 (by omega)]
    exact hso.arena.unit0
  ·
    show (x.img.us ++ wt).getD 1 0 = 0
    rw [hag 1 (by omega)]
    exact hso.arena.unit1
  ·
    intro h ent hent
    rw [retopSt_store, ConLecheX86.Link.restrict_nodes] at hent
    split at hent
    · rename_i hK
      obtain ⟨hh, hf⟩ := hso.arena.node h ent hent
      have hs := (hwf2.span h ent hent).2
      have h3 := three_le_units ent.node
      refine ⟨?_, ConLecheX86.Prove.Store.fieldsOK2_of_eq
        (fun m hm => hag m (by delta ConLecheX86.Model.Handle at *; omega)) hf⟩
      rw [retopSt_store, ConLecheX86.Link.restrict_resBit, hK, Bool.true_and]
      have e : ConLecheX86.Prove.Store.hdrAt (x.img.us ++ wt) h = ConLecheX86.Prove.Store.hdrAt x.img.us h := by
        unfold ConLecheX86.Prove.Store.hdrAt
        rw [hag h (by delta ConLecheX86.Model.Handle at *; omega)]
      show ConLecheX86.Prove.Store.HdrOK (ConLecheX86.Prove.Store.hdrAt (x.img.us ++ wt) h) ent.node ent.hdr _
      rw [e]
      exact hh
    · exact absurd hent (by simp)
  ·
    intro h ent hent
    rw [retopSt_store, ConLecheX86.Link.restrict_nodes] at hent
    split at hent
    · exact ConLecheX86.Prove.Store.fvr_frame hwf
        (fun g eg hg => hag g (hwf.lt_top hg)) hent (hso.arena.fvr h ent hent)
    · exact absurd hent (by simp)
  ·
    rw [retopSt_store, ConLecheX86.Link.restrict_top]
    show scrBase x.img.top = scrBase σ.core.store.top
    rw [hso.top]
  ·
    have hfit := hR.tier
    have hz := hR.zunit
    rw [hso.top] at hz
    have hz26 := ConLecheX86.F2.Flush.Tiers.zoneU_ge
    simp only [tierOkSm, scrBase, ConLecheX86.F2.Flush.Tiers.R0CAP16.C_PROMO_Z] at hfit hz26
    refine ⟨hz, ?_, fun _ _ => ?_⟩
    · rw [hlenA]
      show σ.core.store.top + 3 ≤ M.arenaWords
      omega
    · have hz1 := hR.zunit1
      rw [hso.top] at hz1
      show ((x.img.us ++ wt).getD (σ.core.store.top + 1) 0).toNat % 256 = 0
      rw [hz1]; rfl
  ·
    obtain ⟨hb, hg, hp⟩ := hR.rep.2.1
    exact ⟨bvar_retop hn hb, gen_retop hn hg,
      payload2_retop hn (ConLecheX86.F2.Prove.Store.GenChunkMk.PayloadOK2.of_agree hwf2 hp hag)⟩
  ·
    intro hW
    obtain ⟨⟨hS, _, ht1, ht2, ht3, hfw, hkw⟩, h2, h3, h4⟩ := hacc hW
    have hfl : x.img.fl ≤ M.arenaLimit := by
      rw [← hlen]
      exact Nat.le_trans hso.floor (hso.top ▸ htop)
    refine ⟨⟨hS, ?_, ht1, ht2, ht3, ?_, hkw⟩, h2, h3, h4⟩
    · show RdOK B (4 * (x.img.us ++ wt).length)
      rw [hlenA, hW.2]
      exact hW.1.1.sub M.arena (4 * M.arenaWords) hend
    · show WrOK (B + BitVec.ofNat 64 (4 * x.img.fl)) (4 * ((x.img.us ++ wt).length - x.img.fl))
      have hwt := hW.1.2.2.2.2.2
      rw [hlen] at hfw
      rw [hlenA, show 4 * (M.arenaWords - x.img.fl) = 4 * (M.arenaLimit - x.img.fl) + 4 * (M.arenaWords - M.arenaLimit) by have := hR.limit; omega]
      refine wrOK_append hfw ?_
      rw [hW.2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show M.arena + (4 * x.img.fl + 4 * (M.arenaLimit - x.img.fl)) = M.arena + 4 * M.arenaLimit by omega]
      exact hwt

theorem retopBAt (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState) :
    RetopBAt M L2 rd room cap preB ini := by
  intro σ x wt hR
  have hfe : fvW (retopSt M.arenaWords σ) = fvW σ := by
    unfold fvW retopSt
    dsimp only
  rw [hfe, movedImg_eq, retopSt_store]
  have hso := hR.rep.1
  have hwf2 := hso.wf2
  have htop : σ.core.store.top ≤ x.img.us.length := by rw [hso.arena.len]; exact hwf2.top_le
  exact envOKW_retop hR.rep.2.2.1 hwf2 _ _ (fun j d hj => getD_app2 d (Nat.lt_of_lt_of_le hj htop))

theorem retopCAt (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState) :
    RetopCAt M L2 rd room cap preB ini := by
  intro σ x wt hR
  have hso := hR.rep.1
  have hwf2 := hso.wf2
  have hwf := hso.wf
  have htop : σ.core.store.top ≤ x.img.us.length := by rw [hso.arena.len]; exact hwf2.top_le
  have hag : ∀ j, j < σ.rs.store.top → (movedImg M x wt).img.us.getD j 0#32 = x.img.us.getD j 0#32 := by
    intro j hj
    rw [movedImg_eq]
    exact getD_app2 _ (Nat.lt_of_lt_of_le hj htop)
  rw [retopSt_stWith]
  exact retopC_at hR.rep.2.2.2.1 hR.rep.2.2.2.2.1 hwf2 (fun g => ConLecheX86.Link.retop_node? hwf _ _ g)
    (fun g => retop_entries hwf _ _ g) rfl hag

theorem retopDAt (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState) :
    RetopDAt M L2 rd room cap preB ini := by
  intro σ x wt hR
  have hfe : fvW (retopSt M.arenaWords σ) = fvW σ := by
    unfold fvW retopSt
    dsimp only
  have hst : (retopSt M.arenaWords σ).rs =
      { σ.core with
        store := (σ.core.store.restrict (fun g => decide (g < σ.core.store.top)) (scrBase σ.core.store.top)
          M.arenaWords) } := by
    show (retopSt M.arenaWords σ).core = _
    unfold retopSt
    dsimp only
  have hk : (movedImg M x wt).kept = x.kept := by
    unfold movedImg
    dsimp only
  rw [hk, hfe, hst]
  exact keptMore_retop (scrBase σ.core.store.top) M.arenaWords hR.rep.1.wf2.toWF hR.rep.2.2.2.2.2

theorem pureRetop_smallAt (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState) : PureRetopAt M L2 rd room cap preB ini :=
  ⟨retopAAt M L2 rd room cap preB ini, retopBAt M L2 rd room cap preB ini, retopCAt M L2 rd room cap preB ini,
    retopDAt M L2 rd room cap preB ini⟩

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
