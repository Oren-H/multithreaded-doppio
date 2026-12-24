import ConLecheX86.F2.Prove.F5c.LiftCvalM
import ConLecheX86.Hand.Lx.LiftCtyX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.F2.Prove.Kept (cvalRead)
open ConLecheX86.F2.Prove.F5c.Lift.Cty (keptW')
open ConLecheX86.Prove.F5c.Lift.Cval (defnVal_some)
open ConLecheX86.F2.Prove.F5c.Lift.Cval (keptOKW_putV)
open ConLecheX86.Prove.F5c.CtAt (defnVal)
open ConLecheX86.F2.Prove.F5c.Lift.Facts (keptMore_step)
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets namesDec_of_mem ext_res freshFor_shape cvPutS_live
  levels_decode viewE_of_decodeE constValAtFH_hit BvarOK.res XRel.congr PairRel.congr SideRel.congr)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.F5c.Lift.CvalM (withLitM keptMore_stepM frameM mem_eqM ximgM meets_of_withLitM)
open ConLecheX86.Hand.Lx (LxOK NaOK LxCells LxAcc lxWordsN)
open ConLecheX86.Hand.Lx.CtAtX (CtArgsX CtMemX ctAtCX cvalAtCX)
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.F5c.Lift.Cty.LX (ghostX)

namespace ConLecheX86.F2.Prove.F5c.Lift.CvalM.LX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

variable [XHost]

/-! ## The memory with LX, at the map -/

/-- The frame of the native call with LX at the map: `Lift.CvalM.frameM` with the kept memo field's cells other
than LX's. -/
def frameMX (M : LMap) (S : BitVec 64) (hs : List (BitVec 32)) (kp : ConLecheX86.F2.Prove.View.KeptW) (e : Bool) :
    SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗ Kept.XCells S kp.x ∗ Kept.PairCells S kp.p ∗
    Kept.LGCells S kp.l ∗
    Kept.DCells S View.oRuleB View.oRuleM View.oRuleS kp.rule ∗
    Kept.DCells S View.oLeqvB View.oLeqvM View.oLeqvS kp.leqv ∗ TowerCell S e ∗
    ((S + 448#64) ↦₆₄ kp.irTop) ∗ ((S + 456#64) ↦₆₄ kp.irK) ∗ ((S + 464#64) ↦₃₂ kp.irOne) ∗
    ((S + 472#64) ↦₆₄ kp.ilTop) ∗ ((S + 480#64) ↦₆₄ kp.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) kp.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S kp.bt kp.bf ∗ kp.lbvI.cells S ∗
    T1MCells S kp.t1m ∗ T2MCells S kp.t2m ∗ ((S + 3840#64) ↦₆₄ kp.irK48) ∗
    ConLecheX86.F2.Prove.Kept.MemoTable.tblCells S kp.mem ∗ ((S + 640#64) ↦₆₄ kp.mem.zmask) ∗
    FrLpu.cells S kp.mem.fr.lpu ∗ FrWsc.cells S kp.mem.fr.wsc ∗ FrLlq.cells S kp.mem.fr.llq ∗
    FrPwm.cells S kp.mem.fr.pwm ∗ FrXs.cells S kp.mem.fr.xs ∗ FrCtx.cells S kp.mem.fr.ctx ∗ FrAsk.cells S kp.mem.fr.ask ∗ FrHome.cells S kp.mem.fr.home ∗ FrLater.cells S kp.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ kp.mem.fr.len)

/-- **The knot's memory at the map is the native's with LX and the frame**: `Lift.CvalM.mem_eqM` with LX's
cells beside `CtMem` and the cells' `Tie` beside the frame. -/
theorem mem_eqMX (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (P : Store → StoreImg2 → StoreTImg → Prop)
    (S B r lim lo : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (φ : Nat) (e : Bool)
    (st : Store) (fe : EnvV) (k n us : Handle) :
    (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x ∗ KnotWords S lim φ e ∗ emp ∗
        memRegion lo (r.toNat - lo.toNat)) =
      ((CtMem (⟨st, x.img, x.tv, fe, x.env, φ, x.kept.lr, x.kept.walk, x.kept.wb, x.kept.gen, lim, lo, k, n, us⟩ :
          CtArgs (ConLecheX86.F2.Prove.F5c.Lift.NV.tv P)) B S r x.img x.tv φ x.kept.gen x.kept.walk ∗
          LxCells S (FrLx.lxBase S) x.kept.mem.fr.lx.lxws) ∗
        (frameMX M S x.hs x.kept e ∗ ⌜FrLx.Tie S x.kept.mem.fr.lx⌝)) := by
  rw [mem_eqM M L P S B r lim lo x φ e st fe k n us]
  simp only [frameM, frameMX, ConLecheX86.F2.Prove.View.irTailW, ConLecheX86.F2.Prove.Kept.MemoTable.tblAll,
    ConLecheX86.F2.Prove.Kept.MemoTable.tblRest, ConLecheX86.F2.Prove.Kept.MemoTable.frCells, FrLx.cells]
  ac_rfl

/-- The knot image after a call with LX at the map: `Lift.CvalM.ximgM` with LX's words `lxws'` at LX's base. -/
def ximgXM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (S : BitVec 64)
    (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (img' : StoreImg2) (vi' : StoreTImg)
    (gen' : BitVec 32) (ws' lxws' : List (BitVec 64)) : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', x.env, ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.keptX S x.kept gen' ws' lxws', x.hs⟩

omit [XHost] in
/-- A call of `const_ty_at` or `const_val_at` declares nothing. -/
theorem decl_ofPost {V : Tables2} {o : Nat} {read : List (BitVec 32) → Nat → Nat} {pick : CInfoH → Option Handle} {x : CtArgs V} {S : BitVec 64} {rax : Nat} {st' : Store}
    {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)} {gen' : BitVec 32} {f' : Nat} (h : CtPost o read pick x S rax st' img' vi' ws' gen' f') :
    st'.decl = x.st.decl := by
  obtain ⟨-, -, -, hif⟩ := h
  split at hif
  · rw [hif.2.1]
  · obtain ⟨c, tm, usL, st1, img1, -, -, -, -, -, -, -, -, -, hss, hput⟩ := hif
    have hp := hput
    unfold ConLecheX86.F2.Prove.Kept.CtPut.Post at hp
    split at hp
    · obtain ⟨img2, hfs, -⟩ := hp
      rw [ConLecheX86.Prove.Kept.Fresh.freshStore_res hfs]; exact hss.2.2.1
    · rw [hp.1]; exact hss.2.2.1

/-- **The knot's clause at the map, at the image with LX's words left**: from the clause at `ximgM` and `LxOK`, `NaOK`
at the store. -/
theorem krep_swapXM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {fe : EnvV} {S : BitVec 64}
    {x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)} {img' : StoreImg2} {vi' : StoreTImg}
    {gen' : BitVec 32} {ws' lxws' : List (BitVec 64)} {σ' : RState}
    (h : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe (ximgM M L x img' vi' gen' ws') σ')
    (hlx : LxOK σ'.store (FrLx.lxBase S) lxws') (hna : NaOK (FrLx.nmOf fe.base σ'.store) (FrLx.lxBase S) lxws') :
    KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe (ximgXM M L S x img' vi' gen' ws' lxws') σ' := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  have r5' : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img' (keptW' x.kept gen' ws') σ' := r5
  have hof : FrLx.OK fe σ' ⟨lxws', FrLx.lxBase S⟩ := FrLx.OK.of_lx hlx r1.wf2 hna
  exact ⟨r1, r2, r3, r4, ⟨{ r5'.1 with }, { r5'.2 with mem := ⟨r5'.2.mem.1, r5'.2.mem.2.1, hof, r5'.2.mem.2.2.2⟩ }⟩⟩

/-- The geometry at the map, at the image with LX's words left, is the geometry at `ximgM` (LX's `Same` is
`True`). -/
theorem kgeom_swapXM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {S : BitVec 64}
    {x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)} {img' : StoreImg2} {vi' : StoreTImg}
    {gen' : BitVec 32} {ws' lxws' : List (BitVec 64)}
    (h : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) x (ximgM M L x img' vi' gen' ws')) :
    KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) x (ximgXM M L S x img' vi' gen' ws' lxws') := h

/-! ## The model side -/

/-- **The model side of the lift, with the store after**: what the native post says gives the model's run of
`constValAtFH`, the answer's liveness, EQUAL STATE at the image after, the geometry and the store's growth. -/
theorem coreMS (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop}
    (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P)
    (a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) CK) {n us : Handle}
    (hv : a.σ.store.viewE? a.a.k = some (.const n us)) (hrep : KRep
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.fe a.x a.σ)
    (hl0 : a.x.kept.lr.getLsbD 0 = a.σ.store.natRes)
    (hl1 : (a.x.kept.lr.getLsbD 1, a.x.kept.lr.getLsbD 2) = a.σ.store.strRes) (hlim : a.lo.toNat + cStackSlack ≤ a.lim.toNat)
    {S : BitVec 64} {rax : Nat} {st' : Store} {img' : StoreImg2} {vi' : StoreTImg} {ws' : List (BitVec 64)}
    {gen' : BitVec 32} {f' : Nat}
    (hP : CtPost 4 cvalRead defnVal (ghost (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us) S rax st'
      img' vi' ws' gen' f') :
    ∃ σ' : RState, constValAtFH a.fe (M3c.constValMissHF2 a.fe) a.a.k a.σ = .ok (rax, σ') ∧ LiveE σ'.store rax ∧
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.fe (ximgM M L a.x img' vi' gen' ws') σ' ∧
      KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.x
          (ximgM M L a.x img' vi' gen' ws') ∧ a.σ.store.Ext σ'.store ∧
      ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img img' ∧ σ'.store = st' := by
  obtain ⟨hok, htok, henvW, hh, hk⟩ := hrep
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have henv := henvW.rep
  obtain ⟨-, hwl, hst, hif⟩ := hP
  dsimp only [ghost] at hif
  have hnode : a.σ.store.node? a.a.k = some (.e (.const n us)) := ConLecheX86.Link.node?_of_viewE hv
  have hC : View.IsConstN a.σ.store a.a.k := ⟨n, us, hnode⟩
  have hty := (ConLecheX86.F2.Compose.LinkF8.Ct.t89_iff.mp hk.1.t89).val a.a.k hC
  have hkg : ∀ (g : BitVec 32) (w : List (BitVec 64)), w.length = Walk.aWords →
      ConLecheX86.F2.Prove.View.keptGeomW a.x.kept (keptW' a.x.kept g w) := fun g w hw =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw.trans hk.1.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩
  by_cases h0 : cvalRead a.x.img.us a.a.k ≠ 0
  ·
    replace hif := Eq.mp (if_pos h0) hif
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hif
    have hget : a.σ.constVal.get? a.a.k = some (cvalRead a.x.img.us a.a.k) := by
      rw [hty, ConLecheX86.Prove.Kept.dec32_def, if_neg h0]
    refine ⟨a.σ, constValAtFH_hit hget, hk.2.liveT89 _ _ (Or.inr hget), ⟨hok, htok, henvW, hh, ?_⟩,
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, hkg _ _ hwl⟩, Store.Ext.refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_eq _ _ _, rfl⟩
    exact ⟨⟨hk.1.krel, hk.1.t89, hk.1.t11, hk.1.side, hk.1.leqvVals, hk.1.inst, hwl, hst, hk.1.lrel, hk.1.lbound, hk.1.hbound,
        hk.1.lbvLen, hk.1.lbvFit, hk.1.lbvOK, hk.1.geom⟩,
      { hk.2 with }⟩
  ·
    replace hif := Eq.mp (if_neg h0) hif
    have h00 : cvalRead a.x.img.us a.a.k = 0 := Decidable.of_not_not h0
    have hnone : a.σ.constVal.get? a.a.k = none := by rw [hty, h00]; rfl
    obtain ⟨c, tm, usL, st1, img1, hfnd, htm, hl, hrun, hr0, hr32, hok1, htok1, -, hss, hput⟩ := hif
    replace htok1 : storeT2.ok st1 img1 vi' ∧ ConLecheX86.F2.Prove.View.wTGeom a.x.tv vi' := hF.leave htok1
    obtain ⟨cvF2, hint, rfl⟩ := defnVal_some htm
    have hwf := hok.wf
    have hd : (a.σ.store.decodeE a.a.k).isSome := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
    have hks := namesDec_of_mem fun _ hp => henvW.decs.lps hfnd hp
    obtain ⟨-, hgr, hdr⟩ := ilp_grows hwf (Option.isSome_iff_exists.mp (henvW.decs.val hfnd rfl)) hks
        (levels_decode hwf hv hd hl) hrun
    have hx1 : a.σ.store.Ext st1 := hgr.ext
    have henv1 : ConLecheX86.F2.Prove.View.wEnvOK a.fe st1 img1 a.x.env := L.env_step henvW hok hx1 hss
    have hk1 : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe img1 a.x.kept { a.σ with store := st1 } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hk hok hx1 hss
    have hnode1 : st1.node? a.a.k = some (.e (.const n us)) := hx1.node? hnode
    have hdk1 : (st1.decodeE a.a.k).isSome := by
      obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hd
      rw [ConLecheX86.Link.decodeE_ext hx1 hE']; rfl
    have hfok : ConLecheX86.F2.Prove.Kept.CtPut.FreshOK (putArgs (ghost
        (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us) st1 img1 rax).fx := by
      refine ⟨hok1, hdk1, ?_, ?_, ?_, fun hb => nameOK_of_rep henv1.rep hb, ?_⟩
      · show BitVec.ofNat 64 a.x.env.n = 0#64 ↔ a.fe.ovl = []
        exact ovl_iff henv
      · show a.x.kept.lr.getLsbD 0 = st1.natRes
        rw [hgr.natRes]; exact hl0
      · show (a.x.kept.lr.getLsbD 1, a.x.kept.lr.getLsbD 2) = st1.strRes
        rw [hgr.strRes]; exact hl1
      · show a.lo.toNat + 16 ≤ a.lim.toNat
        have : cStackSlack = 331776 := rfl
        lia
    obtain ⟨s1, hfr, hst1, h89⟩ := ConLecheX86.F2.Compose.LinkF8.Ct.link_ctval_put_t89 (s := { a.σ with store := st1 })
      hk1.1.t89 rfl hfok rfl ⟨n, us, hnode1⟩ (k3_lt hok1 hnode1) (Nat.pos_iff_ne_zero.mp hr0) hr32 hput
    obtain ⟨hok', ⟨r, hr⟩, hws, himg'⟩ :=
      post_facts (by decide) (x := putArgs (ghost (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us) st1 img1 rax) hok1
          hnode1 rfl
        hput
    replace hr : st' = { st1 with res := r } := hr
    replace hfr : ({ a.σ with store := st1 } : RState).freshFor a.fe a.a.k = some s1 := hfr
    replace hst1 : (ConLecheX86.Compose.LinkF8.cvPutS s1 a.a.k rax).store = st' := hst1
    replace h89 : ConLecheX86.F2.Prove.View.T89Rel (ConLecheX86.Compose.LinkF8.cvPutS s1 a.a.k rax) img'.us := h89
    replace hws : WStep st1 a.a.k img1.us img'.us := hws
    replace himg' : img' = { img1 with us := img'.us } := himg'
    obtain ⟨m, hm, hmget⟩ := cvPutS_live s1 a.a.k rax
    have hs1 := freshFor_shape hfr
    have hstore : s1.store = { st1 with res := r } := by
      rw [← hr, ← hst1, hm]
    have hσ' : ConLecheX86.Compose.LinkF8.cvPutS s1 a.a.k rax =
        { a.σ with store := { st1 with res := r }, constVal := m } := by
      rw [hm, hs1, hstore]
    have hgeom : Geom a.x.img img' := by
      obtain ⟨gl, -, gt, gtabs, gkeep⟩ := hss.1
      rw [himg']
      exact ⟨hws.len.trans gl, gt, gtabs, gkeep⟩
    rw [hσ'] at h89
    have hlive1 : LiveE st1 rax := viewE_of_decodeE hdr
    have hcv := congrArg RState.constVal hs1
    have h89' : ∀ h w, ((a.σ.constTy.get? h = some w ∧ w ≠ 1) ∨ m.get? h = some w) →
        ((a.σ.constTy.get? h = some w ∧ w ≠ 1) ∨ a.σ.constVal.get? h = some w) ∨ LiveE { st1 with res := r } w := by
      intro h w hw
      rcases hw with hw | hw
      · exact Or.inl (Or.inl hw)
      · rcases hmget h w hw with ho | hw'
        · rw [hcv] at ho; exact Or.inl (Or.inr ho)
        · rw [hw']; exact Or.inr (LiveE.ext (ext_res st1 r) hlive1)
    have hRB : ConLecheX86.Prove.View.RBase { st1 with res := r } a.fe := by
      have h := ConLecheX86.Prove.View.RBase.freshFor hok1.wf hk1.2.res rfl rfl hdk1 hfr
      rw [hstore] at h; exact h
    refine ⟨ConLecheX86.Compose.LinkF8.cvPutS s1 a.a.k rax, constValAtFH_miss hnone hv hfnd hl hrun hfr, ?_, ?_,
      ⟨hgeom, htok1.2, rfl, rfl, hkg _ _ hwl⟩, ?_, ?_, ?_⟩
    · have hl1' : (st1.viewE? rax).isSome := viewE_of_decodeE hdr
      rw [hσ']; exact hl1'
    · rw [hσ']
      refine ⟨by rw [← hr]; exact hok',
        ⟨BvarOK.res htok1.1.1 r, ConLecheX86.F2.Prove.F5c.Lift.Facts.GenOKx.res htok1.1.2.1 r,
            PayloadOK2.step htok1.1.2.2 hnode1 hws r⟩,
        envOKW_put henv1 hok1.wf2 hws r, L.h_step hh (Store.Ext.trans hx1 (ext_res st1 r)), ?_⟩
      exact ⟨keptOKW_putV (σ := { a.σ with store := st1 }) r m hk1.1 hws h89 rfl rfl rfl rfl hwl hst hok1.wf2,
        keptMore_stepM M hk1.2 (fun _ => rfl) (ext_res st1 r) rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl h89' rfl
          ⟨rfl, rfl, rfl⟩ hRB hok1.wf⟩
    · rw [hσ']
      exact Store.Ext.trans hx1 ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩
    ·
      rw [hσ']
      have hoff := ConLecheX86.F2.Prove.F5c.Lift.Cty.post_offKeep (by decide)
        (x := putArgs (ghost (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us) st1 img1 rax) hnode1 hput
      exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hx1 (ext_res st1 r)
        (ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old)
        (ConLecheX86.F2.Prove.F7.KPadsKept.of_cover fun u hu => hoff u hu)
    · rw [hσ']; exact hr.symm

/-! ## The lift -/

theorem cvalKXL_of_nativeGM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop}
    (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P)
    (hn : ∀ i0, (cvalAtCX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))).Meets 0 (Kraken.Labels.label! "const_val_at")) :
    (withLitM M L (constValAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))).Meets 0
        (Kraken.Labels.label! "const_val_at") := by
  refine Contract.Meets.refine
    (sigmaC_meets (c := fun i0 => cvalAtCX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))) hn) ?_
  rintro a t m R ⟨⟨hr14, hr15, ⟨hrdi, n, us, hv⟩, hrep, -, hφ, hlim, hneed⟩, hl0, hl1⟩ ⟨hka, -, hsa⟩ hmem
  have hrep0 := hrep
  obtain ⟨hok, htok, henvW, -, hk⟩ := hrep0
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have henv := henvW.rep
  obtain ⟨hsA, htA, heA, -, hkA⟩ := hka
  have hmA : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc a.S a.x.kept.mem := hkA.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hxA : FrLx.Acc a.S a.x.kept.mem.fr.lx := hmA.2.2.1
  have hfx : FrLx.OK a.fe a.σ a.x.kept.mem.fr.lx := hk.2.mem.2.2.1
  have hmeq := mem_eqMX M L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo a.x a.φ a.e a.σ.store a.fe a.a.k n
      us
  have htie : FrLx.Tie a.S a.x.kept.mem.fr.lx :=
    ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.pure_of_sat (Satisfies.mono (sepConj_mono_left (Entails.of_eq hmeq)) hmem)
  have hlxOK : LxOK a.σ.store (FrLx.lxBase a.S) a.x.kept.mem.fr.lx.lxws := FrLx.OK.lx hfx htie hok.wf2
  refine ⟨⟨a.x.tv, ghostX (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us⟩,
    frameMX M a.S a.x.hs a.x.kept a.e ∗ ⌜FrLx.Tie a.S a.x.kept.mem.fr.lx⌝, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  ·
    show _ ⊢ CtMemX _ t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec t.noMem.regs.rsp.toBitVec _ _ _ _ _ _ ∗ _
    rw [hr14, hr15]
    exact Entails.of_eq hmeq
  ·
    have hf : a.φ < 2 ^ 64 := by
      have : fuelTop = 4611686018427387904 := rfl
      lia
    refine ⟨⟨⟨hok, hF.enter htok henvW.decls, henv, hv, ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv, hf, hl0,
      hl1, fun hb => nameOK_of_rep henv hb, hk.1.walkLen, hk.2.wfit, hk.1.stamps⟩, ⟨hlxOK, FrLx.OK.na hfx htie⟩,
      ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.lxb_fit hxA.2⟩, hrdi, ?_, hlim, hneed⟩
    intro c tm hc htm
    obtain ⟨cvF2, hint, rfl⟩ := defnVal_some htm
    exact henvW.decs.val hc rfl
  ·
    refine ⟨⟨?_, ?_, heA, ?_, hsa⟩, ?_⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
    · have := hkA.2.2.2.2.2
      show WrOK a.x.kept.wb (8 * Walk.aWords)
      rw [← hk.1.walkLen]; first | exact this.1 | exact this
    · show LxAcc t.noMem.regs.r14.toBitVec (FrLx.lxBase a.S)
      rw [hr14]; exact hxA.1
  ·
    intro s
    simp only [sigmaC, cvalAtCX, ctAtCX, withLitM, constValAtK, ConLecheX86.F2.Prove.F7.rmC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun f' =>
        Entails.sepExists_elim fun lxws' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hPX => ?_)
    obtain ⟨hP, hlx', hna'⟩ := hPX
    obtain ⟨σ', hrun, hlive, hrep', hgeom, hext, hpk, hst⟩ := coreMS M L hF a hv hrep hl0 hl1 hlim hP
    have hlx : LxOK σ'.store (FrLx.lxBase a.S) lxws' := by rw [hst]; exact hlx'
    have hdl : σ'.store.decl = a.σ.store.decl := by rw [hst]; exact decl_ofPost hP
    have hna : NaOK (FrLx.nmOf a.fe.base σ'.store) (FrLx.lxBase a.S) lxws' :=
      hna'.mono (FrLx.nmOf_ext hext.nodes fun n _ => congrArg (fun d => d.getD n 0) hdl)
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right σ' (Entails.sepExists_right
      (ximgXM M L a.S a.x img' vi' gen' ws' lxws') (Entails.sepExists_right f' ?_)))
    refine Entails.pure_right ⟨hrun, ⟨rfl, hlive⟩, krep_swapXM M L hrep' hlx hna, kgeom_swapXM M L hgeom, hext, hP.1,
        hpk⟩ ?_
    rw [hr14, hr15]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right
      (ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.pure_swap (ψ := FrLx.Tie a.S ⟨lxws', FrLx.lxBase a.S⟩)
        (FrLx.Tie.base a.S lxws')))) ?_
    exact Entails.of_eq (mem_eqMX M L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo
      (ximgXM M L a.S a.x img' vi' gen' ws' lxws') f' a.e st' a.fe a.a.k n us).symm

theorem cvalKXL_of_native_dwM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hn : ∀ i0, (cvalAtCX (F2.Compose.Bridge.dwT (F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "const_val_at")) :
    (withLitM M L (constValAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))).Meets 0
        (Kraken.Labels.label! "const_val_at") :=
  cvalKXL_of_nativeGM M L ConLecheX86.F2.Prove.F5c.Lift.NV.fit_d hn

theorem cvalKX_plain_dwM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hn : ∀ i0, (cvalAtCX (F2.Compose.Bridge.dwT (F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "const_val_at")) :
    (constValAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).Meets 0 (Kraken.Labels.label! "const_val_at") :=
  meets_of_withLitM
    (fun _ _ h => (F2.Prove.View.litResOK_iff _ _).mp h.2.2.2.1.2.2.2.2.2.lit.2)
    (cvalKXL_of_native_dwM M L hn)

end ConLecheX86.F2.Prove.F5c.Lift.CvalM.LX
