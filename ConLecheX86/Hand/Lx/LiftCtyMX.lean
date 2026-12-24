import ConLecheX86.F2.Prove.F5c.LiftCty
import ConLecheX86.Hand.Lx.LiftCvalMX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.F2.Prove.Kept (ctyRead)
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets namesDec_of_mem ext_res freshFor_shape ctPutS_live
  levels_decode viewE_of_decodeE constTyAtFH_hit constValAtFH_hit BvarOK.res)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F5c.Lift.CvalM (withLitM ximgM meets_of_withLitM)
open ConLecheX86.Hand.Lx (LxOK NaOK LxCells LxAcc lxWordsN)
open ConLecheX86.Hand.Lx.CtAtX (CtArgsX CtMemX ctAtCX ctyAtCX ctyHeld ctyHeld_none ctyHeld_some ctyHeld_eq_zero)
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.F5c.Lift.Cty.LX (ghostX)
open ConLecheX86.F2.Prove.F5c.Lift.CvalM.LX (frameMX mem_eqMX ximgXM krep_swapXM kgeom_swapXM decl_ofPost)

namespace ConLecheX86.F2.Prove.F5c.Lift.CtyM.LX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift
open ConLecheX86.F2.Prove.F5c.Lift.Cty (keptW')

variable [XHost]

/-! ## The model side -/

/-- **The model side of the lift, with the store after**: what the native post says gives the model's run of
`constTyAtFH`, the answer's liveness, EQUAL STATE at the image after, the geometry and the store's growth. -/
theorem coreMS (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : WholeLaws L2) {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop}
    (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P)
    (a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) CK) {n us : Handle}
    (hv : a.σ.store.viewE? a.a.k = some (.const n us)) (hrep : KRep
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.fe a.x a.σ)
    (hl0 : a.x.kept.lr.getLsbD 0 = a.σ.store.natRes)
    (hl1 : (a.x.kept.lr.getLsbD 1, a.x.kept.lr.getLsbD 2) = a.σ.store.strRes) (hlim : a.lo.toNat + cStackSlack ≤ a.lim.toNat)
    {S : BitVec 64} {rax : Nat} {st' : Store} {img' : StoreImg2} {vi' : StoreTImg} {ws' : List (BitVec 64)}
    {gen' : BitVec 32} {f' : Nat}
    (hP : CtPost 0 ctyHeld (fun c => some c.cv.type) (ghost (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us) S
      rax st' img' vi' ws' gen' f') :
    ∃ σ' : RState, constTyAtFH a.fe (constTyComputeF2 a.fe) a.a.k a.σ = .ok (rax, σ') ∧ LiveE σ'.store rax ∧
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.fe
          (ConLecheX86.F2.Prove.F5c.Lift.CvalM.ximgM M L a.x img' vi' gen' ws') σ' ∧
      KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.x
          (ConLecheX86.F2.Prove.F5c.Lift.CvalM.ximgM M L a.x img' vi' gen' ws') ∧ a.σ.store.Ext σ'.store ∧
      ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img img' ∧ σ'.store = st' := by
  obtain ⟨hok, htok, henvW, hh, hk⟩ := hrep
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have henv := henvW.rep
  obtain ⟨-, hwl, hst, hif⟩ := hP
  dsimp only [ghost] at hif
  have hnode : a.σ.store.node? a.a.k = some (.e (.const n us)) := ConLecheX86.Link.node?_of_viewE hv
  have hC : View.IsConstN a.σ.store a.a.k := ⟨n, us, hnode⟩
  have hty := (ConLecheX86.F2.Compose.LinkF8.Ct.t89_iff.mp hk.1.t89).ty a.a.k hC
  have hkg : ∀ (g : BitVec 32) (w : List (BitVec 64)), w.length = Walk.aWords →
      ConLecheX86.F2.Prove.View.keptGeomW a.x.kept (keptW' a.x.kept g w) := fun g w hw =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw.trans hk.1.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩
  by_cases h0 : ctyHeld a.x.img.us a.a.k ≠ 0
  ·
    replace hif := Eq.mp (if_pos h0) hif
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hif
    have h1 : 1 < ctyRead a.x.img.us a.a.k := Nat.lt_of_not_le fun hle => h0 (ctyHeld_none hle)
    have hget : a.σ.constTy.get? a.a.k = some (ctyHeld a.x.img.us a.a.k) := by
      rw [hty, ConLecheX86.Prove.Kept.dec32_def, if_neg (by omega), ctyHeld_some h1]
    rw [← ctyHeld_some h1] at h1
    refine ⟨a.σ, constTyAtFH_hit hget h1, hk.2.liveT89 _ _ (Or.inl ⟨hget, Nat.ne_of_gt h1⟩), ⟨hok, htok, henvW, hh, ?_⟩,
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, hkg _ _ hwl⟩, Store.Ext.refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_eq _ _ _, rfl⟩
    exact ⟨⟨hk.1.krel, hk.1.t89, hk.1.t11, hk.1.side, hk.1.leqvVals, hk.1.inst, hwl, hst, hk.1.lrel, hk.1.lbound, hk.1.hbound,
        hk.1.lbvLen, hk.1.lbvFit, hk.1.lbvOK, hk.1.geom⟩,
      { hk.2 with }⟩
  ·
    replace hif := Eq.mp (if_neg h0) hif
    have h00 : ctyRead a.x.img.us a.a.k ≤ 1 := ctyHeld_eq_zero.mp (Decidable.of_not_not h0)
    have hnone : ∀ v, a.σ.constTy.get? a.a.k = some v → v ≤ 1 := fun v hv => by
      rw [hty, ConLecheX86.Prove.Kept.dec32_def] at hv
      split at hv
      · cases hv
      · cases hv; exact h00
    obtain ⟨c, tm, usL, st1, img1, hfnd, htm, hl, hrun, hr0, hr32, hok1, htok1, -, hss, hput⟩ := hif
    replace htok1 : storeT2.ok st1 img1 vi' ∧ ConLecheX86.F2.Prove.View.wTGeom a.x.tv vi' := hF.leave htok1
    cases htm
    have hwf := hok.wf
    have hd : (a.σ.store.decodeE a.a.k).isSome := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
    have hE := Option.isSome_iff_exists.mp (henvW.types n c hfnd)
    have hks := namesDec_of_mem fun _ hp => henvW.decs.lps hfnd hp
    obtain ⟨-, hgr, hdr⟩ := ilp_grows hwf hE hks (levels_decode hwf hv hd hl) hrun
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
        omega
    obtain ⟨s1, hfr, hst1, h89⟩ := ConLecheX86.F2.Compose.LinkF8.Ct.link_ctty_put_t89 (s := { a.σ with store := st1 })
      hk1.1.t89 rfl hfok rfl ⟨n, us, hnode1⟩ (k3_lt hok1 hnode1) (Nat.pos_iff_ne_zero.mp hr0) hr32 hput
    obtain ⟨hok', ⟨r, hr⟩, hws, himg'⟩ :=
      post_facts (by decide) (x := putArgs (ghost (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us) st1 img1 rax) hok1
          hnode1 rfl
        hput
    replace hr : st' = { st1 with res := r } := hr
    replace hfr : ({ a.σ with store := st1 } : RState).freshFor a.fe a.a.k = some s1 := hfr
    replace hst1 : (ConLecheX86.Compose.LinkF8.ctPutS s1 a.a.k rax).store = st' := hst1
    replace h89 : ConLecheX86.F2.Prove.View.T89Rel (ConLecheX86.Compose.LinkF8.ctPutS s1 a.a.k rax) img'.us := h89
    replace hws : WStep st1 a.a.k img1.us img'.us := hws
    replace himg' : img' = { img1 with us := img'.us } := himg'
    obtain ⟨m, hm, hmget⟩ := ctPutS_live s1 a.a.k rax
    have hs1 := freshFor_shape hfr
    have hstore : s1.store = { st1 with res := r } := by
      rw [← hr, ← hst1, hm]
    have hσ' : ConLecheX86.Compose.LinkF8.ctPutS s1 a.a.k rax =
        { a.σ with store := { st1 with res := r }, constTy := m } := by
      rw [hm, hs1, hstore]
    have hgeom : Geom a.x.img img' := by
      obtain ⟨gl, -, gt, gtabs, gkeep⟩ := hss.1
      rw [himg']
      exact ⟨hws.len.trans gl, gt, gtabs, gkeep⟩
    rw [hσ'] at h89
    have hlive1 : LiveE st1 rax := viewE_of_decodeE hdr
    have hct := congrArg RState.constTy hs1
    have h89' : ∀ h w, ((m.get? h = some w ∧ w ≠ 1) ∨ a.σ.constVal.get? h = some w) →
        ((a.σ.constTy.get? h = some w ∧ w ≠ 1) ∨ a.σ.constVal.get? h = some w) ∨ LiveE { st1 with res := r } w := by
      intro h w hw
      rcases hw with ⟨hw, hw1⟩ | hw
      · rcases hmget h w hw with ho | hw'
        · rw [hct] at ho; exact Or.inl (Or.inl ⟨ho, hw1⟩)
        · rw [hw']; exact Or.inr (LiveE.ext (ext_res st1 r) hlive1)
      · exact Or.inl (Or.inr hw)
    have hRB : ConLecheX86.Prove.View.RBase { st1 with res := r } a.fe := by
      have h := ConLecheX86.Prove.View.RBase.freshFor hok1.wf hk1.2.res rfl rfl hdk1 hfr
      rw [hstore] at h; exact h
    refine ⟨ConLecheX86.Compose.LinkF8.ctPutS s1 a.a.k rax, constTyAtFH_miss hnone hv hfnd hl hrun hfr, ?_, ?_,
      ⟨hgeom, htok1.2, rfl, rfl, hkg _ _ hwl⟩, ?_, ?_, ?_⟩
    · have hl1' : (st1.viewE? rax).isSome := viewE_of_decodeE hdr
      rw [hσ']; exact hl1'
    · rw [hσ']
      refine ⟨by rw [← hr]; exact hok',
        ⟨BvarOK.res htok1.1.1 r, ConLecheX86.F2.Prove.F5c.Lift.Facts.GenOKx.res htok1.1.2.1 r,
            PayloadOK2.step htok1.1.2.2 hnode1 hws r⟩,
        envOKW_put henv1 hok1.wf2 hws r, L.h_step hh (Store.Ext.trans hx1 (ext_res st1 r)), ?_⟩
      exact ⟨keptOKW_put (σ := { a.σ with store := st1 }) r m hk1.1 hws h89 rfl rfl rfl rfl hwl hst hok1.wf2,
        ConLecheX86.F2.Prove.F5c.Lift.CvalM.keptMore_stepM M hk1.2 (fun _ => rfl) (ext_res st1 r) rfl
            ⟨rfl, rfl, rfl⟩ rfl rfl rfl h89' rfl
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

/-- **`const_ty_at` with LX at the map: native -> knot form** : the native contract at every view `NV.tv (P i0)` of a family `P` that fits gives the knot form
at the map's whole view in the `withLitM` form. -/
theorem ctyKXL_of_nativeGM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop}
    (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P)
    (hn : ∀ i0, (ctyAtCX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))).Meets 0 (Kraken.Labels.label! "const_ty_at")) :
    (withLitM M L (constTyAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))).Meets 0
        (Kraken.Labels.label! "const_ty_at") := by
  refine Contract.Meets.refine
    (sigmaC_meets (c := fun i0 => ctyAtCX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))) hn) ?_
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
      omega
    refine ⟨⟨⟨hok, hF.enter htok henvW.decls, henv, hv, ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv, hf, hl0,
      hl1, fun hb => nameOK_of_rep henv hb, hk.1.walkLen, hk.2.wfit, hk.1.stamps⟩, ⟨hlxOK, FrLx.OK.na hfx htie⟩,
      ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.lxb_fit hxA.2⟩, hrdi, ?_, hlim, hneed⟩
    intro c tm hc htm
    cases htm
    exact henvW.types n c hc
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
    simp only [sigmaC, ctyAtCX, ctAtCX, withLitM, constTyAtK, ConLecheX86.F2.Prove.F7.rmC, sepExists_sepConj_left]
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

/-- **The lift with LX at the map, at the view `dwT (wTg i0)`**. -/
theorem ctyKXL_of_native_dwM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hn : ∀ i0, (ctyAtCX (F2.Compose.Bridge.dwT (F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "const_ty_at")) :
    (withLitM M L (constTyAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))).Meets 0
        (Kraken.Labels.label! "const_ty_at") :=
  ctyKXL_of_nativeGM M L ConLecheX86.F2.Prove.F5c.Lift.NV.fit_d hn

/-- **`const_ty_at` with LX in the plain knot form at the map's whole view**: the map's `KeptMore M` carries `lit`, so `View.litResOK_iff` discharges the two bits out of the
knot form's own `args`. -/
theorem ctyKX_plain_dwM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hn : ∀ i0, (ctyAtCX (F2.Compose.Bridge.dwT (F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "const_ty_at")) :
    (constTyAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).Meets 0 (Kraken.Labels.label! "const_ty_at") :=
  meets_of_withLitM
    (fun _ _ h => (F2.Prove.View.litResOK_iff _ _).mp h.2.2.2.1.2.2.2.2.2.lit.2)
    (ctyKXL_of_native_dwM M L hn)

end ConLecheX86.F2.Prove.F5c.Lift.CtyM.LX
