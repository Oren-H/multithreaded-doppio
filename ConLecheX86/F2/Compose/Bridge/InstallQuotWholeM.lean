import ConLecheX86.F2.Compose.Bridge.InstallQuotWhole
import ConLecheX86.F2.Compose.Bridge.QuotWholeKept
import ConLecheX86.F2.Compose.Bridge.QuotWholeEnv
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Prove.View.LitInstall
import ConLecheX86.F2.Prove.F9.ArmsBridgeEnv
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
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
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG GrowsW CW)
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.View (hOKW hOKW_ext LitBasisWk RBase)
open ConLecheX86.Prove.Store (StoreImgOK2 StoreAcc2 StoreImg2 StoreTImg Grow2)
open ConLecheX86.Prove.Env (EnvAcc EnvImg EnvGeom)
open ConLecheX86.F2.Prove.Env (EnvRep nameImg setNW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Arms.BridgeEnv (quotAfter)
open ConLecheX86.F2.Prove.F9.Arms.Whole (KW)
open ConLecheX86.F2.Compose.Bridge.QuotWhole (iq_nameNode iq_ext_instStep iq_litNameH_false)

namespace ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

theorem keptOKW_installM {L2 : Lim2} {M : LMap} {fe fe' : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState}
    {E : EnvT} {wk : Wk} {c : CInfoH} {v : NodeN}
    (hK : F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (hok : StoreImgOK2 σ.store img)
    (hn : σ.store.node? c.cv.name = some (.n v)) (o : Nat)
    (lr' : BitVec 64) (hw : fe'.wk = fe.wk) (hov : fe'.ovl = fe.ovl)
    (hlit : LitBasisWk (ConLecheX86.Prove.Env.Block.instStep wk (σ.store, E) c).1 fe' lr' ∧
      ConLecheX86.Prove.Store.LitResOK (ConLecheX86.Prove.Env.Block.instStep wk (σ.store, E) c).1 lr')
    (hres : RBase (ConLecheX86.Prove.Env.Block.instStep wk (σ.store, E) c).1 fe') (hhi : lr'.toNat % 2 ^ 8 < 8)
    (hun : σ.store.declOf c.cv.name = 0) (hb : fe.base = E)
    (hb' : fe'.base = (ConLecheX86.Prove.Env.Block.instStep wk (σ.store, E) c).2) :
    F2.Prove.View.WholeM.keptOKW M L2 fe' (nameImg img c.cv.name o) { k with lr := lr' }
      { σ with store := (ConLecheX86.Prove.Env.Block.instStep wk (σ.store, E) c).1 } := by
  have h' := ConLecheX86.F2.Compose.Bridge.QuotWhole.keptOKW_install
    (k := F2.Prove.View.WholeM.withLsp k (ConLecheX86.F2.Model.Layout.C_LIMB / 8))
    ⟨F2.Prove.View.WholeM.keptOKW_withLsp _ hK.1, F2.Prove.View.WholeM.keptMore_toOld hK.2⟩
    hok hn o lr' hw hov hlit hres hhi hun hb hb'
  exact ⟨F2.Prove.View.WholeM.keptOKW_ofLsp (k := { k with lr := lr' }) _ h'.1,
    F2.Prove.View.WholeM.keptMore_ofOld (k := { k with lr := lr' }) _ h'.2 hK.2.limbLen⟩

def InstallQuotWholeGapM (L2 : Lim2) (M : LMap) : Prop :=
  ∀ (O : Outer L2) (S B : BitVec 64) (σ σ' : St L2) (g : DG O) (o' : O.O) (q : QuotKind) (cv : CValH)
    (c : CInfoH) (st1 : Store) (img1 : StoreImg2) (vi1 : ConLecheX86.Prove.Store.StoreTImg) (img2 : StoreImg2)
    (e2 : EnvImg),
    F2.Prove.F9.IfaceWholeM.PureW O M S B σ g → ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
    F2.Prove.F9.IfaceWhole.LiveN σ cv.name → F2.Prove.F9.IfaceWhole.LiveE σ cv.type →
    (KW L2).quotPinHitH σ.rs.store q cv = some true →
    (KW L2).quotPredsOkH σ.rs.store (fvW σ).wk (fvW σ) q = some true →
    (KW L2).quotFormOkH σ.rs.store (fvW σ).wk (fvW σ) q cv = some true →
    quotAtHF2 σ.rs.store q cv = some (c, st1) → StoreImgOK2 st1 img1 → wT.ok st1 img1 vi1 → wT.acc S vi1 →
    wTGeom g.w.tv vi1 → ConLecheX86.F2.Compose.Bridge.FreshFrom σ.rs.store st1 img1 →
    ConLecheX86.Prove.Store.Grow2 g.w.img img1 → σ.env.declared st1 c.cv.name = false →
    EnvRep st1 (EnvV.ofT σ.env σ.wk) img1 g.w.env →
    F2.Prove.Env.InstallQuot.PushOK img1 g.w.env c img2 e2 →
    installBasisH (CW L2) c { σ with core := (CW L2).withStore σ.core st1 } = .ok ((), σ') →
    O.grows σ g.o σ' o' →
    F2.Prove.F9.IfaceWholeM.PureW O M S B σ' (quotAfter O g img2 vi1 e2
        (F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) o') ∧
      GrowsW O σ g σ' (quotAfter O g img2 vi1 e2
        (F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) o')

omit [XHost] in
theorem name_five_lt_units (v : NodeN) : 5 < (Node.n v).units := by
  have h : 2 < (Node.n v).words := by
    cases v <;> first | exact (by omega : (2 : Nat) < 3) | exact (by omega : (2 : Nat) < 4)
  have hs : (Node.n v).small = false := by simp [Node.small]
  unfold Node.units
  rw [hs]
  simp only [Bool.false_eq_true, ite_false]
  omega

theorem installQuotWholeGapM_holds (L2 : Lim2) (M : LMap) : InstallQuotWholeGapM L2 M := by
  intro O S B σ σ' g o' q cv c st1 img1 vi1 img2 e2 hP hA _hlN _hlE _hpin _hpreds _hform hq hok1 hT1 hTa hgeo hfr
    hgr hdecl _hR1 hpush hib hog
  have hσ' : σ' = { σ with
      core := (CW L2).withStore σ.core (ConLecheX86.Prove.Env.Block.instStep σ.wk (st1, σ.env) c).1
      env := (ConLecheX86.Prove.Env.Block.instStep σ.wk (st1, σ.env) c).2 } := by
    unfold installBasisH at hib
    split at hib
    · rename_i hd
      have h := hd.symm.trans hdecl
      cases h
    · rw [ConLecheX86.Prove.Env.Block.installH_eq] at hib
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hib
      rw [← hib]
      rfl
  subst hσ'
  obtain ⟨⟨hok0, hT0, hE0, hH0, hK0⟩, hacc0, hphi, hhs, hz0, hc0⟩ := hP
  obtain ⟨hw1, hG, ciF2, hci⟩ : st1.WF ∧ ConLecheX86.Link.Kept.Grows σ.rs.store st1 ∧ ∃ ci, st1.decCI c = some ci := by
    have hq' := hq
    simp only [quotAtHF2, ConLecheX86.Link.obind_eq_some] at hq'
    obtain ⟨_, _, _, _, hi⟩ := hq'
    obtain ⟨h1, h2, h3⟩ := ConLecheX86.Link.QuotG.internCIT_growsF2 hok0.wf hi
    exact ⟨h1, h2, _, h3⟩
  have hss : ConLecheX86.F2.Prove.F7.StoreStep2 σ.rs.store st1 g.w.img img1 :=
    ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hfr ⟨hG.decl, hG.natRes, hG.strRes⟩
      (ConLecheX86.Prove.View.storeStepR_of_grows hok0.wf hw1 hG)
  have hE1 : F2.Prove.F7.EnvOKW (EnvV.ofT σ.env σ.wk) st1 img1 g.w.env :=
    F2.Prove.F7.EnvOKW.of_step hE0 hok0 hG.ext hss
  have hH1 : hOKW (EnvV.ofT σ.env σ.wk) st1 g.w.hs := hOKW_ext hH0 hG.ext
  have hK1 : F2.Prove.View.WholeM.keptOKW M L2 (EnvV.ofT σ.env σ.wk) img1 g.w.kept
      { σ.rs with store := st1 } :=
    F2.Prove.View.WholeM.kept_stepM M (ConLecheX86.F2.Prove.View.wholeLaws L2) hK0 hok0 hG.ext hss
  have hfd := F2.Prove.Env.InstallQuot.PushOK.fireDead_new hpush
  obtain ⟨hpimg, heb, hlen, hoff, hob, hows, hn, hmb, hmws, hrb, hrws, hrt, hbelow, het, hetl, _hcrec, _hc5⟩ :=
    hpush
  obtain ⟨v, hnode⟩ := iq_nameNode (st := st1) (h := c.cv.name)
    (by rw [ConLecheX86.Link.NatPins.decCI_name hci]; rfl)
  obtain ⟨hok2, hE2⟩ := ConLecheX86.F2.Compose.Bridge.QuotWhole.envOKW_install (wk := σ.wk) hE1 hok1 hci hdecl
    ⟨hpimg, heb, hlen, hoff, hob, hows, hn, hmb, hmws, hrb, hrws, hrt, hbelow, het, hetl, _hcrec, _hc5⟩
  have himg2 : img2 = nameImg img1 c.cv.name g.w.env.et := hpimg
  have hT2 := ConLecheX86.F2.Compose.Bridge.QuotWhole.wTok_install (E := σ.env) (wk := σ.wk) hT1 hok1 hnode g.w.env.et
  have hH2 := ConLecheX86.F2.Compose.Bridge.QuotWhole.hOKW_install (c := c) hH1
  have hL : litNameH σ.wk c.cv.name = false := iq_litNameH_false hok0.wf2 hq hH1.wkOK
  have hI : ConLecheX86.Prove.Env.LitRes.isLit g.w.hs c.cv.name = false := by
    rw [ConLecheX86.Prove.Env.Block.isLit_eq (wk := σ.wk) (fun k => (hH1.wk k).2)]; exact hL
  have hst : (ConLecheX86.Prove.Env.Block.instStep σ.wk (st1, σ.env) c).1 = (EnvT.pushConst st1 σ.env c).1 := by
    unfold ConLecheX86.Prove.Env.Block.instStep
    simp only [hL, Bool.false_eq_true, ↓reduceIte]
  have hlw : F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name = g.w.kept.lr := by
    unfold F2.Prove.Env.LitRes.litWord
    simp only [hI, Bool.false_eq_true, ↓reduceIte]
  have hlit := ConLecheX86.F2.Prove.View.lit_of_install_other_rep
    (fe' := EnvV.ofT (ConLecheX86.Prove.Env.Block.instStep σ.wk (st1, σ.env) c).2 σ.wk) (E := σ.env) (c := c)
    _hR1 rfl rfl rfl (ConLecheX86.Prove.View.ne_of_litNameH_false hL) hK1.2.lit
  rw [← hst, ← hlw] at hlit
  have hres : ConLecheX86.Prove.View.RBase (ConLecheX86.Prove.Env.Block.instStep σ.wk (st1, σ.env) c).1
      (EnvV.ofT (ConLecheX86.Prove.Env.Block.instStep σ.wk (st1, σ.env) c).2 σ.wk) :=
    ConLecheX86.Prove.View.RBase.install hw1 hK1.2.res hci
      (ConLecheX86.F2.Compose.Bridge.QuotWhole.ge_declOf_zero hE1.rep hdecl)
  have hhi : (F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name).toNat % 2 ^ 8 < 8 := by
    rw [hlw]; exact hK1.2.lrHi
  have hK2 := keptOKW_installM (fe' := EnvV.ofT (ConLecheX86.Prove.Env.Block.instStep σ.wk (st1, σ.env) c).2 σ.wk)
    (E := σ.env) (wk := σ.wk) (c := c) hK1 hok1 hnode g.w.env.et
    (F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) rfl rfl hlit hres hhi
    (ConLecheX86.F2.Compose.Bridge.QuotWhole.ge_declOf_zero hE1.rep hdecl) rfl rfl
  rw [← himg2] at hT2 hK2
  have hlen2 : img2.us.length = g.w.img.us.length := by
    rw [himg2]; exact (F2.Prove.Env.setNW_length _ _ _).trans hgr.len
  refine ⟨⟨⟨hok2, hT2, hE2, hH2, hK2⟩, ?_, hphi, hhs,
    ConLecheX86.Prove.Store.TabsZeroOK2.of_geom hz0 (by rw [himg2]; exact hgr.tabs) hgeo.2.1 hgeo.2.2,
    ((hG.ext.trans (iq_ext_instStep st1 σ.env σ.wk c)).ctx).trans hc0⟩, ?_⟩
  ·
    intro hAcc
    obtain ⟨hsa, _hta, hea, hka⟩ := hacc0 hAcc
    refine ⟨?_, hTa, ?_, hka⟩
    · exact StoreAcc2.of_geom hsa hlen2 (by rw [himg2]; exact hgr.tabs) (by rw [himg2]; exact hgr.keep)
    · exact EnvAcc.of_geom hea ⟨heb, hlen, hob, congrArg List.length hows, hmb, congrArg List.length hmws, hrb,
        congrArg List.length hrws⟩
  ·
    refine ⟨hG.ext.trans (iq_ext_instStep st1 σ.env σ.wk c), ?_, rfl, rfl,
      ⟨heb, hlen, hob, congrArg List.length hows, hmb, congrArg List.length hmws, hrb, congrArg List.length hrws⟩,
      ?_, ?_, List.prefix_append _ _, hgeo,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩, hlen2, rfl, rfl, ?_,
      hog,
      by rw [himg2]; exact ⟨hgr.tabs, hgr.keep⟩, ?_, ?_⟩
    · show σ.env.consts.toList <+: (σ.env.consts.push c).toList
      rw [Array.toList_push]
      exact List.prefix_append _ _
    · show g.w.env.et ≤ e2.et
      omega
    · intro j hj
      exact hbelow j hj
    · show ((g.w.env.off ++ [g.w.env.et])[g.w.env.off.length]?).getD e2.et = g.w.env.et
      simp
    ·
      intro k o hk ho ws st hw _ _
      exact hfd k o hk ho ws st hw
    ·
      intro u hu hpad
      obtain ⟨en, hen, hen'⟩ := ConLecheX86.Prove.Env.entry_of_node? hnode
      have h5 : 5 < en.node.units := by
        rw [hen']; exact name_five_lt_units v
      have hen2 := (iq_ext_instStep st1 σ.env σ.wk c).nodes c.cv.name en hen
      have hne : c.cv.name + 4 ≠ u := by
        intro hu4
        subst hu4
        exact hpad.2 c.cv.name en hen2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩
      show img2.us.getD u 0 = g.w.img.us.getD u 0
      rw [himg2]
      show (F2.Prove.Env.setNW img1.us c.cv.name g.w.env.et).getD u 0 = _
      rw [F2.Prove.Env.setNW_getD_ne hne]
      exact hgr.old u (by rw [hok0.top]; exact hu)

end ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM
