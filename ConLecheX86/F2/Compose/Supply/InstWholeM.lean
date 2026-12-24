import ConLecheX86.F2.Compose.Supply.InstCells
import ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM
import ConLecheX86.F2.Compose.Bridge.QuotWholeKept
import ConLecheX86.F2.Compose.Bridge.QuotWholeEnv
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.LitWordHi
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.Prove.Env.Lit
import ConLecheX86.Prove.Env.BlockFold
import ConLecheX86.Prove.View.RBitsInst
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG GrowsW CW)
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.View (hOKW hOKW_ext LitBasisWk RBase)
open ConLecheX86.Prove.Store (StoreImgOK2 StoreAcc2 StoreImg2 LitResOK)
open ConLecheX86.Prove.Env (EnvAcc EnvImg EnvGeom)
open ConLecheX86.F2.Prove.Env (EnvRep nameImg setNW)
open ConLecheX86.Prove.Env.Block (instStep WkSlots)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Supply.InstCells (instAfter)

namespace ConLecheX86.F2.Compose.Supply.InstWholeM

abbrev LitInstallF2 : Prop :=
  ∀ {st : Store} {E : EnvT} {wk : Wk} {img img2 : StoreImg2} {e e2 : EnvImg}
    {hs : List (BitVec 32)} {lr : BitVec 64} {c : CInfoH} {v : NodeN},
    EnvRep st (EnvV.ofT E wk) img e → StoreImgOK2 st img →
    st.node? c.cv.name = some (.n v) → E.declared st c.cv.name = false →
    WkSlots hs wk → WkOK st wk →
    ConLecheX86.F2.Prove.Env.InstallQuot.PushOK img e c img2 e2 →
    (LitBasisWk st (EnvV.ofT E wk) lr ∧ LitResOK st lr) →
    LitBasisWk (instStep wk (st, E) c).1 (EnvV.ofT (instStep wk (st, E) c).2 wk)
        (ConLecheX86.F2.Prove.Env.LitRes.litWord lr img2.us hs c.cv.name) ∧
      LitResOK (instStep wk (st, E) c).1 (ConLecheX86.F2.Prove.Env.LitRes.litWord lr img2.us hs c.cv.name)

variable [XHost] {L2 : Lim2} (O : Outer L2)

theorem install_whole
    (lit_install : LitInstallF2)
    (M : LMap) {S B : BitVec 64} {σ σ' : St L2} {g : DG O} {o' : O.O} {c : CInfoH}
    {ci : ConstantInfo} {img2 : StoreImg2} {e2 : EnvImg}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (hci : σ.rs.store.decCI c = some ci)
    (hdecl : σ.env.declared σ.rs.store c.cv.name = false)
    (hpush : ConLecheX86.F2.Prove.Env.InstallQuot.PushOK g.w.img g.w.env c img2 e2)
    (hi : ConLecheX86.Model.Arms.installH (CW L2) c σ = .ok ((), σ'))
    (hog : O.grows σ g.o σ' o') :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ' (instAfter O g img2 e2
        (ConLecheX86.F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) o') ∧
      GrowsW O σ g σ' (instAfter O g img2 e2
        (ConLecheX86.F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) o') := by
  have hσ' : σ' = { σ with
      core := (CW L2).withStore σ.core (instStep σ.wk (σ.rs.store, σ.env) c).1
      env := (instStep σ.wk (σ.rs.store, σ.env) c).2 } := by
    rw [ConLecheX86.Prove.Env.Block.installH_eq] at hi
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hi
    exact hi.symm
  subst hσ'
  obtain ⟨⟨hok0, hT0, hE0, hH0, hK0⟩, hacc0, hphi, hhs, hz0, hc0⟩ := hP
  have hfd := ConLecheX86.F2.Prove.Env.InstallQuot.PushOK.fireDead_new hpush
  obtain ⟨hpimg, heb, hlen, hoff, hob, hows, hn, hmb, hmws, hrb, hrws, hrt, hbelow, het, hetl, _hcrec, _hc5⟩ :=
    hpush
  obtain ⟨v, hnode⟩ := ConLecheX86.Prove.Env.LitRes.isN_of_decodeN' (ConLecheX86.Link.NatPins.decCI_name hci)
  obtain ⟨hok2, hE2⟩ := ConLecheX86.F2.Compose.Bridge.QuotWhole.envOKW_install (wk := σ.wk) hE0 hok0 hci hdecl
    ⟨hpimg, heb, hlen, hoff, hob, hows, hn, hmb, hmws, hrb, hrws, hrt, hbelow, het, hetl, _hcrec, _hc5⟩
  have himg2 : img2 = nameImg g.w.img c.cv.name g.w.env.et := hpimg
  have hT2 := ConLecheX86.F2.Compose.Bridge.QuotWhole.wTok_install (E := σ.env) (wk := σ.wk) hT0 hok0 hnode
    g.w.env.et
  have hH2 := ConLecheX86.F2.Compose.Bridge.QuotWhole.hOKW_install (c := c) hH0
  have hwkS : WkSlots g.w.hs σ.wk := fun k => (hH0.wk k).2
  have hlit2 := lit_install (E := σ.env) (wk := σ.wk) (lr := g.w.kept.lr) (hs := g.w.hs)
    hE0.rep hok0 hnode hdecl hwkS hH0.wkOK
    ⟨hpimg, heb, hlen, hoff, hob, hows, hn, hmb, hmws, hrb, hrws, hrt, hbelow, het, hetl, _hcrec, _hc5⟩
    hK0.2.lit
  have hK2 := ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM.keptOKW_installM
    (fe' := EnvV.ofT (instStep σ.wk (σ.rs.store, σ.env) c).2 σ.wk)
    (E := σ.env) (wk := σ.wk) (c := c) hK0 hok0 hnode g.w.env.et
    (ConLecheX86.F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) rfl rfl hlit2
    (RBase.install hok0.wf hK0.2.res hci
      (ConLecheX86.F2.Compose.Bridge.QuotWhole.ge_declOf_zero hE0.rep hdecl))
    (ConLecheX86.F2.Prove.Env.LitRes.litWord_hi _ _ _ _ hK0.2.lrHi)
    (ConLecheX86.F2.Compose.Bridge.QuotWhole.ge_declOf_zero hE0.rep hdecl) rfl rfl
  rw [← himg2] at hT2 hK2
  have hlen2 : img2.us.length = g.w.img.us.length := by
    rw [himg2]; exact ConLecheX86.F2.Prove.Env.setNW_length _ _ _
  refine ⟨⟨⟨hok2, hT2, hE2, hH2, hK2⟩, ?_, hphi, hhs,
    ConLecheX86.Prove.Store.TabsZeroOK2.of_geom hz0 (by rw [himg2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl,
    (ConLecheX86.F2.Compose.Bridge.QuotWhole.gk_ext σ.wk σ.rs.store σ.env c).ctx.trans hc0⟩,
    ?_⟩
  ·
    intro hAcc
    obtain ⟨hsa, hta, hea, hka⟩ := hacc0 hAcc
    refine ⟨?_, hta, ?_, hka⟩
    · exact StoreAcc2.of_geom hsa hlen2 (by rw [himg2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [himg2]; exact ⟨rfl, rfl⟩)
    · exact EnvAcc.of_geom hea ⟨heb, hlen, hob, congrArg List.length hows, hmb,
        congrArg List.length hmws, hrb, congrArg List.length hrws⟩
  ·
    refine ⟨ConLecheX86.F2.Compose.Bridge.QuotWhole.gk_ext σ.wk σ.rs.store σ.env c, ?_, rfl, rfl,
      ⟨heb, hlen, hob, congrArg List.length hows, hmb, congrArg List.length hmws, hrb,
        congrArg List.length hrws⟩, ?_, ?_, List.prefix_append _ _,
      ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩, hlen2, rfl,
      rfl, ?_, hog,
      by rw [himg2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
    · show σ.env.consts.toList <+: (σ.env.consts.push c).toList
      rw [Array.toList_push]
      exact List.prefix_append _ _
    · show g.w.env.et ≤ e2.et
      omega
    · intro j hj
      exact hbelow j hj
    · show ((g.w.env.off ++ [g.w.env.et])[g.w.env.off.length]?).getD e2.et = g.w.env.et
      simp
    · refine ⟨?_, ?_⟩
      ·
        intro k o hk ho ws st hw _ _
        exact hfd k o hk ho ws st hw
      ·
        intro u _hu hpad
        obtain ⟨en, hen, hen'⟩ := ConLecheX86.Prove.Env.entry_of_node? hnode
        have h5 : 5 < en.node.units := by
          rw [hen']; exact ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM.name_five_lt_units v
        have hen2 := (ConLecheX86.F2.Compose.Bridge.QuotWhole.gk_ext σ.wk σ.rs.store σ.env c).nodes
          c.cv.name en hen
        have hne : c.cv.name + 4 ≠ u := by
          intro hu4
          subst hu4
          exact hpad.2 c.cv.name en hen2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩
        show img2.us.getD u 0 = g.w.img.us.getD u 0
        rw [himg2]
        show (ConLecheX86.F2.Prove.Env.setNW g.w.img.us c.cv.name g.w.env.et).getD u 0 = _
        exact ConLecheX86.F2.Prove.Env.setNW_getD_ne hne

end ConLecheX86.F2.Compose.Supply.InstWholeM
