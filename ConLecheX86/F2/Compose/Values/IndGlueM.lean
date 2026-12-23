import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.Prove.F11.Blk.GlueCbG
import ConLecheX86.Prove.F11.Blk.InstRegs288
import ConLecheX86.Prove.F11.Drv.TabsQVGlue202
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Compose.Values.IndGlueM

def toRbA (x : ConLecheX86.F2.Prove.F11.Blk.RbA) : ConLecheX86.Prove.F11.Blk.RbA :=
  ⟨x.S, x.b, x.o, x.block, x.nPd, x.r0⟩

theorem toRbLayout {x : ConLecheX86.F2.Prove.F11.Blk.RbA} {rt rt' : BitVec 64} {hdr mw cw rw : List (BitVec 64)}
    (h : ConLecheX86.F2.Prove.F11.Blk.RbLayout x rt rt' hdr mw cw rw) :
    ConLecheX86.Prove.F11.Blk.RbLayout (toRbA x) rt rt' hdr mw cw rw :=
  ⟨h.hlen, h.ms, h.cs, h.rs, h.mlen, h.clen, h.rlen, h.top⟩

theorem toRsField {b : ConLecheX86.Prove.F11.Blk} {rw : List (BitVec 64)} {j : Nat} {r : RecShape}
    (h : ConLecheX86.F2.Prove.F11.Blk.RsField b rw j r) : ConLecheX86.Prove.F11.Blk.RsField b rw j r :=
  ⟨h.name, h.type, h.mI, h.rP, h.mI_lt, h.rP_lt, h.nrules, h.lps, h.rules, h.isK⟩

theorem toRsFields {b : ConLecheX86.Prove.F11.Blk} {p : BlockShape} {rw : List (BitVec 64)}
    (h : ConLecheX86.F2.Prove.F11.Blk.RsFields b p rw) : ConLecheX86.Prove.F11.Blk.RsFields b p rw :=
  ⟨h.1, fun j hj => toRsField (h.2 j hj)⟩

theorem indGlueWholeM_of
    (csLive_of_premises : ∀ {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] {st : Store}
      {p : BlockShape} {cs : List CInfoH} {c0 c1 : σ},
      st.WF2 → ConLecheX86.Prove.F11.G2.ShapeLive st p → ConLecheX86.Prove.F11.Drv.DeclAgree p →
      (∀ rc ∈ p.recs, ConLecheX86.Prove.F11.G2.CVLiveN st rc.cvR) →
      (∀ rc ∈ p.recs, ConLecheX86.Prove.F11.RcLive st rc) →
      (∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, ConLecheX86.Prove.F7.IsNameN st rl.ctor) →
      (blockConstantsF2 p : AM σ (List CInfoH)) c0 = .ok (cs, c1) →
      (∀ c ∈ cs, ConLecheX86.Prove.F11.G2.CInfoLive st c) ∧
        (∀ c ∈ cs, ∀ rl ∈ ConLecheX86.F2.Prove.F11.Blk.recRules c, ConLecheX86.Prove.F7.IsNameN st rl.ctor) ∧
        ∀ c ∈ cs, ConLecheX86.Prove.F11.Blk.RhsLive st c)
    [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.Blk.IndGlue (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
      ConLecheX86.Prove.F11.Blk.GlueCb.faW ConLecheX86.Prove.F11.Blk.GlueCb.psW
      ConLecheX86.Prove.F11.Blk.CR0 :=
  letI : IndCtx RState := (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
  letI : ConLecheX86.Link.Ind.IndLaw RState :=
    ConLecheX86.F2.Compose.Bridge.dvLaw (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
  { cb := fun x σ t rt rt' p hdr mw cw rw mode hlay hsin hdsin hrs hsl hdsl hrcl hrdi htop hnw hgs hni hnm =>
      ConLecheX86.Prove.F11.Blk.GlueCbG.cb_glue' (toRbA x) σ t rt rt' p hdr mw cw rw mode
        (toRbLayout hlay) hsin hdsin hrs hsl hdsl hrcl hrdi htop hnw hgs hni hnm
    qv_noRO := ConLecheX86.Prove.F11.Drv.tabsQV_noRO
    qv_cells := ConLecheX86.Prove.F11.Drv.tabsQV_cells
    inst := fun _R _b _σ _t _pa _qa _p _Q _qws _hdr _mw _cw _rw _mode _lv _block
        hgs hrsf htgt htop hcv hQ hlive hfa hnm hmlps hrhs hrdi hrsi =>
      ConLecheX86.Prove.F11.Blk.Part288.inA_regs_of_gshape hgs (toRsFields hrsf) htgt htop hcv hQ hlive hfa hnm
        hmlps hrhs hrdi hrsi
    csLive := fun _st _p _cs _c0 _c1 hwf hSL hDA hrcv hrc hctor hrun =>
      csLive_of_premises hwf hSL hDA hrcv hrc hctor hrun }

end ConLecheX86.F2.Compose.Values.IndGlueM

/-! ## The axioms of what this file adds -/
