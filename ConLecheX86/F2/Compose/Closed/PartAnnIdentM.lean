import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.MakerStrM
import ConLecheX86.F2.Compose.Bridge.PartB21M
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86Text.F2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.PartAnnIdentM

variable [XHost]

theorem ib_ann_ident_closed_fullM
    (h_ann_ident_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (W : ConLecheX86.F2.Prove.F7.KView),
      T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W → ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_ann_ident k → ∀ (nd n : Nat),
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
      (ConLecheX86.F2.Prove.F11.internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str") →
      (ConLecheX86.F2.Prove.F11.mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
      (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ T.V T.I (32 + nd) n).Meets 0
        (Kraken.Labels.label! "ib_ann_ident"))
    (f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (f_st_intern_str : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_intern_str k →
      ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (f_st_mk_nstr : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_nstr k →
      ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (nd n : Nat) {k kb ks kn kf : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ann_ident k)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hks : XInfixAt ConLecheX86.Text.Version37.fn.st_intern_str ks)
    (hkn : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_nstr kn)
    (hkf : XInfixAt ConLecheX86.Text.F2.fn.env_find kf) :
    (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ T.V T.I (32 + nd) n).Meets 0
      (Kraken.Labels.label! "ib_ann_ident") := by
  have BL : ConLecheX86.F2.Compose.Bridge.B21.BvarLaws T.V := by
    rw [hV]; exact ConLecheX86.F2.Compose.Bridge.B21M.bvarLawsWholeM M L
  exact h_ann_ident_meets T (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) hV hk nd n
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hkf)
    (ConLecheX86.F2.Compose.Bridge.B21.mkBVarK_of_mkBVarC BL (f_st_mk_bvar hkb))
    (ConLecheX86.F2.Compose.Bridge.MakerStrM.internStrKM_of_internStrC M L T hV (f_st_intern_str hks) nd)
    (ConLecheX86.F2.Compose.Bridge.MakerStrM.mkNStrKM_of_mkNStrC M L T hV (f_st_mk_nstr hkn) nd)

/-- **The same at the map's tier** `TierM.tierOfM M V`, whose view
is `WholeM.wholeKView M V.WL` by `rfl`. -/
theorem ib_ann_ident_closed_tierM
    (h_ann_ident_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (W : ConLecheX86.F2.Prove.F7.KView),
      T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W → ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_ann_ident k → ∀ (nd n : Nat),
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
      (ConLecheX86.F2.Prove.F11.internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str") →
      (ConLecheX86.F2.Prove.F11.mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
      (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ T.V T.I (32 + nd) n).Meets 0
        (Kraken.Labels.label! "ib_ann_ident"))
    (f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (f_st_intern_str : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_intern_str k →
      ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (f_st_mk_nstr : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_nstr k →
      ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nd n : Nat)
    {k kb ks kn kf : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ann_ident k)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hks : XInfixAt ConLecheX86.Text.Version37.fn.st_intern_str ks)
    (hkn : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_nstr kn)
    (hkf : XInfixAt ConLecheX86.Text.F2.fn.env_find kf) :
    (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (32 + nd) n).Meets 0
      (Kraken.Labels.label! "ib_ann_ident") :=
  ib_ann_ident_closed_fullM h_ann_ident_meets f_st_mk_bvar f_st_intern_str f_st_mk_nstr M V.WL
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl nd n hk hkb hks hkn hkf

end ConLecheX86.F2.Compose.Closed.PartAnnIdentM
