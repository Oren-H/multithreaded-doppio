import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.F11Edges.Part271
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Compose.Bridge.RfvCanonEraseKM
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.SatWalk
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.PartTpd
import ConLecheX86.F2.Prove.F11.DabsKnot152M
import ConLecheX86.F2.Compose.Closed.ib_target_params_defeq
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarLimit
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed

/-- **The LBV table at a tier whose view is the map's whole view**, at the limits `L2`. -/
def lbvViewWholeM [XHost] {L2 : Lim2} (T : ConLecheX86.F2.Prove.F11.TierI) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hVW : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V :=
  hVW ▸ ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L) (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M L)

abbrev RfvCalleesKnotF2 [XHost] : Prop :=
  ∀ [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {V : Tables2} {dm : Nat} (st0 : Store)
    (_app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (_lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (_pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (_keep : TablesKeep2 V)
    (_letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (_proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (_sort : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort"))
    (_const : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dm (Kraken.Labels.label! "st_mk_const"))
    (_fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar"))
    (_lzero : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm
    (Kraken.Labels.label! "st_mk_lzero"))
    (_appN : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC
    (ConLecheX86.F2.Compose.Bridge.RfvK.declT
    (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT V) st0) st0)).Meets dm
    (Kraken.Labels.label! "mk_app_n"))
    (_wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (_hdm : dm < 2 ^ 32),
    ConLecheX86.F2.Prove.F11.Rfv.RfvCallees
    (ConLecheX86.F2.Compose.Bridge.RfvK.declT
    (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT V) st0) st0) dm

abbrev RfvVKeepF2 [XHost] : Prop :=
  ∀ (vi0 : StoreTImg) (st0 : Store),
    TablesKeep2 (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0)

abbrev IbReplaceFvarsClosedF2 [XHost] : Prop :=
  ∀ [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (_P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    {k : Nat} (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k) (W : Tables2) (dm dd : Nat)
    (_h_app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (_h_lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (_h_pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (_h_keep : TablesKeep2 W)
    (_h_let : (ConLecheX86.F2.Prove.Store.mkLetVC W).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (_h_proj : (ConLecheX86.F2.Prove.Store.mkProjVC W).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (_h_sort : (ConLecheX86.F2.Prove.Store.mkSortVC W).Meets dm (Kraken.Labels.label! "st_mk_sort"))
    (_h_const : (ConLecheX86.F2.Prove.Store.mkConstVC W).Meets dm (Kraken.Labels.label! "st_mk_const"))
    (_h_fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC W).Meets dm (Kraken.Labels.label! "st_mk_fvar"))
    (_h_lzero : (mkVC2 W (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm
    (Kraken.Labels.label! "st_mk_lzero"))
    (_h_appN : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC W).Meets dm (Kraken.Labels.label! "mk_app_n"))
    (_h_decl : ∀ st img vi, W.ok st img vi → DeclWordOK2 st img.us)
    (_h_dm : dm < 2 ^ 32),
    ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor W dm dd

end ConLecheX86.F2.Compose.Closed

namespace ConLecheX86.F2.Compose.Closed.C3M

open ConLecheX86.F2.Compose.Closed (RfvCalleesKnotF2 RfvVKeepF2 IbReplaceFvarsClosedF2)

end ConLecheX86.F2.Compose.Closed.C3M
