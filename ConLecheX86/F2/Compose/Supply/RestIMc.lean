import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Bridge.KnotArmsInferWM
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.Bridge.KnotArmsDefeq
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Compose.TierF11
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86.Prove.Lvl.Subst
import ConLecheX86.Compose.Values.ArmsGeo
import ConLecheX86.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.Prove.PinsC16.F9.PinsC.DmCertCheck
import ConLecheX86.Compose.Values.PinsCIGeo
import ConLecheX86.Compose.Supply.EdgesAt34
import ConLecheX86.Prove.PinsC16.MkWhole
import ConLecheX86.Prove.PinsC16.Dump
import ConLecheX86.Prove.PinsC16.DumpEntry
import ConLecheX86.Prove.PinsC16.Op
import ConLecheX86.Prove.PinsC16.Variant
import ConLecheX86.Prove.Store.MkProjHdr
import ConLecheX86.F2.Compose.Supply.CalleesMapC16
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.CalleesMapC16 (Rest WhnfAt)

namespace ConLecheX86.F2.Compose.Supply.RestIMc

/-- `infer` at a map's knot view, at the checker's rank. -/
abbrev InferAt [XHost] (P : MapAt) (n : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F7.inferC
      (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV P.M (viewsAt P.M P.Lw P.is n).WL)
      (ConLecheX86.F2.Prove.F7.theKnot (P.M.lim2 n) (ConLecheX86.Model.knotBodiesF2 (P.M.lim2 n)))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "infer")

/-- `defeq` at a map's knot view, at the checker's rank. -/
abbrev DefeqAt [XHost] (P : MapAt) (n : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F7.defeqC
      (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV P.M (viewsAt P.M P.Lw P.is n).WL)
      (ConLecheX86.F2.Prove.F7.theKnot (P.M.lim2 n) (ConLecheX86.Model.knotBodiesF2 (P.M.lim2 n)))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "defeq")

/-- `infer_body` at a lambda with a wanted type at a map's knot view, at the checker's rank. -/
abbrev InferLamAt [XHost] (P : MapAt) (n : Nat) : Prop :=
  (ConLecheX86.F2.Compose.Bridge.KnotArmsInferWM.lamKC
      (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV P.M (viewsAt P.M P.Lw P.is n).WL) (P.M.lim2 n)).Meets 0
    (Kraken.Labels.label! "infer_body")

/-- From the knot's form at a map's knot view to the arms' form at the map's arms table. -/
theorem inferW_bridge_at [XHost] (P : MapAt) (n : Nat) (h : InferLamAt P n) :
    (ConLecheX86.F2.Prove.F9.Arms.inferWCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer_body") :=
  ConLecheX86.F2.Compose.Bridge.KnotArmsInferWM.inferW_bridge_at P.M
    (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR (viewsAt P.M P.Lw P.is n).WL
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n) h

/-- **What a call's map must be given**: the knot's three entries at the map, the two pins' D-form entries,
and the `ind` arm, each in the form its consumer below asks for. -/
structure Given [XHost] (P : MapAt) (n : Nat) : Prop where
  /-- `whnf` at the map's knot view (record: `KnotM.whnf_at_fuelTop F`). -/
  whnf : WhnfAt P n
  /-- `infer` at the map's knot view (record: `KnotM.infer_at_fuelTop F`). -/
  infer0 : InferAt P n
  /-- `defeq` at the map's knot view (record: `KnotM.defeq_at_fuelTop F`). -/
  defeq0 : DefeqAt P n
  /-- `infer_body` at a lambda with a wanted type at the map's knot view. -/
  lam0 : InferLamAt P n
  /-- `infer` in the pins' D form at the call's arms table. -/
  hI : (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer")
  /-- `defeq` in the pins' D form at the call's arms table. -/
  hD : (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq")
  /-- The inductive-declaration arm at the call's arms table. -/
  ind : (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
    (Kraken.Labels.label! "ib_check_ind_decl")

section

variable [XHost]
  (infer_bridge : ∀ (P : MapAt) (n : Nat), InferAt P n →
    (ConLecheX86.F2.Prove.F9.Arms.inferCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer"))
  (defeq_bridge : ∀ (P : MapAt) (n : Nat), DefeqAt P n →
    (ConLecheX86.F2.Prove.F9.Arms.defeqCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq"))
  {k_zero : Nat}
  (h_zero : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lzero k_zero)
  (st_mk_lzero_closed : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lzero k →
    ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
  (mkLZero_bridge : ∀ (P : MapAt) (n : Nat),
    ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
    (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
  (hnp : ∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
    (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
      (Kraken.Labels.label! "lvl_equiv"))
  (lvlEquiv_bridge : ∀ (P : MapAt) (n : Nat),
    (∀ vi0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv")) →
    (ConLecheX86.F2.Prove.F9.Arms.lvlEquivCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
  (natOp_at : ∀ (P : MapAt) (n : Nat),
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
    (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
  (byteOp_at : ∀ (P : MapAt) (n : Nat),
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
    (ConLecheX86.F2.Prove.F9.Arms.byteOpCR (armsAt P n) (armsAt P n).K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
  (ofList_at : ∀ (P : MapAt) (n : Nat),
    (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") →
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
    (ConLecheX86.F2.Prove.F9.Arms.ofListCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "of_list_gate"))
  (reducePin_at : ∀ (P : MapAt) (n : Nat),
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
    (ConLecheX86.F2.Prove.F9.Arms.reducePinCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "reduce_pin"))
  {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat}
  (hk : XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k)
  (hkG : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG)
  (hkS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS)
  (hkS0 : XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0)
  (hkSA : XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA)
  (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
  (hkDTG : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG)
  (hkDCG : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG)
  (hkDTC : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC)
  (hkDCC : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC)
  (divMod_at : ∀ {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k →
    XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
    XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS →
    XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0 →
    XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA →
    XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
    XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG →
    XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG →
    XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC →
    XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC →
    ∀ (P : MapAt) (n : Nat),
    (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") →
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
    (ConLecheX86.F2.Prove.F9.PinsC.divModXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "div_mod_pin"))

include infer_bridge defeq_bridge h_zero st_mk_lzero_closed mkLZero_bridge hnp lvlEquiv_bridge natOp_at byteOp_at
  ofList_at
  reducePin_at hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC divMod_at

/-- **The eleven fields at one map**, each by one citation of its producer. -/
theorem rest_at (P : MapAt) (n : Nat) (g : Given P n) : Rest P n where
  infer := infer_bridge P n g.infer0
  inferW := inferW_bridge_at P n g.lam0
  defeq := defeq_bridge P n g.defeq0
  mkLZero := mkLZero_bridge P n (st_mk_lzero_closed h_zero)
  lvlEquiv := lvlEquiv_bridge P n hnp
  whnf := g.whnf
  natOp := natOp_at P n g.hD
  byteOp := byteOp_at P n g.hD
  ofList := ofList_at P n g.hI g.hD
  divMod := divMod_at hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC P n g.hI g.hD
  reducePin := reducePin_at P n g.hD
  ind := g.ind

theorem rest_IMc (g : ∀ a : CallArgs, Given (mapAtOf a) a.b.size) :
    ∀ a : CallArgs, Rest (mapAtOf a) a.b.size :=
  fun a =>
    rest_at infer_bridge defeq_bridge h_zero st_mk_lzero_closed mkLZero_bridge hnp lvlEquiv_bridge natOp_at
      byteOp_at ofList_at reducePin_at hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC divMod_at (mapAtOf a) a.b.size (g a)

end

end ConLecheX86.F2.Compose.Supply.RestIMc
