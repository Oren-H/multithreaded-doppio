import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.NestC3M

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.F11 (TierI)

theorem mkFVarIK_atM [XHost] {code ro : Program} {V : ConLecheX86.F2.Compose.Views}
    (A2_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k →
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : WholeLaws L2) (T : TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {entry : Int64},
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry)
    [HostOf code ro] {k : Nat}
    (hkfv : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k) (M : LMap)
    (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar") :=
  leafMkFVarIK_of_mkFVarCM M V.WL T hV (A2_st_mk_fvar hkfv) nd

/-- **The same at the composition's own tier over the map**, where `hV` is `rfl`. -/
theorem edge_ib_class_read_slots__st_mk_fvar_tierM [XHost] {code ro : Program}
    {V : ConLecheX86.F2.Compose.Views}
    (A2_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k →
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : WholeLaws L2) (T : TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {entry : Int64},
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry)
    [HostOf code ro] {k : Nat}
    (hkfv : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k) (M : LMap) (nf : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nf).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") :=
  mkFVarIK_atM (code := code) (ro := ro) A2_st_mk_fvar leafMkFVarIK_of_mkFVarCM hkfv M
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl nf

theorem mkPiK_G4M [XHost] {L2 : ConLecheX86.Model.Lim2} (M : LMap) (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkPiK T nd).Meets 0 entry :=
  ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M L T hV h nd

theorem mkFVarIK_c3M {ro : Program} {V : ConLecheX86.F2.Compose.Views} [XHost]
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : WholeLaws L2) (T : TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {entry : Int64},
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry)
    [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (nf : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nf).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") := by
  obtain ⟨_, hkfv⟩ :=
    ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  exact edge_ib_class_read_slots__st_mk_fvar_tierM (code := ConLecheX86.Text.Version14.code) (ro := ro) (V := V)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_fvar_c3 (ro := ro) hk)
    leafMkFVarIK_of_mkFVarCM hkfv M nf

theorem mkPiK_c3M {ro : Program} {V : ConLecheX86.F2.Compose.Views} [XHost]
    [HostOf ConLecheX86.Text.Version14.code ro] (M : LMap) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "st_mk_pi") := by
  obtain ⟨_, hk⟩ :=
    ConLecheX86.Compose.HostOf.placed (ro := ro)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  exact mkPiK_G4M M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
    (ConLecheX86.F2.Compose.Closed.st_mk_pi_closed hk) nd

end ConLecheX86.F2.Compose.Closed.NestC3M
