import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.LiftCvalM
import ConLecheX86.Hand.Lx.LiftCvalMX
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose

variable [XHost] (V : Views)

def UnfoldDefOutM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) : Prop :=
  ∃ nd : Nat, nd ≤ 65536 ∧
    (ConLecheX86.F2.Prove.F5c.constValAtK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0
      (Kraken.Labels.label! "const_val_at") ∧
      (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
        (Kraken.Labels.label! "mk_app_n")

end ConLecheX86.F2.Compose

namespace ConLecheX86.F2.Compose.F7Edges10

open ConLecheX86.F2.Compose (AllF5 Views UnfoldDefOutM)

variable [XHost]

theorem unfoldDef_mkAppN_edgeM {code ro : Program} {V : Views} (A : AllF5 code ro V)
    [ConLecheX86.Compose.HostOf code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n k) {nd : Nat} (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "mk_app_n") :=
  ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNK_unfold_of_meets (dg := 0) (by omega)
    (A.mk_app_n
      (T := (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)).T)
      (dg := 0) hk ConLecheX86.Prove.Store.storeT2_keep (by omega))

theorem unfoldDefOut_of_allF5M {code ro : Program} {V : Views} (F5 : AllF5 code ro V)
    [ConLecheX86.Compose.HostOf code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (hcv : (ConLecheX86.F2.Prove.F5c.constValAtK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0
      (Kraken.Labels.label! "const_val_at"))
    {km : Nat} (hkm : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n km) :
    UnfoldDefOutM V M :=
  ⟨32, by omega, hcv, unfoldDef_mkAppN_edgeM F5 M hkm (Nat.le_refl 32)⟩

theorem constValAtK_of_allF5M {code ro : Program} {V : Views} (F5 : AllF5 code ro V)
    [ConLecheX86.Compose.HostOf code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (hcc : ∀ i0, ConLecheX86.Hand.Lx.CtAtX.CtCalleesX
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.const_val_at k) :
    (ConLecheX86.F2.Prove.F5c.constValAtK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0
      (Kraken.Labels.label! "const_val_at") :=
  ConLecheX86.F2.Prove.F5c.Lift.CvalM.LX.cvalKX_plain_dwM M V.WL (fun i0 => F5.const_val_at hk (hcc i0))

theorem unfoldDefOut_of_allF5M' {code ro : Program} {V : Views} (F5 : AllF5 code ro V)
    [ConLecheX86.Compose.HostOf code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (hcc : ∀ i0, ConLecheX86.Hand.Lx.CtAtX.CtCalleesX
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))) {kc km : Nat}
    (hkc : XInfixAt ConLecheX86.Text.Version14.fn.const_val_at kc)
    (hkm : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n km) :
    UnfoldDefOutM V M :=
  unfoldDefOut_of_allF5M F5 M (constValAtK_of_allF5M F5 M hcc hkc) hkm

end ConLecheX86.F2.Compose.F7Edges10

namespace ConLecheX86.F2.Compose.Values.PartUnfoldDefM

open ConLecheX86.F2.Compose (AllF5 Views UnfoldDefOutM)

variable [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]

theorem unfoldDefOut_c3M' {V : Views} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (allF5_of_c3 : ∀ (ro : Program) (V : Views), AllF5 ConLecheX86.Text.Version14.code ro V)
    (ctCallees_c3 : ∀ (_V : Views), ∀ [XHost]
      [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (i0 : ConLecheX86.Prove.Store.StoreTImg),
      ConLecheX86.Hand.Lx.CtAtX.CtCalleesX
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))) :
    UnfoldDefOutM V M := by
  obtain ⟨_, hkc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_const_val_at
  obtain ⟨_, hkm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  exact ConLecheX86.F2.Compose.F7Edges10.unfoldDefOut_of_allF5M'
    (ro := ConLecheX86.Text.Version14.rodata)
    (allF5_of_c3 ConLecheX86.Text.Version14.rodata V) M
    (fun i0 => ctCallees_c3 V i0)
    hkc hkm

end ConLecheX86.F2.Compose.Values.PartUnfoldDefM
