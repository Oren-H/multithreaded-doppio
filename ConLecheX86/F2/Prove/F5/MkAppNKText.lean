import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.F5.MkAppN2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.WhnfCore (MA)
open ConLecheX86.F2.Prove.F7.WhnfCore (mkAppNK)
open ConLecheX86.Compose.Bridge (withArea meets_area)

namespace ConLecheX86.F2.Prove.F5.MkAppNK

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.MkAppNK
open ConLecheX86.F2.Prove.F5.MkAppN (Args mkAppNC cellAt)

section Knot

variable [XHost]

theorem mkAppNK_of_native {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.mk_app_n k) {W : ConLecheX86.F2.Prove.F7.KView} {nm dg : Nat}
    (keep : TablesKeep2 W.T) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (hroom : dg + 32 ≤ nm) (hdg : dg + 32 < 2 ^ 64) :
    (mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  rw [mkAppNK_eq]
  exact mkAppNKV_of_meets hroom (F2.Prove.F5.MkAppN.mk_app_n_meets hk (ConLecheX86.F2.Prove.F7.KView.withEnv W).T keep hdg hmk)

end Knot

end ConLecheX86.F2.Prove.F5.MkAppNK
