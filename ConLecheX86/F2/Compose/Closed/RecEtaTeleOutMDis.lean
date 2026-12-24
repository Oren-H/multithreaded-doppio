import ConLecheX86.F2.Compose.Supply.CtxSupply
import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Closed.PartRecEtaTeleOutM
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.RecEtaTeleMDis

variable [XHost]

theorem inst1KOfNativePlainM_holds : ConLecheX86.F2.Compose.RecEtaTeleM.Inst1KOfNativePlainM := by
  intro M Lb hM L2 L hD dm nd entry hnd hdm hn
  exact ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM hM L hD hnd hdm hn

theorem recEtaTeleOut_c3M_closed
    [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Compose.RecEtaTeleM.RecEtaTeleOutM M V :=
  ConLecheX86.F2.Compose.RecEtaTeleM.recEtaTeleOut_c3M inst1KOfNativePlainM_holds M hM V
    (ConLecheX86.F2.Prove.View.CtxFreeM.ctxFree_wholeM M V.WL) (ConLecheX86.F2.Compose.Supply.CtxSupply.ctxOpen_c3N (V := V) (by decide) M V.WL)
    (ConLecheX86.F2.Compose.Supply.CtxSupply.ctxClose_c3N (V := V) (by decide) M V.WL)

end ConLecheX86.F2.Compose.RecEtaTeleMDis
