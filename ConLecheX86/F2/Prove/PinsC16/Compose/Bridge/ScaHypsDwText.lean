import ConLecheX86.F2.Prove.PinsC16.Compose.Bridge.ScaHypsDw
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16

open ConLecheX86.F2.Compose.Bridge (dwT dwT_keep mkVC_dw dw_internE)
variable [XHost]
universe u

def SubstConstAllMeetsF2 : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.subst_const_all k →
    ∀ (T : Tables2) {dm : Nat}, ConLecheX86.F2.Prove.F9.PinsC.SCA.Hyps T dm →
      (ConLecheX86.F2.Prove.F9.PinsC.substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all")

theorem substConstAll_dw {GP : Tables2 → Sort u} (hSCA : SubstConstAllMeetsF2) (hLetN : LetEOfNativeF2 GP)
    (hProjN : ProjOfNativeF2 GP)
    {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.subst_const_all k)
    (G : GP V) (hTK : TablesKeep2 V) {dm : Nat}
    (hdm : dm + 128 ≤ ConLecheX86.Prove.F9.PinsC.cSlack)
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hLam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hPi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hLet : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (hProj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (ConLecheX86.F2.Prove.F9.PinsC.substConstAllC (dwT V)).Meets 0 (Kraken.Labels.label! "subst_const_all") :=
  hSCA hk (dwT V) (hyps_of_dw hLetN hProjN G hTK hdm hM hLam hPi hLet hProj)

end ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16
