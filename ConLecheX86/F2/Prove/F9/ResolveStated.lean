import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrBridge
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F9.Resolve
open_if_ns ConLecheX86.Prove.F9.Resolve

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

theorem consts_resolve_meets {k k' nd : Nat} (L : ConLecheX86.F2.Prove.F9.Uc.UcLink T.V) (hnd : 32 ≤ nd)
    (hrun : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState)
      (h : ConLecheX86.Model.Handle) (b : Bool),
      ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → LiveE σ.store h →
      constsResolveH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some b →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ))
    (hres : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState), ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → ConLecheX86.Prove.View.RBase σ.store fe)
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve k)
    (hke : XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (constsResolveDC T nd).Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  ConLecheX86.F2.Prove.F9.Uc.constsResolveDC_of_crTopX T L hnd hrun hres
    (ConLecheX86.F2.Prove.F9.Cr.consts_resolve_meetsX_text hk hke hl hw)

end ConLecheX86.F2.Prove.F9.Resolve
