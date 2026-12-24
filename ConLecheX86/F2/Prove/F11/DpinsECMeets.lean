import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.DpinsECR1
import ConLecheX86.F2.Prove.F11.DpinsECR1c
import ConLecheX86.F2.Prove.F11.DpinsECR2
import ConLecheX86.F2.Prove.F11.DpinsECR3
import ConLecheX86.F2.Prove.F11.DpinsECR4
import ConLecheX86.F2.Prove.F11.DpinsECR5
import ConLecheX86.F2.Prove.F11.DpinsECR6
import ConLecheX86.F2.Prove.F11.DpinsECR7
import ConLecheX86.F2.Prove.F11.Code.IbTargetPinsText
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F11.Pins.EC
open_if_ns ConLecheX86.Prove.F11.Pins.EC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetPins (code code_eq_text)

variable [XHost] (T : TierI)

/-- **`ib_target_pins` meets `pinsEC`** on every host that holds the embedded code, at every placement `k`. -/
theorem pins_meets_codeE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) :
    (pinsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pins") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsE T nd x R ra t).runs_label
    (fun
      | .entry => r_entryE T hk H x R ra t
      | .lps w i => r_lpsE T hk H x R ra t w i
      | .res w i => r_resE T hk H x R ra t w i
      | .want w g i acc => r_wantE T hk H x R ra t w g i acc
      | .ownn w g want c => r_ownnE T hk H x R ra t w g want c
      | .wantall w g want j => r_wantallE T hk H x R ra t w g want j
      | .wantscan w g want j c => r_wantscanE T hk H x R ra t w g want j c
      | .gotall w g want c => r_gotallE T hk H x R ra t w g want c
      | .gotscan w g want c q => r_gotscanE T hk H x R ra t w g want c q
      | .mk w g want σ1 n0 σ2 i acc => r_mkE T hk H x R ra t w g want σ1 n0 σ2 i acc
      | .dig w g want σ1 n0 σ2 i acc q p buf => r_digE T hk H x R ra t w g want σ1 n0 σ2 i acc q p buf
      | .auxall w g wantAux n0 j => r_auxallE T hk H x R ra t w g wantAux n0 j
      | .auxscan w g wantAux n0 j c => r_auxscanE T hk H x R ra t w g wantAux n0 j c
      | .gaall w g wantAux n0 c => r_gaallE T hk H x R ra t w g wantAux n0 c
      | .gascan w g wantAux n0 c q => r_gascanE T hk H x R ra t w g wantAux n0 c q
      | .nd w g wantAux n0 L2 q => r_ndE T hk H x R ra t w g wantAux n0 L2 q
      | .ctor w g wantAux n0 L2 j => r_ctorE T hk H x R ra t w g wantAux n0 L2 j)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩, trivial⟩ hmem

/-- **`ib_target_pins` meets `pinsEC T nd` (THE RESULT, the environment image kept).** Under the hypotheses of
the contract (the code read from the text of `ib_target_pins.s`, placed anywhere in any host program; the view's H
area holds the 36 reserved names in their slots; the code at `lps_eq`, `ib_alloc`, `ib_name_nodup`, `st_intern_str`, `st_mk_nstr`, `st_mk_nanon`
meets the same contracts): `pinsC T nd`'s outcome, and at the return the new image's environment words are the
entry's (`x'.env = a.x.env`). -/
theorem ib_target_pins_meets_env {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.ib_target_pins k)
    (nd : Nat) (hnd : 16 ≤ nd) (hres : ResSlots T.V)
    (hlps : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnn : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (his : (internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (hns : (mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr"))
    (hna : (mkNAnonK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon")) :
    (pinsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pins") :=
  pins_meets_codeE T (code_eq_text ▸ hk) ⟨hnd, hres, hlps, hal, hnn, his, hns, hna⟩

end ConLecheX86.F2.Prove.F11.Pins.EC
