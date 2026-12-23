import ConLecheX86.F2.Prove.F11.CrestKeepCanonEntry
import ConLecheX86.F2.Prove.F11.CrestKeepCanonLoop
import ConLecheX86.F2.Prove.F11.CrestKeepCanonInst
import ConLecheX86.F2.Prove.F11.CrestKeepCanonFin
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.CrestCanonCuts
import ConLecheX86.F2.Prove.F11.CrestCode
import ConLecheX86.F2.Prove.F11.CrestForms
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F11.CrestIpwOwnKeep
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.CrestCanonCuts
import ConLecheX86.Prove.F11.CrestCanonInst
import ConLecheX86.Prove.F11.CrestCanonFin
import ConLecheX86.Prove.F11.CrestIpwOwn
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest

open ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Crest

variable [XHost] (T : TierI)

theorem ncc_meets_codeK {k : Nat} (hk : XInfixAt CrestCode.code k) (nd : Nat) {ndm ndi nda : Nat}
    (hlz : (mkLZeroK T.V ndm).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (mkSortK T.V ndm).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hfv : (ConLecheX86.F2.Prove.F7.mkFVarK T.V ndm).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hip : (ipwOKC T ndi).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hra : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T nda).Meets 0 (Kraken.Labels.label! "ib_replace_apps"))
    (hnd : 72 ≤ nd ∧ ndm + 8 ≤ cStackSlack ∧ ndi + 56 ≤ cStackSlack ∧ nda + 8 ≤ cStackSlack) :
    (nccKC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_canon_crest") := by
  obtain ⟨h72, hsm, hsi, hsa⟩ := hnd
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsK T nd x R ra t).runs_label
    (fun
      | .entry => r_entryK T hk nd h72 x R ra t
      | .loop g => r_loopK T hk nd h72 hsm hlz hso hfv x R ra t g
      | .inst g => r_instK T hk nd h72 hsi hsa hip hra x R ra t g
      | .fin g => r_finK T hk nd h72 x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Crest.Canon

namespace ConLecheX86.F2.Prove.F11.Crest
open_if_ns ConLecheX86.Prove.F11.Crest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest

open ConLecheX86.F2.Prove.F11.Nest (nccKC)

open Kraken.Labels in
theorem ib_nest_canon_crest_meets_keep [XHost] (T : TierI) (nd : Nat) {k : Nat} {ndm ndi nda : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_crest k)
    (hlz : (mkLZeroK T.V ndm).Meets 0 (label! "st_mk_lzero"))
    (hso : (mkSortK T.V ndm).Meets 0 (label! "st_mk_sort"))
    (hfv : (ConLecheX86.F2.Prove.F7.mkFVarK T.V ndm).Meets 0 (label! "st_mk_fvar"))
    (hip : (ipwOKC T ndi).Meets 0 (label! "ib_inst_pis_with"))
    (hra : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T nda).Meets 0 (label! "ib_replace_apps"))
    (hnd : 72 ≤ nd ∧ ndm + 8 ≤ cStackSlack ∧ ndi + 56 ≤ cStackSlack ∧ nda + 8 ≤ cStackSlack) :
    (nccKC T nd).Meets 0 (label! "ib_nest_canon_crest") :=
  Canon.ncc_meets_codeK T (ConLecheX86.F2.Prove.F11.CrestCode.code_eq_text ▸ hk) nd hlz hso hfv hip hra hnd

end ConLecheX86.F2.Prove.F11.Crest
