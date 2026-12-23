import ConLecheX86.F2.Prove.F11.Iota.BlockReadsLoop
import ConLecheX86.F2.Prove.F11.Iota.BlockReadsRules
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (IArgs ISig ibC ibWC IGeom IbRoom IbRoomOK IbRoomAcc IAt TierI)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota.BlockReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.BlockReads

variable (T : TierI) [XHost]

omit [XHost] in
/-- The code of `ib_block_reads` embedded here IS the reader's reading of the pinned text. -/
theorem code_eq_text : BlockReads.code = ConLecheX86.Text.F2.fn.ib_block_reads := by rfl

/-- **`ib_block_reads` meets its contract**, for the code at any placement `k` of a host program that holds it. -/
theorem block_reads_meets_code {k : Nat} (hk : XInfixAt BlockReads.code k) (L : EnvLink T.V) (nd nd1 nd2 : Nat)
    (h1 : 80 + nd1 ≤ nd) (h2 : 80 + nd2 ≤ nd) (hov : OvlRead T (crecV T L))
    (hio : (iotaRecOfC T L nd1).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (hrr : (ruleReadsC T L nd2).Meets 0 (Kraken.Labels.label! "ib_rule_reads")) :
    (blockReadsC T (crecV T L) nd).Meets 0 (Kraken.Labels.label! "ib_block_reads") := by
  intro a R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨-, hw⟩ := id hargs
  obtain ⟨-, -, -, -⟩ := id hacc
  have hKR : F2.Prove.F7.KRep T.V a.fe a.x a.σ := hargs.1.2.2.2.1
  obtain ⟨D, hD⟩ := hov a.S a.B a.x.env a.a.j0 a.a.cs
    ⟨a.fe, a.σ.store, a.x.img, hKR.2.2.1⟩ hw.1 hacc.1.2.2.1
  exact (cuts2 T (crecV T L) nd D a R ra t).runs_label
    (fun
      | .entry => r_entry T hk (crecV T L) nd D a R ra t
      | .loop g => r_loop T hk L nd nd1 h1 hio D a R ra t g
      | .rules h => r_rules T hk L nd nd2 h2 hrr D a R ra t h)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hD⟩ hmem

theorem ib_block_reads_meets (L : EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_block_reads k) (nd nd1 nd2 : Nat)
    (h1 : 80 + nd1 ≤ nd) (h2 : 80 + nd2 ≤ nd) (hov : OvlRead T (crecV T L))
    (hio : (iotaRecOfC T L nd1).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (hrr : (ruleReadsC T L nd2).Meets 0 (Kraken.Labels.label! "ib_rule_reads")) :
    (blockReadsC T (crecV T L) nd).Meets 0 (Kraken.Labels.label! "ib_block_reads") :=
  block_reads_meets_code T (code_eq_text ▸ hk) L nd nd1 nd2 h1 h2 hov hio hrr

end ConLecheX86.F2.Prove.F11.Iota.BlockReads
