import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeERStrip
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeESpine
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeERun
import ConLecheX86.Prove.F11.G4T.FieldsAgreeRStrip

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree

variable (T : TierI) [XHost]

/-- **`ib_class_fields_agree` meets `fieldsAgreeEC T nd`** wherever the text `ib_class_fields_agree.s` is placed,
given the loop region and the callees: `ib_strip_pis`, `ib_tmaj_at`, `ib_class_nodes_agree` (`nodesAgreeEC T nn`). -/
theorem fa_meets_text_of_LE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_fields_agree k)
    (nd nn ndt : Nat) (hn : 64 + nn ≤ nd) (ht : ndt + 112 ≤ nd) (hL : LoopRegionE T nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hta : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T ndt).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hna : (nodesAgreeEC T nn).Meets 0 (Kraken.Labels.label! "ib_class_nodes_agree")) :
    (fieldsAgreeEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree") :=
  have hk' : XInfixAt ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode k := XInfixAt.append_left (b := ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.naCode) (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.code_split ▸ code_eq_text ▸ hk)
  fa_meets_of_regionsE T hk' nd (by omega) hL (fr_stripE T hk' nd ndt ht hsp hta) (spine_regionE T hk' nd nn hn hna)

theorem fa_meets_text_of_LE2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_fields_agree k)
    (nd nn ndt nd1 nd2 : Nat) (hn : 64 + nn ≤ nd) (ht : ndt + 112 ≤ nd) (hn1 : 64 + nd1 ≤ nn)
    (hn2 : 64 + nd2 ≤ nn) (hL : LoopRegionE T nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hta : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T ndt).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd1).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hk53 : (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd2).Meets 0 (Kraken.Labels.label! "ib_target_k53")) :
    (fieldsAgreeEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree") :=
  fa_meets_text_of_LE T hk nd nn ndt hn ht hL hsp hta (ib_class_nodes_agree_meetsE T hk nn nd1 nd2 hn1 hn2 hpd hk53)

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
