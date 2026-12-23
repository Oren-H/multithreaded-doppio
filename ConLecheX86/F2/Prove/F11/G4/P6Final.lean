import ConLecheX86.F2.Prove.F11.G4.P6Close
import ConLecheX86.F2.Prove.F11.G4.P6Loop
import ConLecheX86.F2.Prove.F11.G4.P6Find
import ConLecheX86.F2.Prove.F11.G4.P6Ty
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Read
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.Final
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders (code code_eq_text)

variable [XHost] (T : TierI)

theorem ib_class_prefix_binders_meets_final (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_prefix_binders k)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmot : (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty"))
    (hmt : (mtC T (nd + 64)).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty")) :
    (pbC T (nd + 208)).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders") :=
  Close.ib_class_prefix_binders_meets_of_regions T nd hk hal
    (fun a R ra t g => Loop.r_loop T (code_eq_text ▸ hk) (nd + 208) nd (by omega) hmot a R ra t g)
    (fun a R ra t f => Find.r_find T (code_eq_text ▸ hk) (nd + 208) (nd + 64) (by omega) hmt a R ra t f)
    (fun a R ra t y => Ty.r_ty T (code_eq_text ▸ hk) (nd + 208) a R ra t y)

end ConLecheX86.F2.Prove.F11.G4.P6.Final
