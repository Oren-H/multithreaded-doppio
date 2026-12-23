import ConLecheX86.F2.Prove.F11.G4.P5GrtMeets
import ConLecheX86.F2.Prove.F11.G4.Part144.RecTysOkMeets
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P5.Stated
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5
open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

theorem ib_class_rec_tys_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok k)
    (mode : ConLeche.CheckMode) (nd nc : Nat) (hnc : nc + 80 ≤ nd)
    (hgrt : (ConLecheX86.F2.Prove.F11.G4.P5.grtC T nc).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty"))
    (hef : (envFindK T nc).Meets 0 (Kraken.Labels.label! "env_find"))
    (hls : (litShapeK T nc).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hnn : (nameNodupIC T nc).Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hlb : (hasLooseBVarInK T nc).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlp : (allLPK T nc).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (constsResolveK T nc).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hMH : (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nc).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hin : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T nc).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok") :=
  ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Meets.ib_class_rec_tys_ok_meets T hk mode nd nc hnc hgrt hef hls hnn hlb hlp
    hcr hMH hin hes hdq hal

end ConLecheX86.F2.Prove.F11.G4.P5.Stated
