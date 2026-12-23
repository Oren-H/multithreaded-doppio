import ConLecheX86.F2.Prove.F11.NestN.PosEntry
import ConLecheX86.F2.Prove.F11.NestN.PosMeets47
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.F11.NestN.Pos
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Prove.F11.G2.AbsSortsK
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestN.PosEntry
import ConLecheX86.Prove.F11.NestN.Pos
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA FlA shCtors ShapeHdr AbsA)
open ConLecheX86.F2.Prove.F11.G2 (allocIC flagsAtG absC)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)

variable [XHost] (T : TierI)

theorem ib_check_positivity_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k)
    (n0 n1 n2 n3 : Nat) (hn1 : n1 + 64 ≤ cStackSlack) (hn2 : n2 + 64 ≤ cStackSlack)
    (huni : (uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (hal : (allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hroot : (rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root"))
    (hz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T n1).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hle : (lvlEquivK T n2).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC T n3).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts")) :
    (posC T (max n0 (max n1 (max n2 (64 + n3))))).Meets 0 (Kraken.Labels.label! "ib_check_positivity") := by
  have hk' : XInfixAt PosCode.code k := by rw [code_eq_text_f2]; exact hk
  exact ib_check_positivity_meets_of_entry T hk n0 n1 n2 n3 hn1 hn2 (ConLecheX86.F2.Prove.F11.ibEC.meets_ibC T huni) hal hroot hz hle
    (ConLecheX86.F2.Prove.F11.ibEC.meets_ibC T hab)
    (fun a R ra t => r_entry T hk' n0 n1 n2 n3 hn1 hn2 huni hal hroot hz hle hab a R ra t)

end ConLecheX86.F2.Prove.F11.NestN.Nctx
