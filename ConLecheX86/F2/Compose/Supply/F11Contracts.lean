import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Values.Inf3
import ConLecheX86.F2.Compose.Values.PartF2C3
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenFixCode2
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text
import ConLecheX86.F2.Prove.Lvl.ZeronessMeetsText
import ConLecheX86.F2.Prove.Store.MkLParam2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose

open Kraken.X64.Parser

theorem supply_st_mk_lparam {code ro : Program}
    (hp : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: code)
    (hgf : ConLecheX86.Text.Version30.fn.st_gen_fix <:+: code) :
    ∀ [XHost] [HostOf code ro],
      ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0
        (Kraken.Labels.label! "st_mk_lparam") := by
  intro _ _
  exact (HostOf.placed (ro := ro) hp).elim fun _ hk =>
    (HostOf.placed (ro := ro) hgf).elim fun _ hg =>
      F2.Prove.Store.MkLParam.st_mk_lparam_meets hk
        (F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hg)

/-- The maker's contract at the cut, from the two cut facts. -/
theorem supply_st_mk_lparam_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0
        (Kraken.Labels.label! "st_mk_lparam") :=
  supply_st_mk_lparam (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix

/-! ## The seven at the cut, with no argument left -/

end ConLecheX86.F2.Compose
