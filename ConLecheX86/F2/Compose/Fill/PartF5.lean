import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import AsmRead
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.F5.Wscoped2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open ConLecheX86.Prove.Store (Tables2 TablesKeep2)
open ConLecheX86.Prove.F5
open_if_ns ConLecheX86.F2.Prove.F5

namespace ConLecheX86.F2.Compose.Fill.PartF5
open_if_ns ConLecheX86.Compose

variable [XHost]

/-- Field `AllF5.spine_len`: `spine_len` meets `spineLenC` at every placement of `spine.s`. -/
theorem f5_spine_len {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") :=
  Spine.spine_len_meets_f2 hk

/-- Field `AllF5.spine_fill`: `spine_fill` meets `spineFillC` at the same placement of `spine.s`. -/
theorem f5_spine_fill {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") :=
  Spine.spine_fill_meets_f2 hk

/-- Field `AllF5.wscoped`, at the CUT's text and contract (WSC2): `walk_wrap`'s contract is the callee's and
stays a hypothesis, which `allF5_of` discharges from `AllF8.walk_wrap`. -/
theorem f5_wscoped {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.wscoped k)
    (hwr : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    F2.Prove.F5.Wscoped2.wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped") :=
  ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2_meets_text hk hwr

/-- Field `AllF5.has_loose_bvar`. The memo walk's contract (`hgm` of `HLB.has_loose_bvar_meets`) is
`HLB.goMC_meets` at the field's own placement: `HLB.code = codeH ++ codeI ++ codeG ++ codeM` is the text
(`HLB.code_eq_text`), so `hk` places `codeM` (elements 99..224 of `has_loose_bvar.s`) and `codeG` inside it, and
`goMC_meets` takes both from `hk`; no new binder. -/
theorem f5_has_loose_bvar {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k) :
    ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar") :=
  ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_meets hk
    (ConLecheX86.F2.Prove.F5.HLB.goMC_meets hk)

/-- Field `AllF5.has_loose_bvar_in`, at the SAME placement: `has_loose_bvar.s` holds both functions, and
`has_loose_bvar` is the tail jump into `has_loose_bvar_in` with the window `1`. The memo walk's contract comes
from the same placement, as in `f5_has_loose_bvar`. -/
theorem f5_has_loose_bvar_in {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k) :
    ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets hk
    (ConLecheX86.F2.Prove.F5.HLB.goMC_meets hk)

/-- Field `AllF5.mk_app_n`: for every tables view the hot makers keep and every reservation below the bound,
with `st_mk_app`'s contract at the maker's own reservation `0` (that is `AllF2`'s field), raised here. -/
theorem f5_mk_app_n {T : Tables2} {dg k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n k)
    (hT : TablesKeep2 T) (hdg : dg + 32 < 2 ^ 64)
    (hmk : F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n") :=
  ConLecheX86.F2.Prove.F5.MkAppN.mk_app_n_meets hk T hT hdg (hmk.mono_room (Nat.zero_le dg) (by omega))

end ConLecheX86.F2.Compose.Fill.PartF5
