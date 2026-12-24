import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Closed.PartIotaRec
import ConLecheX86.F2.Compose.Closed.Pw
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.IsPropType
import ConLecheX86.F2.Prove.F7.PropPwLsub
import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Regions
import ConLecheX86.F2.Compose.Bridge.PwmInM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.F2.Prove.F7.IsPropTypeText
import ConLecheX86.F2.Prove.Env.EnvFindTableText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Compose.KnotM

open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Closed.PartIotaRec (IotaRecPlaced IotaRecMore)

variable [XHost]

/-! ## The bundle at the map view -/

section Chain

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-! ## The producer chain at the map view -/

theorem lZeroSlot_KVM :
    ConLecheX86.F2.Prove.F7.LZeroSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) := by
  intro fe st img hs himg hh
  have hh' : ConLecheX86.Prove.View.HOKW fe st hs := hh
  exact ConLecheX86.Prove.View.lzero_of_pins himg.wf hh'.bi

theorem is_prop_type_closed_ofM :
    ∀ {k : Nat} (n : Nat), XInfixAt ConLecheX86.Text.F2.fn.is_prop_type k →
      ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
        (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n →
      (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
        ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv") →
      (ConLecheX86.F2.Prove.F7.isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
        (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0
        (Kraken.Labels.label! "is_prop_type") :=
  fun n hk hK hlv =>
    ConLecheX86.F2.Prove.F7.IsPropType.is_prop_type_meets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) hk n hK hlv (lZeroSlot_KVM M L)

theorem is_prop_type_closedM
    (hlv : ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) m).Meets 0
      (Kraken.Labels.label! "lvl_equiv")) :
    ∀ {k : Nat} (n : Nat), XInfixAt ConLecheX86.Text.F2.fn.is_prop_type k →
      ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
        (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n →
      ∀ {ke ks kl ksu kls klm kli klz kg kp kgf : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv ke →
      XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify ks →
      XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl →
      XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst ksu →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc kls →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax klm →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax kli →
      XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero klz →
      XInfixAt ConLecheX86.Text.F2.fn.leqv_get kg →
      XInfixAt ConLecheX86.Text.F2.fn.leqv_put kp →
      XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kgf →
      (ConLecheX86.F2.Prove.F7.isPropC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
        (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0
        (Kraken.Labels.label! "is_prop_type") := by
  intro k n hk hK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact is_prop_type_closed_ofM M L n hk hK (hlv ConLecheX86.Prove.F7.fuelTop)

end Chain

end ConLecheX86.F2.Compose.KnotM
