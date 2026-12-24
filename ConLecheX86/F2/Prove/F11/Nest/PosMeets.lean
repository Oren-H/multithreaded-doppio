import ConLecheX86.F2.Prove.F11.Nest.PosStated
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest

variable (T : TierI) [XHost]

theorem ib_nest_pos_meets_fuel
    (hpos : ∀ {k : Nat} (_ : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
      (c nd f : Nat) (_ : 112 + c ≤ nd) (_ : c + 128 ≤ cStackSlack) (_ : nd + 112 ≤ cStackSlack)
      (_ : ∀ g, g < f → (ConLecheX86.F2.Prove.F11.Nest.Pos.npCf T nd g).Meets 0
        (Kraken.Labels.label! "ib_nest_pos"))
      (_ : ∀ g, g < f → (ConLecheX86.F2.Prove.F11.Nest.Pos.ncCf T nd g).Meets 0
        (Kraken.Labels.label! "ib_nest_cont"))
      (_ : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
      (_ : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
      (_ : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
      (_ : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
      (_ : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1"))
      (_ : (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
      (_ : (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len"))
      (_ : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill")),
      (ConLecheX86.F2.Prove.F11.Nest.Pos.npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (c nd f : Nat) (hnd : 112 + c ≤ nd) (hc : c + 128 ≤ cStackSlack)
    (hns : nd + 112 ≤ cStackSlack)
    (hself : ∀ g, g < f → (ConLecheX86.F2.Prove.F11.Nest.npCf T nd g).Meets 0
      (Kraken.Labels.label! "ib_nest_pos"))
    (hcont : ∀ g, g < f → (ConLecheX86.F2.Prove.F11.Nest.ncCf T nd g).Meets 0
      (Kraken.Labels.label! "ib_nest_cont"))
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hab : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hsl : (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill")) :
    (ConLecheX86.F2.Prove.F11.Nest.npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos") :=
  hpos hk c nd f hnd hc hns hself hcont hwh hno hfv hi1 hab hpi hsl hsf

end ConLecheX86.F2.Prove.F11.Nest
