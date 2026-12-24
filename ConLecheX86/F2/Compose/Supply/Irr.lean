import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Prove.Nat.And
import ConLecheX86.F2.Prove.Nat.Or
import ConLecheX86.F2.Prove.Nat.Xor
import ConLecheX86.F2.Prove.Nat.Sub
import ConLecheX86.F2.Prove.Nat.Cmp
import ConLecheX86.F2.Prove.Nat.Mul
import ConLecheX86.F2.Prove.Nat.Mul1Add
import ConLecheX86.F2.Prove.Nat.Divmod
import ConLecheX86.F2.Prove.Nat.Shl
import ConLecheX86.F2.Prove.Nat.Shr
import ConLecheX86.Prove.Nat.FromDec
import ConLecheX86.Prove.Nat.SuccPred
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Nat.PowLimbs
import ConLecheX86.F2.Prove.Nat.GcdLimbs
import ConLecheX86.F2.Prove.Nat.PowLimbs
import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.Binop
import ConLecheX86.F2.Prove.Nat.FromDecCode
import ConLecheX86.F2.Prove.Nat.MakeCode
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.SuccPredCode
import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Labels12
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Prove.F7.M2c.CtorView
import ConLecheX86.F2.Prove.F5c.LiftCty
import ConLecheX86.F2.Prove.F5c.LiftCval
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.Hand.Lx.LiftCtyX
import ConLecheX86.F2.Prove.Walk.GoNBase
import ConLecheX86.F2.Prove.Walk.LiftGoMeets
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftGoE
import ConLecheX86.Prove.F5.InstLiftGoRBin
import ConLecheX86.Prove.F5.InstLiftGoRLet
import ConLecheX86.F2.Prove.F5.InstLiftGoRMiss
import ConLecheX86.F2.Prove.F5.InstLiftTop
import ConLecheX86.F2.Prove.F5.InstLiftGoRBin
import ConLecheX86.F2.Prove.F5.InstLiftGoRLet
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F5.Wscoped2Stated
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.Values.PartF7Shared
import ConLecheX86.Hand.Compose.CtCalleesXC3Dis

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.Irr

variable [XHost]

namespace Hyp

end Hyp

variable [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]

/-! ## `inst_rev_range_m` and `inst1_m` in knot form -/

/-! ## `reduce_nat`, the first of `WhnfF7Open`'s two hypotheses -/

/-! ## `unfold_def`, the second -/

theorem shared_checker3 : ConLecheX86.F2.Compose.F7Shared := by
  obtain ⟨h_len, h_fill, h_lbv, h_const, h_proj⟩ := ConLecheX86.F2.Compose.Values.PartF7.fields_at_f2
  exact
    { spineLen := h_len
      spineFill := h_fill
      hasLooseBVarIn := h_lbv
      wscoped := ConLecheX86.F2.Compose.Values.PartF7.wscoped_of_placed ConLecheX86.Text.Version30.rodata
        (fun hk hwr => ConLecheX86.F2.Prove.F5.Wscoped2Stated.wscoped2_meets_text hk hwr)
        ConLecheX86.F2.Compose.Placed3.inf3_wscoped ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
      mkConst := h_const
      mkProj := h_proj }

end ConLecheX86.F2.Compose.Supply.Irr
