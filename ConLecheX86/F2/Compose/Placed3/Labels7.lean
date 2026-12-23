import ConLecheX86Text.Version14
import ConLecheX86.Check.Final
import ConLecheX86Text.Checker5
import ConLecheX86.Prove.F7.G7aCode
import ConLecheX86.Prove.F7.G7aEtaCode
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.Infer.Code
import ConLecheX86.Prove.F7.InstSpine
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.F7.IotaCertsFull
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.Code

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

set_option maxRecDepth 1000000 in
theorem inf3l_F7_PropPw_code : ConLecheX86.F2.Prove.F7.PropPw.code <:+: ConLecheX86.Text.Version14.code :=
  List.IsInfix.trans (⟨(ConLecheX86.Text.Version14.fn.prop_pw).take 0, (ConLecheX86.Text.Version14.fn.prop_pw).drop 394, rfl⟩ : ConLecheX86.F2.Prove.F7.PropPw.code <:+: ConLecheX86.Text.Version14.fn.prop_pw) inf3_prop_pw

set_option maxRecDepth 1000000 in
theorem inf3l_F7_PropPwLsub_code : ConLecheX86.F2.Prove.F7.PropPwLsub.code <:+: ConLecheX86.Text.Version14.code :=
  List.IsInfix.trans (⟨(ConLecheX86.Text.Version14.fn.prop_pw).take 394, (ConLecheX86.Text.Version14.fn.prop_pw).drop 416, rfl⟩ : ConLecheX86.F2.Prove.F7.PropPwLsub.code <:+: ConLecheX86.Text.Version14.fn.prop_pw) inf3_prop_pw

end ConLecheX86.F2.Compose.Placed3
