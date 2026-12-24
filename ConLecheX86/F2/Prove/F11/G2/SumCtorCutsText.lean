import ConLecheX86.F2.Prove.F11.G2.SumCtorCuts
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 am_get_bind am_bind_ok am_bind_inv am_pure_inv am_unwrap viewApp_eq viewFVarTy_eq etag tagOf_eq tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok zx wpS_ent' roAcc_rd ro_agree sms sc St)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_sum_ctor := by rfl

end ConLecheX86.F2.Prove.F11.G2.SumCtor
