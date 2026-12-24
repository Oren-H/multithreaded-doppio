import ConLecheX86.F2.Prove.Nat.Big
import ConLecheX86.F2.Prove.Nat.BigCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells)
open ConLecheX86.Pilot (AddResult natAddC)
open ConLecheX86.Prove.Nat.Big (Fr FrameOK arena_split peel ite_cases refused_of_size ex3_intro)
open ConLecheX86.Prove.Exit
set_option linter.unusedSectionVars false
variable [XHost]

/-- **`nat_big` meets `binopC`.** For a binary operation `op` of con-leche's `NatBinOp` and the handles
`h1`, `h2` of two live natural literals `n1`, `n2` of a store whose images are in memory (the arena as 4-byte units),
with a limb space of fewer than `2^53` words: the call returns to its caller with the System V callee-saved
registers, the stack pointer, the thread pointer and the processor's constants kept, and `rax` the handle of the
model's result of `op` on `n1` and `n2` (a made natural literal, the two bool words, or at `a % 0` the node `h1`
itself, the store unchanged), con-leche refusing neither the operation nor the result; or it stops at one of the
three give-ups (`cl_reject`, `cl_decline`, `cl_exhausted`) with the caller's frame kept. Stack room `dg + 48`
whenever every function it calls meets its contract with room `dg`. -/
theorem nat_big_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.nat_big k) (dg : Nat)
    (hdg : dg + 48 < 2 ^ 64)
    (hview : ConLecheX86.F2.Prove.Nat.View.viewC.Meets dg (Kraken.Labels.label! "nat_view"))
    (hadd : ConLecheX86.Pilot.natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hsub : ConLecheX86.Prove.Nat.Sub.natSubC.Meets dg (Kraken.Labels.label! "nat_sub"))
    (hmul : ConLecheX86.Prove.Nat.natMulC.Meets dg (Kraken.Labels.label! "nat_mul"))
    (hdiv : ConLecheX86.Prove.Nat.natDivC.Meets dg (Kraken.Labels.label! "nat_divmod"))
    (hland : ConLecheX86.Prove.Nat.And.natAndC.Meets dg (Kraken.Labels.label! "nat_and"))
    (hlor : ConLecheX86.Prove.Nat.Or.natOrC.Meets dg (Kraken.Labels.label! "nat_or"))
    (hxor : ConLecheX86.Prove.Nat.Xor.natXorC.Meets dg (Kraken.Labels.label! "nat_xor"))
    (hcmp : ConLecheX86.Prove.Nat.Cmp.natCmpC.Meets dg (Kraken.Labels.label! "nat_cmp"))
    (hshl : ConLecheX86.Prove.Nat.natShlC.Meets dg (Kraken.Labels.label! "nat_shl"))
    (hshr : ConLecheX86.Prove.Nat.natShrC.Meets dg (Kraken.Labels.label! "nat_shr"))
    (hgcd : ConLecheX86.Prove.Nat.GcdLimbs.gcdC.Meets dg (Kraken.Labels.label! "nat_gcd_limbs"))
    (hpow : ConLecheX86.Prove.Nat.PowLimbs.powC.Meets dg (Kraken.Labels.label! "nat_pow_limbs"))
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hmakeP : ConLecheX86.F2.Prove.Nat.Make.makePlacedC.Meets dg (Kraken.Labels.label! "nat_make"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    binopC.Meets (dg + 48) (Kraken.Labels.label! "nat_big") :=
  big_meets_code (code_eq_text ▸ hk) dg hdg hview hadd hsub hmul hdiv hland hlor hxor hcmp hshl hshr hgcd
    hpow hmake hmakeP hnl

end ConLecheX86.F2.Prove.Nat.Big
