import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Nat.BigOps1
import ConLecheX86.F2.Prove.Nat.BigOps2
import ConLecheX86.F2.Prove.Nat.BigOps3
import ConLecheX86.F2.Prove.Nat.BigPow
import ConLecheX86.F2.Prove.Nat.BigBits
import ConLecheX86.F2.Prove.Nat.BigEntry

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

/-- **`nat_big` (the blocks) meets `binopC`** at every placement, with stack room `dg + 48`, when every function
it calls meets its contract with room `dg`. The regions are the cuts of `cuts dg x R ra t`; the fixpoint of the
loop layer (`Cuts.runs_label`) closes them at the entry. -/
theorem big_meets_code {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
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
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    binopC.Meets (dg + 48) (Kraken.Labels.label! "nat_big") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label
    (fun
      | .entry => r_entry hk dg hdg hview x R ra t
      | .op .add => r_add hk dg hdg hadd x R ra t
      | .op .sub => r_sub hk dg hdg hsub x R ra t
      | .op .mul => r_mul hk dg hdg hmul x R ra t
      | .op .pow => r_pow hk dg hdg x R ra t
      | .op .beq => r_beq hk dg hdg hcmp x R ra t
      | .op .ble => r_ble hk dg hdg hcmp x R ra t
      | .op .div => r_div hk dg hdg x R ra t
      | .op .mod => r_mod hk dg hdg x R ra t
      | .op .gcd => r_gcd hk dg hdg hgcd x R ra t
      | .op .land => r_land hk dg hdg hland x R ra t
      | .op .lor => r_lor hk dg hdg hlor x R ra t
      | .op .xor => r_xor hk dg hdg hxor x R ra t
      | .op .shiftLeft => r_shl hk dg hdg hshl x R ra t
      | .op .shiftRight => r_shr hk dg hdg hshr x R ra t
      | .bits c => r_bits hk dg hdg hshl x R ra t c
      | .gen => r_gen hk dg hdg hpow x R ra t
      | .make v lsp' => r_make hk dg hdg hmake x R ra t v lsp'
      | .lit one => r_lit hk dg hdg hnl x R ra t one
      | .bool b => r_bool hk dg hdg x R ra t b
      | .dm o mm => r_dm hk dg hdg hdiv x R ra t o mm)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2⟩ hmem

/-- **`nat_big` meets `binopC`.** For a binary operation `op` of con-leche's `NatBinOp` and the handles
`h1`, `h2` of two live natural literals `n1`, `n2` of a store whose images are in memory (the arena as 4-byte units),
with a limb space of fewer than `2^53` words: the call returns to its caller with the System V callee-saved
registers, the stack pointer, the thread pointer and the processor's constants kept, and `rax` the handle of the
model's result of `op` on `n1` and `n2` (a made natural literal, the two bool words, or at `a % 0` the node `h1`
itself, the store unchanged), con-leche refusing neither the operation nor the result; or it stops at one of the
three give-ups (`cl_reject`, `cl_decline`, `cl_exhausted`) with the caller's frame kept. Stack room `dg + 48`
whenever every function it calls meets its contract with room `dg`. -/
theorem nat_big_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.nat_big k) (dg : Nat)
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
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) :
    binopC.Meets (dg + 48) (Kraken.Labels.label! "nat_big") :=
  big_meets_code (code_eq_text ▸ hk) dg hdg hview hadd hsub hmul hdiv hland hlor hxor hcmp hshl hshr hgcd
    hpow hmake hnl

end ConLecheX86.F2.Prove.Nat.Big
