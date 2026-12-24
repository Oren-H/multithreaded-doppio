import ConLecheX86.F2.Prove.F7.Infer.BindCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

/-- `BMem` in the text's addressing: the six cells from `rbp` (`q`) down, `stk` at `q + nm * 4`. -/
def TMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r q : BitVec 64) (pi : Bool) (nm : Nat) (fw sw : List (BitVec 32))
    (w24 w16 : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗
    ((q - 48#64) ↦₆₄ BitVec.ofNat 64 (cOf nm)) ∗ ((q - 40#64) ↦₆₄ BitVec.ofNat 64 nm) ∗
    ((q - 32#64) ↦₆₄ BitVec.ofNat 64 (armTag pi)) ∗ ((q - 24#64) ↦₆₄ w24) ∗ ((q - 16#64) ↦₆₄ w16) ∗
    ((q - 8#64) ↦₆₄ pw) ∗
    X86WP.Heap.pointsToWords32 q fw ∗ X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 nm * 4#64) sw ∗
    memRegion (q + BitVec.ofNat 64 (8 * nm)) (cOf nm - 48 - 8 * nm) ∗ BFrame ra t ∗ R

theorem bmem_text {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData}
    {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc : Nat} {r q : BitVec 64} {pi : Bool} {nm : Nat} {fw sw : List (BitVec 32)}
    {w24 w16 : BitVec 64} (hq : q = r + 48#64) :
    BMem W pw y R ra t xc φc r q pi nm fw sw w24 w16 = TMem W pw y R ra t xc φc r q pi nm fw sw w24 w16 := by
  subst hq
  have e0 : r + 48#64 - 48#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : r + 48#64 - 40#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 48#64 - 32#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 48#64 - 24#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 48#64 - 16#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 48#64 - 8#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 48#64 + BitVec.ofNat 64 nm * 4#64 = r + 48#64 + BitVec.ofNat 64 (4 * nm) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  simp only [BMem, TMem, e0, e1, e2, e3, e4, e5, e6]

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out
