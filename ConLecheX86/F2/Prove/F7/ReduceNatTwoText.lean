import ConLecheX86.F2.Prove.F7.ReduceNatTwo
import ConLecheX86.F2.Prove.F7.ReduceNatTop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open Kraken.X64.Parser
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat

noncomputable section

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat
open ConLecheX86.Prove.F7.RecEtaTele (any_drop zext32 to_any2)
open ConLecheX86.F2.Prove.F7.Loop (NatTwo natTwoC)
open ConLecheX86.Link.Head (natTwoHF2)
variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (nr : Nat)

/-- **`reduce_nat2` at the text.** -/
theorem reduce_nat2_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.reduce_nat k) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hBin : (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1)) : (natTwoC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat2") :=
  reduce_nat2_meets V K nr (code_eq_text ▸ hk) hV nd hnd hBin hMk f hKB

end

end ConLecheX86.F2.Prove.F7.ReduceNat
