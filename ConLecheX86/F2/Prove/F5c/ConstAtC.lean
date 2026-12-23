import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.M3a.Iota
import ConLecheX86.M3c.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F5c.ConstAtC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F5c
open_if_ns ConLecheX86.Prove.F5c
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

variable (V : KView) [XHost]

/-- **The contract of `const_ty_at`**: `rax` = the level-instantiated stored type of the constant of `k`, through
the cache T8 (EQUAL STATE). -/
def constTyAtK : Contract (KArgs V ConLecheX86.Prove.F5c.CK) :=
  rmC V { regs := ConLecheX86.Prove.F5c.CK.regs, res := ConLecheX86.Prove.F7.resH, need := 80 }
    (fun x fe _ => constTyAtFH fe (constTyComputeF2 fe) x.k) ConLecheX86.Prove.F7.fuelTop

/-- **The contract of `const_val_at`**: `rax` = the level-instantiated value of the definition of `k`, through the
cache T9 (EQUAL STATE). -/
def constValAtK : Contract (KArgs V ConLecheX86.Prove.F5c.CK) :=
  rmC V { regs := ConLecheX86.Prove.F5c.CK.regs, res := ConLecheX86.Prove.F7.resH, need := 80 }
    (fun x fe _ => constValAtFH fe (M3c.constValMissHF2 fe) x.k) ConLecheX86.Prove.F7.fuelTop

end ConLecheX86.F2.Prove.F5c
