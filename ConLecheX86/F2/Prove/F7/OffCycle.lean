import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.M3c.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.OffCycle

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## Arguments and results -/

variable (V : KView) [XHost]

/-! ## The makers -/

/-- `st_mk_app(rdi f, rsi a)`: `mkAppH f a`. -/
def mkAppK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.HH) :=
  rmC V { regs := ConLecheX86.Prove.F7.HH.regs, res := resH, need := nd } (fun x _ _ => mkAppHF2 x.a x.b) fuelTop

/-- `st_mk_lam(rdi t, rsi b)`: `mkLamH t b`. -/
def mkLamK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.HH) :=
  rmC V { regs := ConLecheX86.Prove.F7.HH.regs, res := resH, need := nd } (fun x _ _ => mkLamHF2 x.a x.b) fuelTop

/-- `st_mk_fvar(rdi idx, rsi ty)`: `mkFVarH idx ty`. -/
def mkFVarK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.NH) :=
  rmC V { regs := ConLecheX86.Prove.F7.NH.regs, res := resH, need := nd } (fun x _ _ => mkFVarHF2 x.i x.h) fuelTop

/-- `st_mk_natlit(rdi v)`: `mkNatLitH v` (`v < 2^64`: the register's value). -/
def mkNatLitK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.N1) :=
  rmC V { regs := ConLecheX86.Prove.F7.N1.regs, res := resH, need := nd } (fun x _ _ => mkNatLitHF2 x.v) fuelTop

/-- `st_mk_proj(rdi s, rsi i, rdx e)`: `mkProjH s i e`. -/
def mkProjK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.HNH) :=
  rmC V { regs := ConLecheX86.Prove.F7.HNH.regs, res := resH, need := nd } (fun x _ _ => mkProjHF2 x.s x.i x.e) fuelTop

/-! ## The walks -/

/-- `inst1_m(rdi e, rsi v, rdx d)`: `Red.inst1 e v d` (con-leche `instantiate1`). -/
def inst1K (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.HHN) :=
  rmC V { regs := ConLecheX86.Prove.F7.HHN.regs, res := resH, need := nd } (fun x _ _ => Red.inst1F2 x.e x.v x.d) fuelTop

/-- `abs1(rdi e, rsi d, rdx 0)`: `abs1H e d` (con-leche `abstract1`). -/
def abs1K (nd : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := ConLecheX86.Prove.F7.HD.regs0, res := resH, need := nd } (fun x _ _ => abs1HF2 x.i x.d) fuelTop

end ConLecheX86.F2.Prove.F7
