import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.M3a.IotaOps
import ConLecheX86.M3a.SubstL
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.KWalk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## u32 lists at an address -/

/-- The word list of the environment area whose list base is `base`. -/
def areaWs (e : ConLecheX86.Prove.Env.EnvImg) (base : BitVec 64) : List (BitVec 64) := if base = e.eb then e.ews else e.rws

/-- The first `n` cells at the place hold the first `n` of `L`: in the arena below its top (no maker changes them),
in an environment area (read only inside the knot), or in the buffer. -/
def KLoc.Holds (img : StoreImg2) (e : ConLecheX86.Prove.Env.EnvImg) (n : Nat) (L : List Handle) : ConLecheX86.Prove.F7.KLoc → Prop
  | .arena q => q + n ≤ img.top ∧ ∀ i, i < n → (img.us.getD (q + i) 0).toNat = L.getD i 0
  | .env base q => (base = e.eb ∨ base = e.rb) ∧ q + n ≤ 2 * (areaWs e base).length ∧
      ∀ i, i < n → ConLecheX86.Prove.F7.u32W (areaWs e base) (q + i) = L.getD i 0
  | .buf a cs => n ≤ cs.length ∧ a.toNat + 4 * cs.length ≤ 2 ^ 64 ∧
      ∀ i, i < n → (cs.getD i 0).toNat = L.getD i 0

section Acc

variable [XHost]

end Acc

/-! ## `inst_lparams` and `lvl_subst`: two lists and a handle -/

/-- The caller's facts about the image: both lists lie where the registers say. -/
def ILA.xi [XHost] (W : KView) (x : ConLecheX86.Prove.F7.ILA) (xi : KImg (KView.withEnv W)) : Prop :=
  ConLecheX86.F2.Prove.F7.KLoc.Holds xi.img xi.env x.n x.ksL x.ks ∧
    ConLecheX86.F2.Prove.F7.KLoc.Holds xi.img xi.env x.n x.vsL x.vs

/-! ## `inst_rev_range_m`: a handle, a range of u32 cells, a depth -/

/-! ## The forms -/

section Forms

variable [XHost] (W : KView)

/-- **`inst_lparams` in the knot form** (`fuelTop`; need `nd`): `Red.instLPH ksL vsL e`. -/
def instLPK (nd : Nat) : Contract (KArgs (KView.withEnv W) ConLecheX86.Prove.F7.ILA) :=
  rmCX (KView.withEnv W)
    { regs := ConLecheX86.Prove.F7.ILA.regsE, res := resH, xcells := ConLecheX86.Prove.F7.ILA.xcells, xacc := ConLecheX86.Prove.F7.ILA.xacc, need := nd } (ILA.xi W)
    (fun x _ _ => Red.instLPHF2 x.ksL x.vsL x.h) fuelTop

/-- **`lvl_subst` in the knot form** (`fuelTop`; need `nd`): `Red.substLH ksL vsL u`. -/
def lvlSubstK (nd : Nat) : Contract (KArgs (KView.withEnv W) ConLecheX86.Prove.F7.ILA) :=
  rmCX (KView.withEnv W)
    { regs := ConLecheX86.Prove.F7.ILA.regsU, res := ConLecheX86.Prove.F7.resLv, xcells := ConLecheX86.Prove.F7.ILA.xcells, xacc := ConLecheX86.Prove.F7.ILA.xacc, need := nd } (ILA.xi W)
    (fun x _ _ => Red.substLHF2 x.ksL x.vsL x.h) fuelTop

end Forms

section RangeForm

variable [XHost] (V : KView)

def instRevRangeK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.RangeA) :=
  rmC V { regs := ConLecheX86.Prove.F7.RangeA.regs, res := resH, xcells := ConLecheX86.Prove.F7.RangeA.xcells, xacc := ConLecheX86.Prove.F7.RangeA.xacc, need := nd }
    (fun x _ _ => Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d) fuelTop

end RangeForm

end ConLecheX86.F2.Prove.F7
