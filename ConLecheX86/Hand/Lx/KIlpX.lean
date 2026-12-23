import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

namespace LxK

variable [XHost] (W : KView)

/-- The registers of `inst_lparams_x`: those of `inst_lparams` (`ILA.regsE`), and the values' list `vsL` is the
payload of the level-list node `us` of the store, from arena unit `us + 4`. -/
def regsX (σ : RState) (a : ConLecheX86.Prove.F7.ILA) (t : MachineData) : Prop :=
  ConLecheX86.Prove.F7.ILA.regsE σ a t ∧ ∃ us : Nat, a.vs = .arena (us + 4) ∧ σ.store.viewLs? us = some a.vsL ∧ us < 2 ^ 32

/-- The signature of `inst_lparams_x` (need `nd`): `inst_lparams`'s with the registers' clause `regsX`. -/
def sigX (nd : Nat) : ConLecheX86.Prove.F7.KSig ConLecheX86.Prove.F7.ILA Nat :=
  { regs := regsX, res := ConLecheX86.Prove.F7.resH, xcells := ConLecheX86.Prove.F7.ILA.xcells, xacc := ConLecheX86.Prove.F7.ILA.xacc, need := nd }

/-- The caller's facts about the image: those of `inst_lparams` (`ILA.xi`), and with the overlay empty and pairs
to read, the names are the `lps` list at u32 cell `q ≥ 1` of ENV's words, the list below ENV's top, its count at
cell `q - 1`; the levels' node `us ≠ 0`; fewer than `2^32` pairs. -/
def xiX (a : ConLecheX86.Prove.F7.ILA) (xi : KImg (KView.withEnv W)) : Prop :=
  ConLecheX86.F2.Prove.F7.ILA.xi W a xi ∧
    (xi.env.n = 0 → a.n = 0 ∨
      ∃ q us : Nat, a.ks = .env xi.env.eb q ∧ a.vs = .arena (us + 4) ∧ 1 ≤ q ∧ us ≠ 0 ∧
        q + a.ksL.length ≤ 2 * xi.env.et ∧
        ConLecheX86.Prove.F5c.u32Of (xi.env.ews.take xi.env.et) (q - 1) = a.ksL.length ∧ a.n < 2 ^ 32)

/-- **`inst_lparams_x` in the knot form** (`fuelTop`; need `nd`): `Red.instLPHF2 ksL vsL e`, as `instLPK`, at the
registers' clause `regsX` and the caller's facts `xiX`. -/
def instLPXK (nd : Nat) : Contract (KArgs (KView.withEnv W) ConLecheX86.Prove.F7.ILA) :=
  rmCX (KView.withEnv W) (sigX nd) (xiX W) (fun x _ _ => Red.instLPHF2 x.ksL x.vsL x.h) fuelTop

end LxK

end ConLecheX86.F2.Prove.F7
