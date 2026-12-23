import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable (T : TierI) [XHost]

/-- **`ib_open_pis(rdi n, rsi e, rdx i)`** in the `ibEC` form: `openPisIC T nd`'s signature and model (word for
word), the image's environment unchanged at the return (`x'.env = a.x.env`). -/
def openPisEC (nd : Nat) : Contract (IArgs T OpA) :=
  ibEC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
             t.regs.rdx.toBitVec.toNat = x.i ∧ LiveE σ.store x.e,
           res := resOpen, need := nd,
           out := fun x v s rt rt' => match v with
             | none => memRegion rt (rt'.toNat - rt.toNat)
             | some (fvs, _) => ⌜fvs.length = x.n⌝ ∗ RoomWith rt rt' s.regs.rdx.toBitVec (4 * fvs.length)
                 (IbList s.regs.rdx.toBitVec (fvs.map (BitVec.ofNat 32))) }
    (fun x _ => @openPisAtFvarsFF2 RState T.I x.n x.e x.i) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11
