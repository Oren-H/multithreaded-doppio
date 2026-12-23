import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestN
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN

section KC

variable [XHost] (T : TierI)

/-- **`ib_pi_doms_occ` keeping the env image**: `pdC` whose post also gives `x'.env = a.x.env`
(as `instTypeKC`). -/
def pdKC : Contract (IArgs T ConLecheX86.Prove.F11.NestN.PdA) :=
  ibEC T ConLecheX86.F2.Prove.F11.NestN.pdSig (fun x _ => @piDomsOcc RState T.I x.hs x.lo x.hi x.m x.e)
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end KC

end ConLecheX86.F2.Prove.F11.NestN
