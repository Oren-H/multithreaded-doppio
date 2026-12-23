import ConLecheX86.Prove.F11.Iota.Contracts

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.Env (EnvImg EnvRep CRecOK entOff)
open ConLecheX86.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.Prove.F11.Blk

/-- `pushAll` pushes each constant to the front of the overlay list, in order. -/
theorem iovl_pushAll_ovl : ∀ (cs : List CInfoH) (fe : EnvV), (EnvV.pushAll cs fe).ovl = cs.reverse ++ fe.ovl
  | [], _ => rfl
  | c :: cs, fe => by
    show (EnvV.pushAll cs (fe.push c)).ovl = _
    rw [iovl_pushAll_ovl cs, List.reverse_cons, List.append_assoc]
    rfl

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Blk
