import ConLecheX86.F2.Prove.Nat.Binop
import ConLecheX86.F2.Prove.Nat.BinopCodeText

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Binop

open ConLecheX86
open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells natSizeBytes_small resultRefused_small
  opRefusal_other)
open ConLecheX86.F2.Prove.Nat.Node
variable [XHost]

theorem nat_binop_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_binop k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbig : binopC.Meets dg (Kraken.Labels.label! "nat_big")) :
    binopC.Meets (dg + 16) (Kraken.Labels.label! "nat_binop") :=
  binop_meets_code (code_eq_text ▸ hk) dg hdg hmk hbig

end ConLecheX86.F2.Prove.Nat.Binop
