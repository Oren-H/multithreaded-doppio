import ConLecheX86.F2.Prove.Nat.MakeMeets
import ConLecheX86.F2.Prove.Nat.MakeCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Make

open ConLecheX86 ConLecheX86.Pilot
variable [XHost]

theorem nat_make_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_make k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets dg (Kraken.Labels.label! "st_mk_bignat")) :
    makeC.Meets (dg + 16) (Kraken.Labels.label! "nat_make") :=
  make_meets_code (code_eq_text_f2 ▸ hk) dg hdg hnl hbn

end ConLecheX86.F2.Prove.Nat.Make
