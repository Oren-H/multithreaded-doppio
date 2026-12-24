import ConLecheX86.Prove.F9.DeclKindX
import ConLecheX86.Prove.F9.DeclKindText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.Prove.F9.Decl.Kind

open ConLecheX86.Prove.F9.ArmX (kindXC withTbl withTbl_pre)
variable [XHost] (I : Iface)

theorem declKindX_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9Decl2.fn.decl_kind k) {d : Nat}
    (hd : d ≤ 2 ^ 64) (ha : ArmsX I d) : (kindXC I none).Meets d (Kraken.Labels.label! "decl_kind") :=
  declKindX_meets_code I (code_eq_text ▸ hk) hd ha

end ConLecheX86.Prove.F9.Decl.Kind
