import ConLecheX86.Prove.F9.DeclKindX
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F9.DeclKindXText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Decl.Kind

theorem code_f2 : ConLecheX86.Text.F2.fn.decl_kind = ConLecheX86.Text.F9Decl2.fn.decl_kind :=
  ConLecheX86.F2.Tie.Checker5_decl_kind_f2.trans ConLecheX86.Compose.CutTieC3.F9Decl2_decl_kind_c3

variable [XHost]

theorem declKindX_meets_f2 (I : ConLecheX86.Prove.F9.Decl.Iface) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.decl_kind k) {d : Nat} (hd : d ≤ 2 ^ 64)
    (ha : ConLecheX86.Prove.F9.Decl.Kind.ArmsX I d) :
    (ConLecheX86.Prove.F9.ArmX.kindXC I none).Meets d (Kraken.Labels.label! "decl_kind") :=
  ConLecheX86.Prove.F9.Decl.Kind.declKindX_meets I (code_f2 ▸ hk) hd ha

end ConLecheX86.F2.Prove.F9.Decl.Kind
