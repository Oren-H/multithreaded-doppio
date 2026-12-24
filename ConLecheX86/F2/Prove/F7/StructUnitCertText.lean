import ConLecheX86.F2.Prove.F7.StructUnitCert
import ConLecheX86.F2.Prove.F7.G7aText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5.Spine (app_kids appFnS_app appFnS_other tag_app_iff live_facts tag_byte)

namespace ConLecheX86.F2.Prove.F7.StructUnitCert

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructUnitCert

/-- **`struct_unit_cert` meets its contract.** The code the reader reads from the pinned text of
`struct_unit_cert`, placed anywhere in any host program, meets `structUnitCertC W K n` whenever the
knot's entries meet theirs at rank `n` and `unit_like_loop` meets its contract at model fuel `unitLikeFuel`: for
every model state the bytes stand for (`KRep`), live expression handles `a`, `b` in `rdi`, `rsi` and depth `d`
in `rdx`, the call returns `rax` = the value of `structUnitCertH eager (K fe n eager) fe d a b` with the new
state's image in memory, or ends at a give-up. -/
theorem struct_unit_cert_meets [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.struct_unit_cert k) (n : Nat) (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hul : (unitLikeLoopC W K n ConLeche.unitLikeFuel).Meets 0 (Kraken.Labels.label! "unit_like_loop")) :
    (structUnitCertC W K n).Meets 0 (Kraken.Labels.label! "struct_unit_cert") :=
  struct_unit_cert_meets_code W K (StructUnitCert.code_eq_text ▸ hk) n hK hul

end ConLecheX86.F2.Prove.F7.StructUnitCert
