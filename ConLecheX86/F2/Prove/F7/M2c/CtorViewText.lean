import ConLecheX86.F2.Prove.F7.M2c.CtorView
import ConLecheX86.F2.Prove.F7.M2c.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c.CtorView

open ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.M2c.Code
open ConLecheX86.Prove.F7.M2c.CtorView (run_head run_find run_ctor wpS_rd rd_fld0 rdok_fld0 zx_ofNat32
  ofNat_eq_lit ofNat_ne_lit end_any any_here any_skip any_last any_chain)

section Meets

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView)

theorem ctor_view_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.major_to_ctor k) (nd : Nat)
    (hnd : 16 ≤ nd)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (ctorViewK W nd).Meets 0 (Kraken.Labels.label! "ctor_view") :=
  ctorView_meets_code W (X86WP.infix_append_left (code_eq_text ▸ hk)) nd hnd hsl hf

end Meets

end ConLecheX86.F2.Prove.F7.M2c.CtorView
