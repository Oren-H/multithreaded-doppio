import ConLecheX86.F2.Prove.F9.PinsC.SubstConst0
import ConLecheX86.F2.Prove.F9.PinsC.SubstConst0BaseText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsC.SC0

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Prove.F9.PinsC.SCA (lp_proj_facts lp_wpS_open3 lp_mk_give)
open ConLecheX86.F2.Prove.F9.PinsC.SCA (mkProjVC2 qStep_all)
variable [XHost]

/-- **`subst_const0`, the pinned text**, placed anywhere: it meets
`substConst0C T` for every view `T` of the other tables that `st_mk_app` keeps and that gives the names' declaration
words, given the contracts of `st_mk_app` and of `st_mk_proj` over `T`. -/
theorem subst_const0_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.subst_const0 k) (T : Tables2)
    (hkeep : TablesKeep2 T) (hdecl : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hmk : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0") :=
  substConst0_meets_code (code_eq_text ▸ hk) T hkeep hdecl hpj hmk

end ConLecheX86.F2.Prove.F9.PinsC.SC0
