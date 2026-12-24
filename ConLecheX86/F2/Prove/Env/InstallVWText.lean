import ConLecheX86.F2.Prove.Env.InstallVW
import ConLecheX86.F2.Prove.Env.InstallWText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreCells2 StoreAcc2 HotCells HotCellsApp2 pack)
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (WkSlots LitView WkLitNames instStep)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.F2.Prove.Env.InstallBlock (vcells)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt CVAt LpsAt declTag)
open ConLecheX86.Prove.Env.InstallV (meets_refine_res getD_take_lt lim_eq eb_split KindRegs LsOK recCI cv_facts
  kind_ax kind_thm kind_defn lsOK_of_lpsAt declRest dw_split kAx_lt kThm_lt kDefn_lt)
open ConLecheX86.Prove.Env.InstallW (Kind kAx kThm kDefn)

namespace ConLecheX86.F2.Prove.Env.InstallV

variable [XHost]

theorem env_install_axiom_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_axiom k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kAx 1).Meets 0 (Kraken.Labels.label! "env_install_axiom") :=
  installVC_of_wC _ _ (fun y _ htag hci => kind_ax hci (Or.inl htag) y.rw) kAx_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_axiom_meets hk hcv)

/-- **`env_install_thm` at the view**: a theorem record (tag 3) installed as `thmInfo` (its value is not kept). -/
theorem env_install_thm_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_thm k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kThm 3).Meets 0 (Kraken.Labels.label! "env_install_thm") :=
  installVC_of_wC _ _ (fun y _ htag hci => kind_thm hci htag y.rw) kThm_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_thm_meets hk hcv)

/-- **`env_install_opaque` at the view**: an opaque record (tag 4) installed as `axiomInfo`. -/
theorem env_install_opaque_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_opaque k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kAx 4).Meets 0 (Kraken.Labels.label! "env_install_opaque") :=
  installVC_of_wC _ _ (fun y _ htag hci => kind_ax hci (Or.inr htag) y.rw) kAx_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_opaque_meets hk hcv)

/-- **`env_install_defn` at the view**: a definition record (tag 2) installed as `defnInfo` (value, hint, height). -/
theorem env_install_defn_meets_view {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_defn k)
    (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (installVC kDefn 2).Meets 0 (Kraken.Labels.label! "env_install_defn") :=
  installVC_of_wC _ _ (fun _ hd htag hci => kind_defn hd hci htag) kDefn_lt
    (ConLecheX86.F2.Prove.Env.InstallW.env_install_defn_meets hk hcv)

end ConLecheX86.F2.Prove.Env.InstallV
