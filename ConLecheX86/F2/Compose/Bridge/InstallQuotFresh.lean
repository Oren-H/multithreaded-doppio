import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Env.InstallQuotMeets
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.QuotWhole

open ConLecheX86.F2.Compose.Bridge (freshT FreshFrom wTg wTg_keep freshT_keep mkVC_fresh fresh_internE)
open ConLecheX86.F2.Prove.F7 (cacheWords2)

theorem lparam_one_intern (st : Store) (t : MachineData) (h : Handle) (st' : Store)
    (hm : st.mkLParam2 t.regs.rdi.toBitVec.toNat = some (h, st')) :
    ∃ v, st.internC2 v = some (h, st') ∧ ∀ w ∈ cacheWords2 v, w ∈ [2] := by
  refine ⟨.l (.param t.regs.rdi.toBitVec.toNat), ?_, fun w hw => ?_⟩
  · rw [Store.internC2_fixed rfl]; exact hm
  · unfold cacheWords2 at hw
    split at hw
    · cases hw
    · exact hw

theorem bvar_one_intern (st : Store) (t : MachineData) (h : Handle) (st' : Store)
    (hm : st.mkBVar2 t.regs.rdi.toBitVec.toNat = some (h, st')) :
    ∃ v, st.internC2 v = some (h, st') ∧ ∀ w ∈ cacheWords2 v, w ∈ [2] :=
  fresh_internE (v := .bvar t.regs.rdi.toBitVec.toNat) (fun _ _ he => by cases he)
    (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm)

variable [XHost]

/-- **`env_install_quot` at `freshT (wTg tv0) st0`**, for every `tv0 st0`: the bridge's hypothesis. -/
theorem env_install_quot_meets_fresh {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_quot k)
    (hcv : ConLecheX86.F2.Prove.Env.InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    (hlp : ∀ tv0, (ConLecheX86.F2.Prove.Store.mkLParamVC (wTg tv0)).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hbv : ∀ tv0, (ConLecheX86.F2.Prove.Store.mkBVarVC (wTg tv0)).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    ∀ (tv0 : StoreTImg) (st0 : Store),
      (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (freshT (wTg tv0) st0)).Meets
        ConLecheX86.Prove.Env.InstallQuot.D (Kraken.Labels.label! "env_install_quot") :=
  fun tv0 st0 =>
    ConLecheX86.F2.Prove.Env.InstallQuot.env_install_quot_meets hk hcv hlr (freshT (wTg tv0) st0)
      (freshT_keep (wTg_keep tv0) st0)
      (mkVC_fresh st0 lparam_one_intern (hlp tv0)) (mkVC_fresh st0 bvar_one_intern (hbv tv0)) happ hlam

end ConLecheX86.F2.Compose.Bridge.QuotWhole
