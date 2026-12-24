import ConLecheX86.F2.Prove.F11.Leaf.FamTele
import ConLecheX86.F2.Prove.F11.Leaf.FamTeleCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf hiding EnvLink
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Leaf.FamTele

open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F11.Leaf.FamTeleCode (code)
open ConLecheX86.F2.Prove.F11.G0 (RArgs ArenaR Arena ArenaAcc piResultC)
variable [XHost]

theorem ib_family_telescope_meets [XHost] (T : TierI) (L : EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_family_telescope k)
    (c nd : Nat) (hnd : 32 + c ≤ nd)
    (hpr : (@piResultC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hwt : (whnfTeleK T c).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (mkSortK T c).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hcl : (closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
    ∀ mode : ConLeche.CheckMode,
      (famTeleXK T mode L nd).Meets 0 (Kraken.Labels.label! "ib_family_telescope") := by
  rw [← ConLecheX86.F2.Prove.F11.Leaf.FamTeleCode.code_eq_text] at hk
  intro mode x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T mode L nd x R ra t).runs_label (fun
      | .entry => r_entry hk T mode L hnd hpr hwt hms hcl x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, StackOK.ret hstk (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F11.Leaf.FamTele
