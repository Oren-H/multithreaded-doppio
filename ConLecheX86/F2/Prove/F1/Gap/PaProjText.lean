import ConLecheX86.F2.Prove.F1.Gap.PaProj
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaProj (regs)

namespace ConLecheX86.F2.Prove.F1.Gap.PaProj

open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.Gap.Lit ConLecheX86.F2.Prove.F1.IdTail

/-- The code is the text's. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pa_proj := by rfl

variable [XHost]

/-- **`pa_proj` meets the appliers' contract** over the id maps of any order. -/
theorem pa_proj_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_proj k) (V : Tables2) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (hmk : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dg (Kraken.Labels.label! "st_mk_proj")) :
    (applyG V LineRec.expr exprEntryF2 regs).Meets (dg + 16) (Kraken.Labels.label! "pa_proj") := by
  refine applyG_of_gb (fun x R ra t hcall hargs hacc hstk => ?_)
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hx : ∃ tn ix sv, x.r = .proj tn ix sv := by
    have hrg : regs x.r t.noMem := hargs.2.2.2.1
    cases hr : x.r <;> rw [hr] at hrg <;> first | exact ⟨_, _, _, rfl⟩ | exact hrg.elim
  obtain ⟨tn, ix, sv, hx⟩ := hx
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entry (code_eq_text ▸ hk) V hD dg hdg hgap hmk x hx R ra t) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.PaProj
