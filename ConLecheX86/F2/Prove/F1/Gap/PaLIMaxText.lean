import ConLecheX86.F2.Prove.F1.Gap.PaLIMax
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaLIMax (regs)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaLIMax

theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pa_limax := by rfl

variable [XHost]

/-- **`pa_limax` meets its contract**, wherever its code stands, when `st_mk_limax` meets its contract with any reservation `dg` and `pa_gap` its own. -/
theorem pa_limax_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_limax k) (V : Tables2) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_limax")) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (paLIMaxG V).Meets (dg + 16) (Kraken.Labels.label! "pa_limax") := by
  replace hk : XInfixAt code k := code_eq_text ▸ hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨u, v, hx⟩ := regs_imax hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entry hk V dg hdg x R ra t | .mask1 => r_mask1 hk V dg hdg x R ra t | .mask2 => r_mask2 hk V dg hdg hmk hgap x hx R ra t) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.PaLIMax
