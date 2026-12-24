import ConLecheX86.F2.Prove.F1.Gap.PaNStr
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaNStr (regs buf bufAcc Cut regs_str)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaNStr

theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pa_nstr := by rfl

variable [XHost]

/-- **`pa_nstr` meets its contract**, wherever its code stands, when `st_intern_str` and `st_mk_nstr` meet theirs with any reservation `dg` and `pa_gap` its own. -/
theorem pa_nstr_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_nstr k) (V : Tables2) {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVC V).Meets dg (Kraken.Labels.label! "st_mk_nstr")) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (paNStrG V).Meets (dg + 32) (Kraken.Labels.label! "pa_nstr") := by
  replace hk : XInfixAt code k := code_eq_text ▸ hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨q, xs, hx⟩ := regs_str hrg
  have hacc' : (paNStrG V).acc x t := by
    obtain ⟨a1, a2, a3, a4⟩ := hacc
    exact ⟨a1, a2, a3, by rw [hx] at a4 ⊢; exact a4⟩
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entry hk V dg hdg hin hmk hgap x hx R ra t) .entry rfl
    ⟨rfl, hdf, hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc', hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.PaNStr
