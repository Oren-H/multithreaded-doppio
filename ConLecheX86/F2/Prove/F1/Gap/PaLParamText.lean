import ConLecheX86.F2.Prove.F1.Gap.PaLParam
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaLParam (regs)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaLParam

/-- The lines behind the last return: no jump and no fall reaches them; they keep the routines behind `pa_lparam.s` at their places. -/
def unreached : Program := ⸨prog|
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

/-- The code, and behind it the lines that nothing reaches, are the text's. -/
theorem code_eq_text : code ++ unreached = ConLecheX86.Text.Version26.fn.pa_lparam := by rfl

variable [XHost]

/-- **`pa_lparam` meets its contract**, wherever its code stands, when `st_mk_lparam` meets its contract with any reservation `dg` and `pa_gap` its own. -/
theorem pa_lparam_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_lparam k) (V : Tables2) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets dg (Kraken.Labels.label! "st_mk_lparam")) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (paLParamG V).Meets (dg + 16) (Kraken.Labels.label! "pa_lparam") := by
  replace hk : XInfixAt code k := X86WP.XInfixAt.append_left (b := unreached) (code_eq_text ▸ hk)
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨u, hx⟩ := regs_param hrg
  obtain ⟨z, hz, hz0⟩ := hok.masks.tab.room
  exact (cuts V dg x R ra t z).runs_label (fun i => match i with
    | .entry => r_entry hk V dg hdg x R ra t z
    | .look => r_look hk V dg x R ra t z hz hz0
    | .put c => r_put hk V dg x R ra t z c
    | .has tb m => r_has hk V dg hdg hmk hgap x hx R ra t z tb m) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.PaLParam
