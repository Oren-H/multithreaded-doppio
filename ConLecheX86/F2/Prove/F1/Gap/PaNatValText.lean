import ConLecheX86.F2.Prove.F1.Gap.PaNatVal
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaNatVal (dv DigitsOK regs buf bufAcc Bs)
open ConLecheX86.F2.Prove.F1.PaNatVal (natEntry fromDecVC litResOK_mkNatLitC2)

namespace ConLecheX86.F2.Prove.F1.Gap.PaNatVal

open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.Gap.Lit ConLecheX86.F2.Prove.F1.IdTail

/-- The line behind the last return: no jump and no fall reaches it; it keeps the routines behind `pa_natval.s` at their places. -/
def unreached : Program := ⸨prog|
  retq⸩

/-- The code, and behind it the line that nothing reaches, are the text's. -/
theorem code_eq_text : code ++ unreached = ConLecheX86.Text.Version26.fn.pa_natval := by rfl

variable [XHost]

/-- **`pa_natval` meets the appliers' contract** over the id maps of any order. -/
theorem pa_natval_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_natval k) (V : Tables2) (lr : BitVec 64) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (hmk : (ConLecheX86.F2.Prove.Store.mkNatLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hfd : ∀ ds, (fromDecVC V lr ds).Meets dg (Kraken.Labels.label! "nat_from_dec")) : (natGB V lr).Meets (dg + 16) (Kraken.Labels.label! "pa_natval") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hk' : XInfixAt code k := X86WP.XInfixAt.append_left (b := unreached) (code_eq_text ▸ hk)
  exact (cuts V lr dg x R ra t).runs_label (fun
    | .entry => r_entry hk' V lr dg hdg x R ra t
    | .loop i => r_loop hk' V lr dg hmk x R ra t i
    | .chk i => r_chk hk' V lr dg hfd x R ra t i
    | .bind st' img' vi' => r_bind hk' V lr dg hgap x R ra t st' img' vi') .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.PaNatVal
