import ConLecheX86.F2.Prove.F1.Gap.PaStrVal
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaStrVal (regs buf bufAcc)

namespace ConLecheX86.F2.Prove.F1.Gap.PaStrVal

open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.Gap.Lit ConLecheX86.F2.Prove.F1.IdTail

/-- The lines behind the last return: no jump and no fall reaches them; they keep the routines behind `pa_strval.s` at their places. -/
def unreached : Program := ⸨prog|
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

/-- The code, and behind it the lines that nothing reaches, are the text's. -/
theorem code_eq_text : code ++ unreached = ConLecheX86.Text.Version26.fn.pa_strval := by rfl

variable [XHost]

/-- **`pa_strval` meets the appliers' contract** over the id maps of any order. -/
theorem pa_strval_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_strval k) (V : Tables2) (lr : BitVec 64) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (hin : ∀ b : String, (ConLecheX86.F2.Prove.Store.internStrVC V b).Meets dg (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkStrLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_strlit")) : (litGB V lr).Meets (dg + 16) (Kraken.Labels.label! "pa_strval") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hx : ∃ xs, x.r = .strVal xs := by
    have hrg : regs x.r t.noMem := hargs.2.2.2.1
    cases hr : x.r <;> rw [hr] at hrg <;> first | exact ⟨_, rfl⟩ | exact hrg.elim
  obtain ⟨xs, hx⟩ := hx
  exact (cuts V lr dg x R ra t).runs_label (fun | .entry => r_entry (X86WP.XInfixAt.append_left (b := unreached) (code_eq_text ▸ hk)) V lr dg hdg hgap hin hmk x hx R ra t) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.PaStrVal
