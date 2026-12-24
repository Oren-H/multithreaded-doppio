import ConLecheX86.F2.Prove.Ctx.CtxOpen
import ConLecheX86.F2.Prove.Ctx.CtxOpenA
import ConLecheX86.F2.Prove.Ctx.CtxOpenTop
import ConLecheX86.F2.Prove.Ctx.CtxOpenAgain
import ConLecheX86.F2.Prove.Ctx.CtxOpenPut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

/-- **`ctx_open` meets `ctxOpenC V`**, given the two makers of a variable, and that a write into a variable's last unit is nothing to the other tables. -/
theorem ctxOpen_meets {k : Nat} (hk : XInfixAt code k) {V : Tables2} {mk : Nat}
    (hmk : (ConLecheX86.F2.Prove.Store.mkFVarNVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar_n"))
    (hfv : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar")) (hVP : VPlace V) :
    (ctxOpenC V).Meets (mk + 32) (Kraken.Labels.label! "ctx_open") := by
  rcases Nat.lt_or_ge (mk + 32) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, -⟩ := hcall
    exact (openCuts V mk x R ra t).runs_label (fun
      | .entry => r_entry hk V mk x R ra t hfv
      | .off p ws => r_off hk V mk x R ra t p ws
      | .fill p ws sers => r_fill hk V mk x R ra t p ws sers
      | .top ws sers => r_top hk V mk x R ra t hmk ws sers
      | .first st img vi ws v₀ sers => r_first hk V mk x R ra t st img vi ws v₀ sers
      | .again st img vi ws v₀ c sers => r_again hk V mk x R ra t st img vi ws v₀ c sers
      | .named st img vi ws wf v₀ c q sers => r_named hk V mk x R ra t hmk st img vi ws wf v₀ c q sers
      | .put st img vi ws v sers => r_put hk V mk x R ra t hVP st img vi ws v sers) .entry rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hargs, hacc, hstk, hdd, hal⟩
      hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Ctx
