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

theorem ctxOpen_meets {k : Nat} (hk : XInfixAt code k) {V : Tables2} {mk : Nat}
    (hmk : (ConLecheX86.F2.Prove.Store.mkFVarNVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar_n"))
    (hfv : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar")) (hVP : VPlace V) :
    (ctxOpenF V).Meets (mk + 32) (Kraken.Labels.label! "ctx_open") := by
  rcases Nat.lt_or_ge (mk + 32) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, -⟩ := hcall
    have hE : OpenEntry V mk x.toOpenArgs t := ⟨hargs.1, hacc.1, hstk, hdd, hal⟩
    refine (frontCuts V mk x R ra t).runs_label (fun
      | .old .entry fv => lift (r_entry hk V mk x.toOpenArgs _ ra t hfv)
      | .old (.off p ws) fv => lift (r_off hk V mk x.toOpenArgs _ ra t p ws)
      | .old (.fill p ws sers) fv => lift (r_fill hk V mk x.toOpenArgs _ ra t p ws sers)
      | .old (.top ws sers) fv => r_top hk V mk x R ra t ws sers fv
      | .fv ws sers => r_fv hk V mk x R ra t hmk ws sers
      | .fvd st img vi ws v₀ sers fv => r_fvd hk V mk x R ra t st img vi ws v₀ sers fv
      | .old (.first st img vi ws v₀ sers) fv => lift (r_first hk V mk x.toOpenArgs _ ra t st img vi ws v₀ sers)
      | .old (.again st img vi ws v₀ c sers) fv => lift (r_again hk V mk x.toOpenArgs _ ra t st img vi ws v₀ c sers)
      | .old (.named st img vi ws wf v₀ c q sers) fv => lift (r_named hk V mk x.toOpenArgs _ ra t hmk st img vi ws wf v₀ c q sers)
      | .old (.put st img vi ws v sers) fv => lift (r_put hk V mk x.toOpenArgs _ ra t hVP st img vi ws v sers)) (.old .entry x.fv) rfl
      ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hE⟩, ⟨rfl, hargs.2⟩, hE, hacc.2⟩ ?_
    refine SepProp.Satisfies.mono (Entails.of_eq ?_) hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (mk + 32)) (mk + 32) ∗
        (((ctxOpenC V).pre x.toOpenArgs t.noMem ∗ FvCells t.regs.r14.toBitVec x.fv) ∗ R) = _
    rw [sepConj_assoc]
    rfl
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Ctx
