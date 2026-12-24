import ConLecheX86.F2.Prove.F9.UnEntry
import ConLecheX86.F2.Prove.F9.UnMiss
import ConLecheX86.F2.Prove.F9.UnM3
import ConLecheX86.F2.Prove.F9.UnSecond
import ConLecheX86.F2.Prove.F9.UnMark
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Un

variable [XHost]

theorem uw_go_below_meets {k : Nat} (hk : XInfixAt code_go k) (look : Wn.Key.KLookRuns) (ans : Handle → Option Bool) :
    ∀ n, MeetsW (unGoBelow ans n) Full 0 (Kraken.Labels.label! "uw_go") := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n hih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (d := 0) (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hc : MeetsW (unGoBelow ans x.h) Full 0 (Kraken.Labels.label! "uw_go") := hih x.h hargs.2
    exact (cuts ans x R ra t).runs_label (fun
      | .entry => r_entry hk ans x R ra t
      | .compound v => r_compound hk ans x R ra t v
      | .over v => r_over hk look ans x R ra t v
      | .miss v c => r_miss hk ans x hc R ra t v c
      | .prj v c i => r_prj hk ans x R ra t v c i
      | .second v c i => r_second hk ans x hc R ra t v c i
      | .mark v c i => r_mark hk ans x R ra t v c i
      | .c3 v => r_c3 hk ans x R ra t v
      | .over3 v => r_over3 hk look ans x R ra t v
      | .m3 v c => r_m3 hk ans x hc R ra t v c)
      .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by lia)⟩ hmem

theorem uw_go_meets {k : Nat} (hk : XInfixAt code_go k) (look : Wn.Key.KLookRuns) (ans : Handle → Option Bool) :
    MeetsW (unGoC ans) Full 0 (Kraken.Labels.label! "uw_go") := fun x R ra t hcall hargs hacc hstk =>
  uw_go_below_meets hk look ans (x.h + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.F9.Un
