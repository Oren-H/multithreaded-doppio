import ConLecheX86.F2.Prove.F11.G0.FvbGoW
import ConLecheX86.F2.Prove.F11.G0.FvbGoMiss
import ConLecheX86.F2.Prove.F11.G0.FvbGoM3
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvbGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.CodeB
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

theorem fvr_go_meets {k : Nat} (hk : XInfixAt code k) :
    ∀ n, (fvrGoBC n).Meets 0 (Kraken.Labels.label! "ib_fvr_go_b")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := fvr_go_meets hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label
      (fun
        | .entry => r_entry hk (n + 1) x R ra t
        | .memo v => r_memo hk (n + 1) x R ra t v
        | .miss v => r_miss hk n hrec x R ra t v
        | .proj sn i y => r_proj hk n hrec x R ra t sn i y
        | .c3 v => r_c3 hk (n + 1) x R ra t v
        | .m3 v => r_m3 hk n hrec x R ra t v
        | .write r mws' => r_write hk (n + 1) x R ra t r mws') .entry rfl
      ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.G0.FvbGo
