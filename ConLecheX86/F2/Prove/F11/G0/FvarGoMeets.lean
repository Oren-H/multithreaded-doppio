import ConLecheX86.F2.Prove.F11.G0.FvarGoW
import ConLecheX86.F2.Prove.F11.G0.FvarGoMiss
import ConLecheX86.F2.Prove.F11.G0.FvarGoM3
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP nKey nRes numW wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns putK wpS_ask0 wpS_putK wpS_lookK)

variable [XHost]

theorem fvr_go_met {k : Nat} (hk : XInfixAt code k) (look : KLookRuns) :
    ∀ n, Met n
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := fvr_go_met hk look n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label
      (fun
        | .entry => r_entry hk (n + 1) x R ra t
        | .memo v => r_memo hk look (n + 1) x R ra t v
        | .miss w i v => r_miss hk n hrec x R ra t w i v
        | .proj w i sn j y => r_proj hk n hrec x R ra t w i sn j y
        | .c3 v => r_c3 hk look (n + 1) x R ra t v
        | .m3 w i v => r_m3 hk n hrec x R ra t w i v
        | .write r w i => r_write hk (n + 1) x R ra t r w i) .entry rfl
      ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.G0.FvarGo
