import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Entry
import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.One
import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Get

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceByte
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- **`reduce_byte(rdi e, rsi d)`**, placed anywhere in a program, meets `reduceByteC V K f` at every rank `f` whenever
the knot family below `f + 1` meets its contracts, and `lit_ok` at the byte array literals' question and `st_mk_natlit`
meet theirs: from every entry of the System V convention with the state's bytes in memory and an application `e` whose
head is a constant without levels, the call returns `rax` = 0 where the byte array arms of the model answer `none`, else
the handle of the numeral they answer, or ends at a give-up. -/
theorem reduce_byte_meets_code [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat} (hk : XInfixAt code k)
    {nc : Nat} (hnc : nc ≤ 65536) (hlit : (litByteK V nc).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit")) (hview : LitView V)
    (f : Nat) (hKB : KnotBelow V K (f + 1)) :
    (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K f x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk hview f hKB x R ra t
      | .one f1 b c us => r_one V K hk hnc hlit hmk hview f hKB x R ra t f1 b c us
      | .get σc xc φc tb n => r_get V K hk hnc hlit hmk f x R ra t σc xc φc tb n
      | .none σc xc φc => r_none V K hk f x R ra t σc xc φc) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.ReduceByte
