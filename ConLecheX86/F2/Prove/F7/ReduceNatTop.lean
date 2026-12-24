import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F7.ReduceNat
import ConLecheX86.F2.Prove.F7.ReduceNatALit55
import ConLecheX86.F2.Prove.F7.ReduceNatBLit

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

/-- The text is the pinned one. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.reduce_nat := by rfl

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 1000000000 in
/-- The regions at the four cuts are the whole run of the function: every entry the System V convention
admits reaches an outcome of `rnC`. -/
theorem meets_code {k : Nat} (hk : XInfixAt code k) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hLit : (litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hSucc : (succK V nd).Meets 0 (Kraken.Labels.label! "nat_succ"))
    (hBin : (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1))
    (hrb : (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte")) :
    (Whnf.rnC V K 0 f).Meets 0 (Kraken.Labels.label! "reduce_nat") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K f x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk hV nd hnd hLit hMk f hKB x R ra t
      | .full => r_full V K hk hV nd hnd hLit hMk f hKB hrb x R ra t
      | .aLit σc xc φc op b h1 n1 => r_aLit V K hk hV nd hnd hMk f hKB x R ra t σc xc φc op b h1 n1
      | .bLit σc xc φc op h1 n1 h2 n2 => r_bLit V K hk nd hnd hBin f x R ra t σc xc φc op h1 n1 h2 n2
      | .sLit σc xc φc h n => r_sLit V K hk nd hnd hSucc f x R ra t σc xc φc h n) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem reduce_nat_meets : Statement V K := by
  intro k hk hV nd hnd hLit hSucc hBin hMk f hKB hrb
  exact meets_code V K hk hV nd hnd hLit hSucc hBin hMk f hKB hrb

theorem reduce_nat_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.reduce_nat k) (hV : RnView V)
    (nd : Nat) (hnd : nd ≤ 65536)
    (hLit : (litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hSucc : (succK V nd).Meets 0 (Kraken.Labels.label! "nat_succ"))
    (hBin : (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1))
    (hrb : (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte")) :
    (Whnf.rnC V K 0 f).Meets 0 (Kraken.Labels.label! "reduce_nat") :=
  reduce_nat_meets V K (code_eq_text ▸ hk) hV nd hnd hLit hSucc hBin hMk f hKB hrb

end ConLecheX86.F2.Prove.F7.ReduceNat
