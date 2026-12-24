import ConLecheX86.F2.Again.Unresolve.Loop
import ConLecheX86.F2.Again.Unresolve.Node
import ConLecheX86.F2.Again.Unresolve.Kinds
import ConLecheX86.F2.Again.Unresolve.Others

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.F2.Again.Unresolve

variable [XHost]

/-- **`cap_unresolve` meets `capUnresolveC`** at every placement of its text, with reservation 0. -/
theorem unresolve_meets_code {k : Nat} (hk : XInfixAt codeUnresolve k) : capUnresolveC.Meets 0 (Kraken.Labels.label! "cap_unresolve") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hargs
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .test us bv a => r_test hk x R ra t us bv a
      | .node us bv a => r_node hk x R ra t us bv a
      | .bin us bv a f b => r_bin hk x R ra t us bv a f b
      | .const us bv a c ls => r_const hk x R ra t us bv a c ls
      | .bvar us bv a i => r_bvar hk x R ra t us bv a i
      | .fvar us bv a i ty => r_fvar hk x R ra t us bv a i ty
      | .lit us bv a n => r_lit hk x R ra t us bv a n
      | .letk us bv a ty w b => r_let hk x R ra t us bv a ty w b
      | .proj us bv a sn i e => r_proj hk x R ra t us bv a sn i e
      | .two us bv a u => r_two hk x R ra t us bv a u
      | .put us bv a u => r_put hk x R ra t us bv a u
      | .other us bv a v => r_other hk x R ra t us bv a v
      | .next us bv a u => r_next hk x R ra t us bv a u)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Again.Unresolve
