import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Store.MkLetBehind2
import ConLecheX86.F2.Prove.Store.MkLetTable2
import ConLecheX86.F2.Prove.Store.MkLetNode2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLet
open_if_ns ConLecheX86.Prove.Store.MkLet ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

/-- **`st_mk_let` meets its contract** on every host that holds its code, at every placement `k`: for every store image, T_GEN image and payload that stand
for a store and every three `Expr` handles `ty`, `v`, `b` in `rdi`, `rsi`, `rdx`, the call returns with the System V registers kept and `rax` = the handle
`h` with `Store.mkLetE2 ty v b = some (h, st')`, the images of `st'` in memory; or it ends at `cl_exhausted` (no room in the arena, or T_GEN at its limit for a let that
takes a slot) with the caller's frame unchanged. -/
theorem mkLet_meets_code {k : Nat} (hk : XInfixAt code k) :
    mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨⟨hok, hg, hp⟩, hdt, hdv, hdb, -, -, -⟩ := id hargs
  obtain ⟨-, ht32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hdt)
  obtain ⟨-, hv32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hdv)
  obtain ⟨-, hb32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hdb)
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .chk n => r_chk hk x R ra t n hok hg hp ht32 hv32 hb32
      | .tab => r_tab hk x R ra t hg ht32 hv32 hb32
      | .probe d => r_probe hk x R ra t d hok hg hp ht32 hv32 hb32
      | .next d => r_next hk x R ra t d hg ht32 hv32 hb32
      | .miss d => r_miss hk x R ra t d hok hg hp hdt hdv hdb
      | .new n => r_new hk x R ra t n hok hg hp ht32 hv32 hb32 hdt hdv hdb
      | .node g' => r_node hk x R ra t g' hok ht32 hv32 hb32 hdt hdv hdb)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.st_mk_let := by rfl

/-- **`st_mk_let` meets its contract at the text**: the code the reader reads from the text's `st_mk_let`, placed anywhere in any host program. -/
theorem st_mk_let_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_let k) :
    mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let") :=
  mkLet_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.MkLet
