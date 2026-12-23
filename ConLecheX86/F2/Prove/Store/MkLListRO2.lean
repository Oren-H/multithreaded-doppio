import ConLecheX86.F2.Prove.Store.MkLList2
import ConLecheX86.F2.Prove.Store.MkLListMiss2
import ConLecheX86.F2.Prove.Store.MkLListProbe2
import ConLecheX86.Hand.Prove.Store.GenVarLs
import ConLecheX86Text.Version14

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Store.MkLListRO

variable [XHost]

open ConLecheX86.F2.Prove.Store.MkLListIn in
/-- **`st_mk_llist` meets `mkLListCR`** at every placement `k`: the composition of the fifteen regions. -/
theorem mkLListR_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) :
    mkLListCR.Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  meets_of_regions fun x R ra t _ _ i => match i with
    | .entry => r_entry hk x R ra t
    | .hash j => r_hash hk x R ra t j
    | .hodd => r_hodd hk x R ra t
    | .hashed => r_hashed hk x R ra t
    | .chk d => r_chk hk x R ra t d
    | .next d => r_next hk x R ra t d
    | .tag d => r_tag hk x R ra t d
    | .cmp d j => r_cmp hk x R ra t d j
    | .codd d => r_codd hk x R ra t d
    | .miss d => r_miss hk x R ra t d
    | .mcp j L => r_mcp hk x R ra t j L
    | .modd L => r_modd hk x R ra t L
    | .mflags L => r_mflags hk x R ra t L
    | .mor i L => r_mor hk x R ra t i L
    | .mhdr L => r_mhdr hk x R ra t L

set_option linter.unusedVariables false in
/-- **`st_mk_llist` meets its read-only contract.** The code the reader reads from the text of `st_mk_llist`,
placed anywhere in any host program, meets `mkLListCR`: for every
store image (32-bit units), T_GEN image and payload that stand for an M1 store (`GenImgsOK2`) and every `k` level
handles of that store in the caller's cells at `rdi` (held read-only), with `rsi = k`, the call returns with the
System V registers kept and `rax` = the handle `h` with `Store.internLsC2 hs = some (h, st')`, the images of `st'`
in memory (`GenMadePost2`: `StoreImgOK2`, `GenOKx`, `PayloadOK2`, `Grow2`, the pad unit at the placement 0) and the
caller's cells unchanged; or it ends at `cl_exhausted` with the caller's frame unchanged. The code calls nothing:
`hvar`, the contract of `st_gen_var_ls`, is not used. -/
theorem st_mk_llist_meets_ro_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k)
    (hvar : ConLecheX86.Hand.Prove.Store.GenVarLs.genVarLsC.Meets 0 (Kraken.Labels.label! "st_gen_var_ls")) :
    mkLListCR.Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  mkLListR_meets_code
    ((show ConLecheX86.F2.Prove.Store.MkLList.code = ConLecheX86.Text.Version14.fn.st_mk_llist by rfl) ▸ hk)

end ConLecheX86.F2.Prove.Store.MkLListRO
