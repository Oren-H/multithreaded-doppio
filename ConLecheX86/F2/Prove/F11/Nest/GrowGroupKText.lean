import ConLecheX86.F2.Prove.F11.Nest.GrowGroupK
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestGroup

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Proof

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof
open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-- **`ib_nest_grow_group` meets `growGroupKC T mode nd`, given `ib_alloc` and `ib_nest_inst_type` keeping the env
image** (`instTypeKC`). The code of the file `ib_nest_group.s` placed anywhere in a host program
(`XInfixAt Code.IbNestGroup.code k`); its third function is `code_ib_nest_grow_group`. -/
theorem ib_nest_grow_group_meetsK [XHost] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_group k) (T : TierI)
    (mode : ConLeche.CheckMode) (nd dI : Nat) (_hnd : 112 + dI ≤ nd)
    (_hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (_hit : (instTypeKC T mode dI).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type")) :
    (growGroupKC T mode nd).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group") :=
  have _hk : XInfixAt ConLecheX86.Prove.F11.Nest.Code.IbNestGroup.code k :=
    ConLecheX86.F2.Prove.F11.Nest.Code.IbNestGroup.code_eq_text ▸ _hk
  GrowGroupK.gg_meets_codeK T
    (X86WP.infix_append_right (a := Code.IbNestGroup.code_ib_nest_group_ctors ++
      Code.IbNestGroup.code_ib_nest_frame_mates) (b := Code.IbNestGroup.code_ib_nest_grow_group) _hk)
    mode nd dI _hnd _hal _hit

end ConLecheX86.F2.Prove.F11.Nest.Proof
