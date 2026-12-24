import ConLecheX86.F2.Prove.F11.Nest.GroupCtors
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
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
variable [XHost]

/-- **`ib_nest_group_ctors` meets `groupCtorsC T 160`** (the statement of `Stated.ib_nest_group_ctors_meets`). -/
theorem ib_nest_group_ctors_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_group k) (T : TierI)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hnc : (nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (groupCtorsC T L 160).Meets 0 (Kraken.Labels.label! "ib_nest_group_ctors") :=
  have hk : XInfixAt ConLecheX86.Prove.F11.Nest.Code.IbNestGroup.code k := ConLecheX86.F2.Prove.F11.Nest.Code.IbNestGroup.code_eq_text ▸ hk
  GroupCtorsP.gc_meets_code T
    (XInfixAt.append_left (a := Code.IbNestGroup.code_ib_nest_group_ctors)
      (XInfixAt.append_left (a := Code.IbNestGroup.code_ib_nest_group_ctors ++ Code.IbNestGroup.code_ib_nest_frame_mates)
        hk)) L hnc hal

end ConLecheX86.F2.Prove.F11.Nest.Proof
