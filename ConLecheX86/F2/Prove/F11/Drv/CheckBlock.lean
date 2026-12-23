import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLoops
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11.Drv.CheckBlockCode (code code_eq_text)
open ConLecheX86.Prove.F11.G0 (nameNodupC)

section Comp

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

/-- **The tail region `ib_check_block__booldone`**, as the composition asks for it: at any placement `k` of the
code, any arguments `a`, any frame `R`, any return address `ra`, any entry state `t` and any ghost `g` of the
two allocations, the region of the cut `.done g` runs to `cbIC`'s outcome. This is exactly the statement of
`CheckBlockDone.r_done` with its callee hypotheses already supplied, so `r_done` applied to them supplies it. -/
def DoneRegion : Prop :=
  ∀ {k : Nat}, XInfixAt code k → ∀ (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : GM (tierE W K I hI hN)),
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) (.done g)

set_option maxRecDepth 8192 in
/-- **The code of `ib_check_block` meets `cbIC W K I hI hN QV BK FA PS nd`**, whenever `ib_alloc` meets
`G2.allocIC` at a need `na ≤ nd`, `ib_name_nodup` meets `nameNodupC`, the two `Bool` pins obey `BoolPinsLaw`,
`32 ≤ nd`, and the tail region holds (`DoneRegion`). -/
theorem cb_meets_code_of {k : Nat} (hk : XInfixAt code k) (na : Nat) (hna : na ≤ nd) (hd32 : 32 ≤ nd)
    (hpins : BoolPinsLaw (tierE W K I hI hN))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC (tierE W K I hI hN) na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnd : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hdone : DoneRegion W K I hI hN QV BK FA PS nd) :
    (cbIC W K I hI hN QV BK FA PS nd).Meets 0 (Kraken.Labels.label! "ib_check_block") := by
  intro a R ra t hcall hargs hacc _hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal0, hdf, _⟩ := hcall
  exact (cuts W K I hI hN QV BK FA PS nd a R ra t).runs_label (fun
      | .entry => r_entry W K I hI hN QV BK FA PS nd hk a R ra t
      | .sum i => r_sum W K I hI hN QV BK FA PS nd hk na hna hal a R ra t i
      | .fill i g => r_fill W K I hI hN QV BK FA PS nd hk na hna hd32 hal hnd a R ra t i g
      | .fctor i j g => r_fctor W K I hI hN QV BK FA PS nd hk a R ra t i j g
      | .mfill i g => r_mfill W K I hI hN QV BK FA PS nd hk hd32 hnd a R ra t i g
      | .bool i g => r_bool W K I hI hN QV BK FA PS nd hk hpins a R ra t i g
      | .done g => hdone hk a R ra t g)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal0, hargs, hacc⟩
    hmem

set_option maxRecDepth 1000000 in
/-- **`ib_check_block` meets `cbIC W K I hI hN QV BK FA PS nd`** (relative to the tail region). The code the
reader reads from the pinned text of `ib_check_block`, placed anywhere in any host program, meets
`cbIC` (M4b's `checkBlockQ mode fe block p0` at the tier's context `I`, in the F11 form `ibC`): the call returns
`rax` = the projection tables `Q` of the block (in the room, with the rest of the bytes made any) at the view
`fe` of the entry (the overlay popped back to its entry count), or ends at a give-up (a callee's, duplicate
constructor or member names, a member named by `Bool.true` or `Bool.false`). -/
theorem ib_check_block_meets_of {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block k) (na : Nat) (hna : na ≤ nd) (hd32 : 32 ≤ nd)
    (hpins : BoolPinsLaw (tierE W K I hI hN))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC (tierE W K I hI hN) na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnd : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (hdone : DoneRegion W K I hI hN QV BK FA PS nd) :
    (cbIC W K I hI hN QV BK FA PS nd).Meets 0 (Kraken.Labels.label! "ib_check_block") :=
  cb_meets_code_of W K I hI hN QV BK FA PS nd (ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode.code_eq_text ▸ hk) na hna hd32 hpins hal hnd hdone

end Comp

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
