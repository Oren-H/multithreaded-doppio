import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.LrDCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (frame3 frame5 stack_kid any_absorb grow_trans)

open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN)

namespace ConLecheX86.F2.Prove.Walk.Lr.D
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

set_option maxHeartbeats 4000000 in
/-- **A closed child with level names**: `inst_lr_lc`, then the join. -/
theorem r_kl {k : Nat} (hk : XInfixAt WkDeepCode.code_inst_lr_go_d k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (σ : Site) (κ : Kd) (c : LSt V Λ) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kl σ κ c) := by
  cases σ <;>
  · xenter hk
    obtain ⟨hin, hdi, hdone, hc, hdec, hlp, hcut⟩ := hpre
    xrun hk
    refine lc_at cal G _ (by xtgt) hin hdi hc hdec hlp hcut (entails_refl _) ?_ ?_
    · intro st h
      exact Runs.done (Or.inl h)
    intro s' c' hin' hA
    xrun hk
    first
    | xcut (.kw .f κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .a κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .t κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .b κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .u κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .v κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .w κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .x κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    · exact ⟨hin', rfl, hdone, hA⟩
    · exact hm

end ConLecheX86.F2.Prove.Walk.Lr.D
