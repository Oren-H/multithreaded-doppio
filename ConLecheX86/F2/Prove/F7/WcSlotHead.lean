import ConLecheX86.Hand.Prove.F7.DefeqLazyMid
import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.Head.Slot14
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.DefeqStated

open Kraken.X64

open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqLazy

/-- **The law at `headKnot`.** -/
theorem wcSlot_head (L : Lim2) (C : EnvV → Bool → KnotH → ConLecheX86.Link.Head.WmFns) (dq : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool) :
    WcSlot (ConLecheX86.F2.Prove.Head.headKnot L C dq) := by
  intro fe f e d i f0 a0 hh cn us σ hvc hfh hvh hnr
  rw [ConLecheX86.F2.Prove.Head.head_wc_slot, ConLecheX86.Prove.F7.WhnfCore.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hvc),
    ConLecheX86.Prove.F7.WhnfCore.fuel_succ,
    ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.app_done (L := ⟨L, C, ConLecheX86.Link.Head.coreTurns (.app f0 a0)⟩) hvc hfh hvh rfl (ConLecheX86.F2.Prove.F7.WhnfCore.stuck_norec hvh hnr),
    ConLecheX86.F2.Prove.F7.WhnfCore.finH_nil]
  rfl

/-- The law at the knot of the composition. -/
theorem wcSlot_km (L2 : Lim2) : WcSlot (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) := wcSlot_head L2 _ _

end ConLecheX86.F2.Prove.F7.DefeqLazy
