import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.B15

variable [XHost]

theorem constsResolveK_of_constsResolveDC {T : ConLecheX86.F2.Prove.F11.TierI} {nd nd' d : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC T nd).Meets d entry) (hnd : nd ≤ nd') :
    (ConLecheX86.F2.Prove.F11.constsResolveK T nd').Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hregs, hrep, hφn, hφ, hslack, hneed⟩ := hargs
  have hneed' : y.lo.toNat + nd' ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨y.a.e⟩⟩, emp, ?_, ?_, hacc, ?_, ?_, ?_⟩
  ·
    rw [sepConj_emp]
    exact entails_refl _
  ·
    refine ⟨h14, h15, hregs, hrep, hφn, hφ, hslack, ?_⟩
    show y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat
    omega
  ·
    intro s
    rw [sepConj_emp]
    exact entails_refl _
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he

end ConLecheX86.F2.Compose.Bridge.B15
