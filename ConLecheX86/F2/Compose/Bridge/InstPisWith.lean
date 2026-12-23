import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.Prove.F11.G4.Calls
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

theorem instPisWithIC_of_ipwC {T : ConLecheX86.F2.Prove.F11.TierI} {nd : Nat} (h48 : 48 ≤ nd)
    (h : (ConLecheX86.F2.Prove.F11.InstPis.ipwC T (nd - 48)).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with")) :
    (ConLecheX86.F2.Prove.F11.G4.instPisWithIC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") := by
  obtain ⟨n, rfl⟩ : ∃ n, nd = n + 48 := ⟨nd - 48, by omega⟩
  rw [Nat.add_sub_cancel] at h
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  refine ⟨⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.lo, y.lim, y.rb, y.rt, y.rl,
      ⟨y.a.pA, y.a.args, y.a.e⟩⟩, emp, ?_, hargs, hacc, ?_, fun _ hr => hr, fun _ _ he => he⟩
  ·
    rw [sepConj_emp]
    exact Entails.of_eq rfl
  ·
    intro s
    rw [sepConj_emp]
    exact Entails.of_eq rfl

end ConLecheX86.F2.Compose.Bridge
