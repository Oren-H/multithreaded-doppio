import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.View
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Compose.Placed3.Labels5
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Compose.Closed.GcC3

open ConLecheX86.F2.Prove.F11 (TierI IArgs ibC ibEC)

theorem ibEC_mono_need [XHost] (T : TierI) {α β : Type} (sig : ConLecheX86.Prove.F11.ISig α β)
    (m : α → EnvV → RM β) (xargs : IArgs T α → Prop)
    (xpost : IArgs T α → β → MachineData → ConLecheX86.F2.Prove.F7.KImg T.V → Prop) {n : Nat}
    (hle : sig.need ≤ n) {l : Int64} (h : (ibEC T sig m xargs xpost).Meets 0 l) :
    (ibEC T { sig with need := n } m xargs xpost).Meets 0 l := by
  refine X86WP.Mech.Contract.Meets.refine h ?_
  intro y t mm R hargs hacc _hm
  obtain ⟨hib, hx⟩ := hargs
  refine ⟨y, SepProp.emp, ?_, ?_, hacc, ?_, ?_, ?_⟩
  · simp only [ibEC, ibC, sepConj_emp]
    exact Entails.refl _
  · obtain ⟨h14, h15, hregs, hrep, hphi, hslack, hneed, hroom⟩ := hib
    have hn : ({ sig with need := n } : ConLecheX86.Prove.F11.ISig α β).need = n := rfl
    exact ⟨⟨h14, h15, hregs, hrep, hphi, hslack, by omega, hroom⟩, hx⟩
  · intro s
    simp only [ibEC, ibC, sepConj_emp]
    exact Entails.refl _
  · intro s hr; exact hr
  · intro a s he; exact he

/-- **A larger reservation weakens `groupCtorsC`** (`gcSig`'s `nd` is its `need` and nothing else). -/
theorem groupCtorsC_mono_need [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd nd' : Nat}
    (hle : nd ≤ nd') {l : Int64} (h : (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T L nd).Meets 0 l) :
    (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T L nd').Meets 0 l := by
  have hb : ConLecheX86.F2.Prove.F11.Nest.gcSig nd' = { ConLecheX86.F2.Prove.F11.Nest.gcSig nd with need := nd' } := rfl
  simp only [ConLecheX86.F2.Prove.F11.Nest.groupCtorsC, hb]
  exact ibEC_mono_need T (ConLecheX86.F2.Prove.F11.Nest.gcSig nd) _ _ _
    (by simp only [ConLecheX86.F2.Prove.F11.Nest.gcSig]; omega) h

end ConLecheX86.F2.Compose.Closed.GcC3
