import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestCycleN

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F11.Nest

variable [XHost] (T : TierI)

/-! ## `ibKWC` at a larger reservation -/

theorem ibKWC_mono_need {α β : Type} (sig : ConLecheX86.Prove.F11.ISig α β) (wpre : α → SepProp)
    (m : α → EnvV → RM β) (wargs : IArgs T α → Prop) {n : Nat} (hle : sig.need ≤ n) {l : Int64}
    (h : (ibKWC T sig wpre m wargs).Meets 0 l) :
    (ibKWC T { sig with need := n } wpre m wargs).Meets 0 l := by
  refine X86WP.Mech.Contract.Meets.refine h ?_
  intro y t mm R hargs hacc _hm
  obtain ⟨hib, hw⟩ := hargs
  refine ⟨y, SepProp.emp, ?_, ?_, hacc, ?_, ?_, ?_⟩
  · simp only [ibKWC, ibWC, ibC, sepConj_emp]
    exact Entails.refl _
  · obtain ⟨h14, h15, hregs, hrep, hphi, hslack, hneed, hroom⟩ := hib
    have hn : ({ sig with need := n } : ConLecheX86.Prove.F11.ISig α β).need = n := rfl
    exact ⟨⟨h14, h15, hregs, hrep, hphi, hslack, by omega, hroom⟩, hw⟩
  · intro s
    simp only [ibKWC, ibWC, ibC, sepConj_emp]
    exact Entails.refl _
  · intro s hr; exact hr
  · intro a s he; exact he

/-! ## `ib_nest_pos` (`npC`) -/

/-! ## `ib_nest_cont` (`ncC`) -/

/-! ## `ib_nest_cont_key` and `ib_nest_cont_new` (`nckC`, `ncnC`, one signature) -/

/-! ## `ib_nest_frame` (`nfC`) -/

/-! ## `ib_nest_ctors` (`ncsC`) -/

/-! ## `ib_nest_fields` (`nfdC`, the `ibKWC` form) -/

/-! ## The seven at ONE reservation, from the seven at a `CycleNd` below it -/

end ConLecheX86.F2.Prove.F11.Nest
