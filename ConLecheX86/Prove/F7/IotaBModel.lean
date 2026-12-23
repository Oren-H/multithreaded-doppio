import ConLecheX86.Prove.F7.IotaB
import ConLecheX86.Prove.Walk.InstRevStable

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.IotaB.Mdl

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

/-! ## `Red.runW` -/

/-! ## Live handles decode -/

/-- A live expression handle decodes. -/
theorem decodeE_isSome_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) :
    (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact decodeE_isSome_of_view hwf hv

/-! ## The bulk walks: the memo policy -/

/-! ## `pi_residual`: the accumulator as a range -/

/-! ## `inst_spine` -/

end ConLecheX86.Prove.F7.IotaB.Mdl
