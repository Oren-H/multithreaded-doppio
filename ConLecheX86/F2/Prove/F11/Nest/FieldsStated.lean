import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.Nest.Fields
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.F0.Exits
import ConLecheX86.F2.Prove.F11.Nest.PosFileCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest

variable [XHost]

theorem ib_nest_fields_meets (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (c nd f : Nat) (hc : c + 128 ≤ cStackSlack) (hcd : nd + 128 ≤ cStackSlack)
    (hnp : (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields") := by
  obtain ⟨k2, hk2⟩ := PosFileCode.at_ib_nest_fields hk
  intro x R ra t hcall hargs hacc hstk
  have hhij : x.a.fr.hi + x.a.nF < 2 ^ 64 :=
    hargs.1.1.2.2.1.2.2.2.2.2.2.2.2.2.2.2
  have hmem := sysv_call_heap (by decide) hcall
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (Fields.cuts2 T nd f x R ra t).runs_label
    (fun
      | .entry => Fields.r_entry T c nd f hk2 hc x R ra t
      | .loop j σj xj φj rtj curj nsj ksj ndsj wsK wsN =>
          Fields.r_loop T c nd f hk2 hc hcd hnp hfv hin1 x hargs.2 hhij R ra t
            j σj xj φj rtj curj nsj ksj ndsj wsK wsN)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Nest
