import ConLecheX86.F2.Prove.F11.Leaf.FieldSorts
import ConLecheX86.F2.Prove.F11.Leaf.FieldSortsCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.Leaf.FieldSorts

open_if_ns ConLecheX86.Prove.F11.Leaf.FieldSorts
open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F11.Leaf.FieldSortsCode (code)
open ConLecheX86.F2.Prove.F11.G4.P1 (kcells_eqB fvar_ty_word')

/-- **`ib_field_sorts` meets `fieldSortsG T nd`** (`fieldSortsG T nd` at the plain tower) on every host that holds
its code, at every placement `k`, when the code at its six callees meets their contracts (need `c`, `80 + c ≤ nd`). -/
theorem ib_field_sorts_meets [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_field_sorts k)
    (c nd : Nat) (hnd : 80 + c ≤ nd)
    (hin : (F7.inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hlq : (lvlLeqK T c).Meets 0 (Kraken.Labels.label! "lvl_leq"))
    (hlz : (mkLZeroK T c).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hle : (lvlEquivK T c).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hlh : (lpsHasK T c).Meets 0 (Kraken.Labels.label! "lps_has")) :
    (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") := by
  rw [← ConLecheX86.F2.Prove.F11.Leaf.FieldSortsCode.code_eq_text] at hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts2 T c nd x R ra t).runs_label (fun
    | .entry => r_entry T c nd hk hnd x R ra t
    | .loop σj xj φj => r_loop T c nd hk x R ra t σj xj φj
    | .ty σj xj φj fv a w16 => r_ty T c nd hk hin hes hlq hle hlz hlh x R ra t σj xj φj fv a w16) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Leaf.FieldSorts
