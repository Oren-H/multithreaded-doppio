import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Field
import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Str
import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Byte

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.LitProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- **`lit_proj` meets its contract** (`litProjK`) at every placement of its code, when the three tests, the maker of a
byte array literal and `byte_lit_data` meet theirs: the call returns the model's field, 0 where the model has none, or ends
at an exit. -/
theorem lit_proj_meets_code [XHost] (V : KView) {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 16 ≤ nd)
    (hst : (litStoredK V nc).Meets 0 (Kraken.Labels.label! "lit_stored"))
    (hstr : (strTableK V nc).Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hbyt : (byteTableK V nc).Meets 0 (Kraken.Labels.label! "byte_table_ok"))
    (hmk : (mkByteLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_bytelit"))
    {nb : Nat} (hnb : nb ≤ nd) (hdat : (byteDataK V nb).Meets 0 (Kraken.Labels.label! "byte_lit_data"))
    (hview : LitView V) : (litProjK V nd).Meets 0 (Kraken.Labels.label! "lit_proj") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [litProjK, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  refine (cuts V nd x R ra t).runs_label (fun | .entry => ?_) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem
  by_cases hi : x.a.i = 0
  · by_cases hw : x.a.w < byteMark
    · exact r_str V hk hnd hst hstr hmk hview x R ra t hi hw
    · exact r_byte V hk hnd hst hbyt hnb hdat hview x R ra t hi hw
  · exact r_field V hk hnd hview x R ra t hi

end ConLecheX86.F2.Prove.F7.LitProj
