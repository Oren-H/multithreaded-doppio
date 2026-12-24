import ConLecheX86.F2.Prove.F11.Tbl.SpbEntry
import ConLecheX86.F2.Prove.F11.Tbl.SpbPs
import ConLecheX86.F2.Prove.F11.Tbl.SpbF
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Tbl.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Tbl

namespace ConLecheX86.F2.Prove.F11.Tbl.Spb
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

/-- **`ib_struct_proj_bodies` meets `spbC T nd`** on every host that holds the file's code, at every placement `k`,
whenever the code at its five callees meets theirs. -/
theorem ib_struct_proj_bodies_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Tbl.StructProjBodiesCode.code k) (nd : Nat)
    (hstrip : (stripPisBodyKW T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hbvar : (mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hil : (instLiftK T nd).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hproj : (mkProjK T nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [spbKC, ibKWC, ibWC, ibC, spbSig, MachineData.noMem, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts2 T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd hstrip halloc x R ra t
      | .ps g => r_ps T hk nd hbvar x R ra t g
      | .f g => r_f T hk nd hbvar hil hproj x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_struct_proj_bodies_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_struct_proj_bodies k) (nd : Nat)
    (hstrip : (stripPisBodyKW T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hbvar : (mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hil : (instLiftK T nd).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hproj : (mkProjK T nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies") :=
  ib_struct_proj_bodies_meets_code T (ConLecheX86.F2.Prove.F11.Tbl.StructProjBodiesCode.code_eq_text ▸ hk) nd hstrip halloc hbvar hil hproj

end ConLecheX86.F2.Prove.F11.Tbl.Spb
