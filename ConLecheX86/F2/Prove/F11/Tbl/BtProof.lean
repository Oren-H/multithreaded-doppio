import ConLecheX86.F2.Prove.F11.Tbl.BtEntry
import ConLecheX86.F2.Prove.F11.Tbl.BtLoop
import ConLecheX86.F2.Prove.F11.Tbl.BtEven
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
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Tbl

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

theorem bt_meets_code_keep {k : Nat} (hk : XInfixAt BlockTablesCode.code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfl : (flagsProjG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hspb : (spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies")) :
    (blockTablesKW T FA (64 + nd)).Meets 0 (Kraken.Labels.label! "ib_block_tables") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [blockTablesKW, ibKW, ibWC, ibC, btSig, MachineData.noMem, BitVec.sub_zero, memRegion_zero,
    emp_sepConj, sepConj_emp] at hmem
  refine (cuts2 T FA nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk FA nd halloc x R ra t
      | .loop g => r_loop T hk FA nd halloc hfl x R ra t g
      | .even g => r_even T hk FA nd hspb x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ ?_
  refine Satisfies.mono ?_ hmem
  simp only [ERest]
  xent

omit [XHost] in
theorem bt_code_eq_textF2 : ConLecheX86.Prove.F11.Tbl.BlockTablesCode.code = ConLecheX86.Text.F2.fn.ib_block_tables := by
  rfl

theorem ib_block_tables_meets_keep {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_block_tables k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfl : (flagsProjG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hspb : (spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies")) :
    (blockTablesKW T FA (64 + nd)).Meets 0 (Kraken.Labels.label! "ib_block_tables") :=
  bt_meets_code_keep T (bt_code_eq_textF2 ▸ hk) FA nd halloc hfl hspb

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables
