import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.Values.FrRoomM
import ConLecheX86.F2.Compose.Values.FrPreH
import ConLecheX86.F2.Compose.Values.RoCellsC3
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Roots.TieRodata
import ConLecheX86.Hand.Own.PinCarveV4
import ConLecheX86.F2.Tables.FrPre
import ConLecheX86.F2.Tables.FrRO

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.F2.Compose.Value (prelude3)

namespace ConLecheX86.F2.Compose.FrPost.FrMainPremJ5

variable [XHost] {code : Program} {k0 k1 : Nat}

theorem hdup_c3 (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    textImage code ConLecheX86.Text.Version14.rodata k0 k1 ⊢
      RoFix prelude3 ∗ textImage code ConLecheX86.Text.Version14.rodata k0 k1 := by
  obtain ⟨Xp, hp⟩ := ConLecheX86.F2.Tables.FrPre.fr_pre_image (code := code) (k0 := k0) hro
  obtain ⟨Xw, hw⟩ := ConLecheX86.F2.Tables.FrPre.fr_pre_len_image (code := code) (k0 := k0) hro
  obtain ⟨Xn, hn⟩ := ConLecheX86.F2.Prove.F9.RoChunks.nil_chunk (code := code) (k0 := k0) hro
  obtain ⟨Xt, ht⟩ := ConLecheX86.F2.Prove.F9.RoChunks.tab_chunk (code := code) (k0 := k0) hro
  obtain ⟨Xc, hc⟩ := ConLecheX86.F2.Prove.F9.RoChunks.cls_chunk (code := code) (k0 := k0) hro
  obtain ⟨Xd, hd⟩ := ConLecheX86.F2.Prove.F9.RoChunks.desc_chunk (code := code) (k0 := k0) hro
  exact ConLecheX86.F2.Prove.F9.ClCheck.Fix.roFix_of_keep prelude3
    (ConLecheX86.F2.Prove.F9.ClCheck.Fix.roFix_keep prelude3 Xn Xt Xc Xd Xp Xw hn ht hc hd hp hw)
    (ConLecheX86.Hand.Own.PinCarve.V4.len_keep hro ConLecheX86.F2.Roots.TieRodata.rodata_data_f2)

theorem hrc_c3 (hro : Code ConLecheX86.Text.Version14.rodata k1) (a : CallArgs) :
    RO3 code ConLecheX86.Text.Version14.rodata k0 k1 a ⊢
      RoCells (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.ws
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.bs ∗
        RO3 code ConLecheX86.Text.Version14.rodata k0 k1 a :=
  ConLecheX86.F2.Compose.Values.RoCellsC3.roCells_c3 a hro

theorem hdeps_c3 (hro : Code ConLecheX86.Text.Version14.rodata k1) (a : CallArgs) :
    RO3 code ConLecheX86.Text.Version14.rodata k0 k1 a ⊢
      (depsA ↦ᵣ depsBytes) ∗ RO3 code ConLecheX86.Text.Version14.rodata k0 k1 a :=
  ConLecheX86.F2.Compose.Values.FrPreH.deps_keep3 a hro

theorem hfrro_c3 (hro : Code ConLecheX86.Text.Version14.rodata k1) (a : CallArgs) :
    RO3 code ConLecheX86.Text.Version14.rodata k0 k1 a ⊢ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap := by
  exact ConLecheX86.F2.Tables.FrShare.frro_of_ro3 a hro

omit [XHost] in
theorem h2_sm {D : Nat} (hD : D + 16 ≤ W_STACK_HI_SM - 8 - W_STACK_LO) :
    ∀ a, ElOK a → D + 16 ≤ (mapOf a).stackHi - 8 - W_STACK_LO :=
  ConLecheX86.F2.Compose.ValuesM.room_of_small hD

end ConLecheX86.F2.Compose.FrPost.FrMainPremJ5

/-! ## The axioms of what this file adds -/
