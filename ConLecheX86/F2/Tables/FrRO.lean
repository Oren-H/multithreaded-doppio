import ConLecheX86Text.Version29
import ConLecheX86.F2.Tables.FrShare

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (Code CallArgs bytesOf textImage)

namespace ConLecheX86.F2.Tables.FrShare

section
variable [XHost] {code : Program} {k0 k1 : Nat}

theorem cls_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro ConLecheX86.F2.Prove.F9.RoChunks.lab_cls (cls_chunk_eq)

theorem dump_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.dumpLits) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro lab_dump (dump_chunk_eq)

theorem hoff_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opHoff) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro lab_hoff (hoff_chunk_eq)

theorem hlen_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opHlen) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro lab_hlen (hlen_chunk_eq)

theorem field_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opField) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro lab_field (field_chunk_eq)

theorem lits_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opLits) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro lab_lits (lits_chunk_eq)

theorem blob_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.blobLits) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro lab_blob (blob_chunk_eq)

theorem idname_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.idnameCls) ∗
        ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a :=
  keep_of_label a hro lab_idname (idname_chunk_eq)

/-- All eight at once, in `FrRO`'s own order, as one right-nested
chain: each carve hands `RO3` back, so the next one applies to the tail. -/
theorem eight_keep (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗
        ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.dumpLits) ∗
        ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opHoff) ∗
        ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opHlen) ∗
        ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opField) ∗
        ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opLits) ∗
        ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.blobLits) ∗
        ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.idnameCls) ∗
          ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a := by
  refine entails_trans (cls_keep a hro) (sepConj_mono_right ?_)
  refine entails_trans (dump_keep a hro) (sepConj_mono_right ?_)
  refine entails_trans (hoff_keep a hro) (sepConj_mono_right ?_)
  refine entails_trans (hlen_keep a hro) (sepConj_mono_right ?_)
  refine entails_trans (field_keep a hro) (sepConj_mono_right ?_)
  refine entails_trans (lits_keep a hro) (sepConj_mono_right ?_)
  refine entails_trans (blob_keep a hro) (sepConj_mono_right ?_)
  exact idname_keep a hro

end

theorem shuffle_frro (c d h l f o b n i p t : SepProp) :
    c ∗ d ∗ h ∗ l ∗ f ∗ o ∗ b ∗ n ∗ (i ∗ p ∗ t) = (p ∗ c ∗ (d ∗ h ∗ l ∗ f ∗ o ∗ b ∗ n)) ∗ (i ∗ t) := by
  ac_rfl

section
variable [XHost] {code : Program} {k0 k1 : Nat}

theorem frro_of_ro3 (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap := by
  refine entails_trans (eight_keep a hro) ?_
  simp only [ConLecheX86.Prove.F9.ClCheck.RO3, ConLecheX86.Compose.FrPost.FrRO,
    ConLecheX86.Prove.Pins.PinTabs]
  rw [shuffle_frro]
  exact sepConj_mono_right (entails_anyHeap _)

end

end ConLecheX86.F2.Tables.FrShare
