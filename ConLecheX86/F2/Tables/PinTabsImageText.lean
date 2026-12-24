import ConLecheX86.F2.Tables.FrAccImage
import ConLecheX86.Compose.FrPost.PinsAccEntry
import ConLecheX86.F2.Tables.FrAccImageText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (dirLen)
open ConLecheX86.F2.Tables.FrAccImage (imageSet_at_label)
open ConLecheX86.F2.Prove.F9.RoChunks (rodata_length rodata_data)
open ConLecheX86.Compose.FrPost (pinTabRuns RunsInImage)

namespace ConLecheX86.F2.Tables.PinTabsImage

open ConLecheX86.Text.Version26 (rodata)

theorem lab_pn_dump_lits : rodata[3985]? = some (.label "pn_dump__lits") := by decide +kernel

theorem lab_pn_op_hoff : rodata[4448]? = some (.label "pn_op__hoff") := by decide +kernel

theorem lab_pn_op_hlen : rodata[4460]? = some (.label "pn_op__hlen") := by decide +kernel

theorem lab_pn_op_field : rodata[4472]? = some (.label "pn_op__field") := by decide +kernel

theorem lab_pn_op_lits : rodata[4484]? = some (.label "pn_op__lits") := by decide +kernel

theorem lab_pn_blob_lits : rodata[3957]? = some (.label "pn_blob__lits") := by decide +kernel

theorem lab_pn_idname_cls : rodata[4191]? = some (.label "pn_idname__cls") := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pn_dump_lits_len : 205 ≤ (((rodata.drop 3986).take 205).map dirLen).sum := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pn_op_hoff_len : 22 ≤ (((rodata.drop 4449).take 11).map dirLen).sum := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pn_op_hlen_len : 11 ≤ (((rodata.drop 4461).take 11).map dirLen).sum := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pn_op_field_len : 11 ≤ (((rodata.drop 4473).take 11).map dirLen).sum := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pn_op_lits_len : 407 ≤ (((rodata.drop 4485).take 407).map dirLen).sum := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pn_blob_lits_len : 27 ≤ (((rodata.drop 3958).take 27).map dirLen).sum := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pn_idname_cls_len : 256 ≤ (((rodata.drop 4192).take 256).map dirLen).sum := by decide +kernel

section Seven

variable [XHost] {code : Program} {k0 k1 : Nat} (hro : Code rodata k1)

include hro

theorem dump_lits_img : ∀ j, j < 205 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pn_dump__lits").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 205) hro rodata_data lab_pn_dump_lits (by have := rodata_length; omega)
    pn_dump_lits_len

theorem op_hoff_img : ∀ j, j < 22 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pn_op__hoff").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 11) hro rodata_data lab_pn_op_hoff (by have := rodata_length; omega) pn_op_hoff_len

theorem op_hlen_img : ∀ j, j < 11 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pn_op__hlen").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 11) hro rodata_data lab_pn_op_hlen (by have := rodata_length; omega) pn_op_hlen_len

theorem op_field_img : ∀ j, j < 11 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pn_op__field").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 11) hro rodata_data lab_pn_op_field (by have := rodata_length; omega) pn_op_field_len

theorem op_lits_img : ∀ j, j < 407 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pn_op__lits").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 407) hro rodata_data lab_pn_op_lits (by have := rodata_length; omega) pn_op_lits_len

theorem blob_lits_img : ∀ j, j < 27 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pn_blob__lits").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 27) hro rodata_data lab_pn_blob_lits (by have := rodata_length; omega)
    pn_blob_lits_len

theorem idname_cls_img : ∀ j, j < 256 → ConLecheX86.Check.V2.ImageSet code rodata k0 k1
    (((Kraken.Labels.label! "pn_idname__cls").toBitVec.toNat + j) % 2 ^ 64) :=
  imageSet_at_label (n := 256) hro rodata_data lab_pn_idname_cls (by have := rodata_length; omega)
    pn_idname_cls_len

theorem pinTabs_img : RunsInImage code rodata k0 k1 pinTabRuns := by
  intro r hr j hj
  simp only [pinTabRuns, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h <;> subst h
  · exact dump_lits_img hro j hj
  · exact op_hoff_img hro j hj
  · exact op_hlen_img hro j hj
  · exact op_field_img hro j hj
  · exact op_lits_img hro j hj
  · exact blob_lits_img hro j hj
  · exact idname_cls_img hro j hj

end Seven

end ConLecheX86.F2.Tables.PinTabsImage
