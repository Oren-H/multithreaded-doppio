import ConLecheX86Text.Version29
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.F2.Prove.F9.RoChunks113Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (Code CallArgs textImage)
open ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes runBytes_lits)
open ConLecheX86.F2.Prove.F9.RoChunks (rodata_data)

namespace ConLecheX86.F2.Tables.FrShare

theorem lab_blob : ConLecheX86.Text.Version29.rodata[3957]? = some (.label "pn_blob__lits") := by
  decide +kernel

theorem lab_dump : ConLecheX86.Text.Version29.rodata[3985]? = some (.label "pn_dump__lits") := by
  decide +kernel

theorem lab_idname : ConLecheX86.Text.Version29.rodata[4191]? = some (.label "pn_idname__cls") := by
  decide +kernel

theorem lab_hoff : ConLecheX86.Text.Version29.rodata[4448]? = some (.label "pn_op__hoff") := by
  decide +kernel

theorem lab_hlen : ConLecheX86.Text.Version29.rodata[4460]? = some (.label "pn_op__hlen") := by
  decide +kernel

theorem lab_field : ConLecheX86.Text.Version29.rodata[4472]? = some (.label "pn_op__field") := by
  decide +kernel

theorem lab_lits : ConLecheX86.Text.Version29.rodata[4484]? = some (.label "pn_op__lits") := by
  decide +kernel

def blobLits : List (Nat × Int64) := ((ConLecheX86.Text.Version29.rodata.drop 3958).take 27).filterMap litOf
def dumpLits : List (Nat × Int64) := ((ConLecheX86.Text.Version29.rodata.drop 3986).take 205).filterMap litOf
def idnameLits : List (Nat × Int64) := ((ConLecheX86.Text.Version29.rodata.drop 4192).take 256).filterMap litOf
def hoffLits : List (Nat × Int64) := ((ConLecheX86.Text.Version29.rodata.drop 4449).take 11).filterMap litOf
def hlenLits : List (Nat × Int64) := ((ConLecheX86.Text.Version29.rodata.drop 4461).take 11).filterMap litOf
def fieldLits : List (Nat × Int64) := ((ConLecheX86.Text.Version29.rodata.drop 4473).take 11).filterMap litOf
def litsLits : List (Nat × Int64) := ((ConLecheX86.Text.Version29.rodata.drop 4485).take 407).filterMap litOf

theorem blob_run : (ConLecheX86.Text.Version29.rodata.drop 3958).take 27 = blobLits.map litDir := by
  decide +kernel

theorem dump_run : (ConLecheX86.Text.Version29.rodata.drop 3986).take 205 = dumpLits.map litDir := by
  decide +kernel

theorem idname_run : (ConLecheX86.Text.Version29.rodata.drop 4192).take 256 = idnameLits.map litDir := by
  decide +kernel

theorem hoff_run : (ConLecheX86.Text.Version29.rodata.drop 4449).take 11 = hoffLits.map litDir := by
  decide +kernel

theorem hlen_run : (ConLecheX86.Text.Version29.rodata.drop 4461).take 11 = hlenLits.map litDir := by
  decide +kernel

theorem field_run : (ConLecheX86.Text.Version29.rodata.drop 4473).take 11 = fieldLits.map litDir := by
  decide +kernel

theorem lits_run : (ConLecheX86.Text.Version29.rodata.drop 4485).take 407 = litsLits.map litDir := by
  decide +kernel

theorem blob_bytes : blobLits.flatMap litBytes = ConLecheX86.Prove.Pins.Tabs.blobLits := by
  decide +kernel

theorem dump_bytes : dumpLits.flatMap litBytes = ConLecheX86.Prove.Pins.Tabs.dumpLits := by
  decide +kernel

theorem idname_bytes : idnameLits.flatMap litBytes = ConLecheX86.Prove.Pins.Tabs.idnameCls := by
  decide +kernel

theorem hoff_bytes : hoffLits.flatMap litBytes = ConLecheX86.Prove.Pins.Tabs.opHoff := by
  decide +kernel

theorem hlen_bytes : hlenLits.flatMap litBytes = ConLecheX86.Prove.Pins.Tabs.opHlen := by
  decide +kernel

theorem field_bytes : fieldLits.flatMap litBytes = ConLecheX86.Prove.Pins.Tabs.opField := by
  decide +kernel

theorem lits_bytes : litsLits.flatMap litBytes = ConLecheX86.Prove.Pins.Tabs.opLits := by
  decide +kernel

section
variable [XHost]

theorem blob_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 3958).take 27) 3958) =
      ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.blobLits) := by
  rw [blob_run, runBytes_lits, blob_bytes]

theorem dump_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 3986).take 205) 3986) =
      ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.dumpLits) := by
  rw [dump_run, runBytes_lits, dump_bytes]

theorem idname_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 4192).take 256) 4192) =
      ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.idnameCls) := by
  rw [idname_run, runBytes_lits, idname_bytes]

theorem hoff_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 4449).take 11) 4449) =
      ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opHoff) := by
  rw [hoff_run, runBytes_lits, hoff_bytes]

theorem hlen_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 4461).take 11) 4461) =
      ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opHlen) := by
  rw [hlen_run, runBytes_lits, hlen_bytes]

theorem field_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 4473).take 11) 4473) =
      ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opField) := by
  rw [field_run, runBytes_lits, field_bytes]

theorem lits_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 4485).take 407) 4485) =
      ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ ConLecheX86.Prove.Pins.Tabs.opLits) := by
  rw [lits_run, runBytes_lits, lits_bytes]

theorem cls_chunk_eq (addr : Nat → Int64) :
    ((Kraken.Labels.label! "ps_str__cls").toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop 5014).take 512) 5014) =
      (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) := by
  rw [ConLecheX86.F2.Prove.F9.RoChunks.cls_run, runBytes_lits, ConLecheX86.F2.Prove.F9.RoChunks.cls_bytes]

variable {code : Program} {k0 k1 : Nat}

theorem keep_of_label (a : CallArgs) (hro : Code ConLecheX86.Text.Version29.rodata k1)
    {i m : Nat} {l : Kraken.Label} (hlab : ConLecheX86.Text.Version29.rodata[i]? = some (.label l))
    {D : SepProp}
    (heq : ∀ addr : Nat → Int64, ((Kraken.Labels.label! l).toBitVec ↦ᵣ
        runBytes addr ((ConLecheX86.Text.Version29.rodata.drop (i + 1)).take m) (i + 1)) = D) :
    ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a ⊢
      D ∗ ConLecheX86.Prove.F9.ClCheck.RO3 code ConLecheX86.Text.Version29.rodata k0 k1 a := by
  have h := ConLecheX86.Compose.RoSplit.image_at_label (code := code) (k0 := k0) m hro rodata_data hlab
  have hk := ConLecheX86.Prove.F9.ClCheck.Fix.ro3_chunk_keep a _ _ (ROPlain.pointsToBytesRO _ _) h
  rw [heq] at hk
  exact hk

end

end ConLecheX86.F2.Tables.FrShare
