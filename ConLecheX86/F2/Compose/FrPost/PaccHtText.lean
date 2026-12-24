import ConLecheX86.F2.Compose.FrPost.PaccHt
import ConLecheX86.F2.Tables.PinTabsImageText

open Kraken.X64

open X86WP
open ConLecheX86.Check
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (rdOK_at_label dirLen)
open ConLecheX86.Compose.FrPost (pinTabRuns RunsInImage)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)
open ConLecheX86.F2.Model.Layout (W_PN W_SMALL_MIN)
open ConLecheX86.Compose.Values.PartFrAcc (work_wr)
open ConLecheX86.F2.Tables.PinTabsImage (lab_pn_dump_lits lab_pn_op_hoff lab_pn_op_hlen lab_pn_op_field
  lab_pn_op_lits lab_pn_blob_lits lab_pn_idname_cls)

namespace ConLecheX86.F2.Compose.FrPost.PaccHt

open ConLecheX86.Text.Version26 (rodata)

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

/-- **The seven pin tables are readable at a host that IS the top link's host**, or that host with fewer writable bytes. -/
theorem pinTabsRd_of_hX [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code ConLecheX86.Text.Version26.rodata k1) [inst : XHost]
    {Q : Nat → Prop} (hX : inst = (xhostOf code ConLecheX86.Text.Version26.rodata k0 k1 a₀ t₀).narrow Q) :
    ∀ r ∈ pinTabRuns, RdOK r.1 r.2 := by
  have hdata := ConLecheX86.F2.Prove.F9.RoChunks.rodata_data
  have hlen := ConLecheX86.F2.Prove.F9.RoChunks.rodata_length
  subst hX
  intro r hr
  simp only [pinTabRuns, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h <;> subst h
  · exact rdOK_at_label (n := 205) hro hdata lab_pn_dump_lits (by omega)
      pn_dump_lits_len
  · exact rdOK_at_label (n := 11) hro hdata lab_pn_op_hoff (by omega)
      pn_op_hoff_len
  · exact rdOK_at_label (n := 11) hro hdata lab_pn_op_hlen (by omega)
      pn_op_hlen_len
  · exact rdOK_at_label (n := 11) hro hdata lab_pn_op_field (by omega)
      pn_op_field_len
  · exact rdOK_at_label (n := 407) hro hdata lab_pn_op_lits (by omega)
      pn_op_lits_len
  · exact rdOK_at_label (n := 27) hro hdata lab_pn_blob_lits (by omega)
      pn_blob_lits_len
  · exact rdOK_at_label (n := 256) hro hdata lab_pn_idname_cls (by omega)
      pn_idname_cls_len

theorem pinTabsRd_of_hostOf {code : Program} [XHost] [hh : HostOf code ConLecheX86.Text.Version26.rodata] :
    ∀ (x : BitVec 64) (n : Nat), (x, n) ∈ pinTabRuns → RdOK x n := by
  obtain ⟨h, k0, k1, a, t, _hc, hr, _, e⟩ := hh.out
  exact fun x n hmem => pinTabsRd_of_hX (code := code) (k0 := k0) (a₀ := a) (t₀ := t) hr e (x, n) hmem

end ConLecheX86.F2.Compose.FrPost.PaccHt
