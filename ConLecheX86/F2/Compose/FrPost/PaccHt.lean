import ConLecheX86Text.Version14
import ConLecheX86.F2.Tables.PinTabsImage
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.Prove.PinsC16.Compose.FrPost.PinsCells
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Roots.TieRodata
import ConLecheX86Text.F2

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

open ConLecheX86.Text.Version14 (rodata)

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

/-- **The seven pin tables are readable at a host that IS the top link's host**. -/
theorem pinTabsRd_of_hX [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code ConLecheX86.Text.Version14.rodata k1) [inst : XHost]
    (hX : inst = xhostOf code ConLecheX86.Text.Version14.rodata k0 k1 a₀ t₀) :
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

theorem pinTabsRd_of_hostOf {code : Program} [XHost] [hh : HostOf code ConLecheX86.Text.Version14.rodata] :
    ∀ (x : BitVec 64) (n : Nat), (x, n) ∈ pinTabRuns → RdOK x n := by
  obtain ⟨h, k0, k1, a, t, _hc, hr, e⟩ := hh.out
  exact fun x n hmem => pinTabsRd_of_hX (code := code) (k0 := k0) (a₀ := a) (t₀ := t) hr e (x, n) hmem

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

theorem pinsAccP_entry_c16_ht {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hb : BootOK a)
    (hok : ElOK a) (hg : GrantAcc code ro k0 k1 a) {σ : St L2} (hbuf : σ.pst.buf.size = a.pb.size)
    {sbase : BitVec 64} {cap : Nat} (hswr : WrOK sbase cap)
    (hcls4 : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512) (sbuf : List (BitVec 8))
    (ht : ∀ (x : BitVec 64) (n : Nat), (x, n) ∈ pinTabRuns → RdOK x n) :
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins sbase sbuf cap) := by
  have hw : WrOK a.work a.wlen := hg.2.2.2.1
  have hL : W_SMALL_MIN ≤ Lof a := hok
  refine ⟨?_, ?_, ?_, hcls4, ?_⟩
  · show RdOK a.pins σ.pst.buf.size
    rw [hbuf]
    exact hg.2.1
  · show WrOK (Wof a + BitVec.ofNat 64 W_PN) 8388608
    exact work_wr hb hw (by simp only [W_PN, W_SMALL_MIN] at hL ⊢; omega)
  · show WrOK sbase cap
    exact hswr
  · refine ⟨ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_⟩ <;>
      simp [pinTabRuns]

/-- **At the front's hand-over, from `ht`**: the
state's pin state is `Pins.pnInit a.pb`, so its buffer is the call's. -/
theorem pinsAccP_entry_init_c16_ht {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hb : BootOK a)
    (hok : ElOK a) (hg : GrantAcc code ro k0 k1 a) {σ : St L2}
    (hpst : σ.pst = ConLecheX86.Model.Pins.pnInit a.pb) {sbase : BitVec 64} {cap : Nat}
    (hswr : WrOK sbase cap) (hcls4 : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512)
    (sbuf : List (BitVec 8))
    (ht : ∀ (x : BitVec 64) (n : Nat), (x, n) ∈ pinTabRuns → RdOK x n) :
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins sbase sbuf cap) :=
  pinsAccP_entry_c16_ht hb hok hg (by rw [hpst]; rfl) hswr hcls4 sbuf ht

end ConLecheX86.F2.Compose.FrPost.PaccHt
