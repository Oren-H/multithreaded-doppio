import ConLecheX86.Compose.FrPost.PinsCellsC16M
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.IfaceWhole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Model.Pins
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf pnBlobC pnDumpC pnEntryC pnIdnameC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' words64_zero words32_zero at'_add)
open ConLecheX86.F2.Compose.OuterPins.C16 (PinsPure)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)

namespace ConLecheX86.F2.Compose.FrPost.C16M

theorem cStrbuf_bounds {M : LMap} {L : Nat} (hM : M.Is L) : 0 < M.cStrbuf ∧ M.cStrbuf ≤ 2 ^ 28 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_⟩ <;> (simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]; decide)

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

theorem pins_entry_cells {M : LMap} {L : Nat} (hM : M.Is L)
    (W B pins sbase : BitVec 64) (sbuf : List (BitVec 8)) (pb : ByteArray)
    (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2)
    (hpst : σ.pst = pnInit pb) (hpins : σ.pins = pinsOfBuf pb)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hp : pb.size < 2 ^ 64)
    (hlen : pb.size < 2 ^ 64) (hsb : sbuf.length = M.cStrbuf)
    (hinl : ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2)
    (hpacc : ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry W pins sbase sbuf M.cStrbuf)) :
    (cellsAt W [(S_PN_BASE, at' W W_PN)] ∗ cellsAt W [(S_PN_SLOT, 0#64), (S_PN_SLOT + 8, 0#64)] ∗
      zeroAreas W [(W_PN, C_PN)] ∗
      (pins ↦ᵣ ConLecheX86.Check.bytesOf pb) ∗
      (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.Pins.PinTabs ∗
      ((W + 1416#64) ↦₆₄ pins) ∗ ((W + 1424#64) ↦₆₄ BitVec.ofNat 64 pb.size) ∗ ((W + 848#64) ↦₆₄ 0#64) ∗
      ((W + 856#64) ↦₆₄ 0#64) ∗ ((W + 1616#64) ↦₆₄ sbase) ∗ ((W + 2176#64) ↦₆₄ BitVec.ofNat 64 M.cStrbuf) ∗
      (sbase ↦ₛ sbuf)) ⊢
    ConLecheX86.F2.Compose.OuterPins.C16.cells W B σ
        (ConLecheX86.Compose.FrPost.C16.pinsEntry W pins sbase sbuf M.cStrbuf) ∗
      ((at' W (W_PN + 1081344) ↦ₛ List.replicate 1015808 0) ∗
        (at' W (W_PN + 6291456) ↦ₛ List.replicate 2097152 0)) := by
  obtain ⟨hcap0, hcap⟩ := cStrbuf_bounds hM
  rw [← ConLecheX86.Compose.FrPost.C16M.pinTabs_c16]
  have e1 : W_PN = 268435456 := rfl
  have e2 : ConLecheX86.F2.Model.Layout.W_SMALL_MIN = 14159970304 := rfl
  have hsm := hM.small_le_endB
  have hWn : (at' W W_PN).toNat + 8388608 < 2 ^ 64 := by
    rw [at', BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpure : PinsPure σ (ConLecheX86.Compose.FrPost.C16.pinsEntry W pins sbase sbuf M.cStrbuf) := by
    refine ⟨⟨List.length_replicate .., ?_, ?_, ?_, ?_⟩, List.length_replicate .., hWn,
      ⟨⟨List.length_replicate .., List.length_replicate ..⟩, rfl, hsb, hcap0, hcap⟩, ?_, ?_, ?_, ?_⟩
    · rw [hpst]; exact Nat.zero_le _
    · rw [hpst]; exact Nat.zero_le _
    ·
      rw [hpst]; exact ⟨hlen, hlen⟩
    · intro k hk; rw [hpst] at hk; exact absurd hk (Nat.not_lt_zero _)
    · rw [hpst]; exact ConLecheX86.Link.pnInit_inv _ _
    · rw [hpst, hpins]; rfl
    · exact hinl
    · exact hpacc
  rw [ConLecheX86.Compose.FrPost.pn_area_split]
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hpure))
  simp only [ConLecheX86.F2.Compose.OuterPins.C16.PinsMem, ConLecheX86.Compose.OuterPins.C16.DumpCellsR, PinWords,
    ScratchCells, ConLecheX86.Compose.FrPost.C16.pinsEntry, hpst, pnInit]
  rw [words64_zero, words64_zero, words32_zero, at'_add, at'_add, at'_add]
  have hbits : bitsOf pb = ConLecheX86.Check.bytesOf pb := rfl
  rw [hbits]
  simp only [cellsAt, sepConj_emp, S_PN_BASE, S_PN_SLOT, pointsToWords64, Array.size_empty, BitVec.ofNat_eq_ofNat,
    Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  xent

end ConLecheX86.F2.Compose.FrPost.C16M

/-! ## Axioms -/
