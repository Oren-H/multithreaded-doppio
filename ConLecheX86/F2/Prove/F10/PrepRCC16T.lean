import ConLecheX86.F2.Prove.F10.PrepRCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.PrepCutsC16T
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

theorem r_cKT {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k) (dh : Nat) (x : Args H) (R : SepProp)
    (ra : Int64) (t : MachineData) (cs : List (BitVec 32)) :
    (cuts dh x R ra t).Region ((F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t) (.cK cs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
    ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h10, h11, ⟨hlen, hdrop⟩, hpk, hc5, hnc⟩ := hpre
  have hS := hsa.1
  have hOw : WrOK x.o.ob (4 * x.o.cells.length) := hoa
  have hOw' : WrOK s.regs.r11.toBitVec (4 * cs.length) := by rw [h11, hlen]; exact hoa
  have hcl : x.d.n ≤ cs.length := by rw [hlen]; exact Nat.le_trans hds.nle hcap.1
  simp only [fr, body, StoreCells2, DeclCells, OrderCells]
  rw [← h11]
  have hK : s.regs.rcx.toBitVec.toNat < 2 ^ 31 := by omega
  have hi4 := rc_idx4 s.regs.rcx.toBitVec (by omega)
  xrun hk
  ·
    rename_i hr5 _ hz
    have hr5' := rc_ne_lit (c := 4) (by omega) (by decide) hr5
    rw [hi4] at hz
    have hz' : cs.getD s.regs.rcx.toBitVec.toNat 0#32 ≠ 0#32 := by simpa using hz
    xcut (.cJ cs)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h10, h11, ⟨hlen, hdrop⟩, hpk, by omega, hnc, ?_, hz', ?_,
        ?_, ?_⟩
      · rw [rc_sw64, hi4]
      · rw [rc_succ32 _ hK]; omega
      · rw [rc_succ32 _ hK]; omega
      · intro j h1 h2; rw [rc_succ32 _ hK] at h2; omega
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      rw [← h11]
      xnormt
      xsep hm
    · rw [rc_succ32 _ hK]; omega
  ·
    rename_i h5
    have h5' : s.regs.rcx.toBitVec.toNat = 4 := rc_eq_lit (by omega) (by decide) h5
    have hlen5 := rc_picks_len x hpre5 hkeys
    xcut (.bRec cs)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h10, h11, h10, rc_sw64 _, rc_sw64 _, rc_sw64 _, rc_sw64 _,
        rc_sw64 _⟩, ⟨hlen, hdrop⟩, hpk, rc_nocol x cs hpk hlen5 (h5' ▸ hnc), by decide, hn6, ?_⟩
      simp [restIdx]
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      simp only [rc_cellsB_zero]
      rw [← h11]
      xnormt
      xsep hm
    · omega
  ·
    rename_i hr5 _ hz
    have hr5' := rc_ne_lit (c := 4) (by omega) (by decide) hr5
    rw [hi4] at hz
    xcut (.cK cs)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h10, h11, ⟨hlen, hdrop⟩, hpk, ?_, ?_⟩
      · rw [rc_succ32b _ hK]; omega
      · rw [rc_succ32b _ hK]
        intro k1 j h1 h2 h3 h4
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
        · exact hnc k1 j h1 h2 h3 h4
        · subst h1; exact absurd hz h4
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      rw [← h11]
      xnormt
      xsep hm
    · rw [rc_succ32b _ hK]; omega

theorem r_cJT {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k) (dh : Nat) (x : Args H) (R : SepProp)
    (ra : Int64) (t : MachineData) (cs : List (BitVec 32)) :
    (cuts dh x R ra t).Region ((F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t) (.cJ cs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
    ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h10, h11, ⟨hlen, hdrop⟩, hpk, hc5, hnc, hax, hnz, hkj, hj6,
    hdis⟩ := hpre
  have hS := hsa.1
  have hOw' : WrOK s.regs.r11.toBitVec (4 * cs.length) := by rw [h11, hlen]; exact hoa
  have hcl : x.d.n ≤ cs.length := by rw [hlen]; exact Nat.le_trans hds.nle hcap.1
  simp only [fr, body, StoreCells2, DeclCells, OrderCells]
  rw [← h11]
  have hK : s.regs.rcx.toBitVec.toNat < 2 ^ 31 := by omega
  have hJ : s.regs.rdx.toBitVec.toNat < 2 ^ 31 := by omega
  have hi4 := rc_idx4 s.regs.rdx.toBitVec (by omega)
  have hax' := rc_sw_eq hax
  xrun hk
  ·
    rename_i hj6'
    have hj6'' := rc_ne_lit (c := 5) (by omega) (by decide) hj6'
    have hrd : s.regs.rdx.toBitVec.toNat < cs.length := by omega
    xrun hk
    ·
      xend
      exact prep_endT (Or.inl rfl) h14 h15 hdf hkept (by give_mem hm)
    ·
      rename_i hne
      rw [hi4, hax'] at hne
      have hne' : cs.getD s.regs.rcx.toBitVec.toNat 0#32 ≠ cs.getD s.regs.rdx.toBitVec.toNat 0#32 := by
        simpa using hne
      xcut (.cJ cs)
      · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
          ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h10, h11, ⟨hlen, hdrop⟩, hpk, hc5, hnc, hax, hnz, ?_, ?_,
          ?_⟩
        · rw [rc_succ32b _ hJ]; omega
        · rw [rc_succ32b _ hJ]; omega
        · rw [rc_succ32b _ hJ]
          intro j h1 h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | h2
          · exact hdis j h1 h2
          · subst h2; exact hne'
      · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
        rw [← h11]
        xnormt
        xsep hm
      · rw [rc_succ32b _ hJ]; omega
  ·
    rename_i h6
    have h6' : s.regs.rdx.toBitVec.toNat = 5 := rc_eq_lit (by omega) (by decide) h6
    xcut (.cK cs)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h10, h11, ⟨hlen, hdrop⟩, hpk, ?_, ?_⟩
      · rw [rc_succ32b _ hK]; omega
      · rw [rc_succ32b _ hK]
        intro k1 j h1 h2 h3 h4
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
        · exact hnc k1 j h1 h2 h3 h4
        · subst h1; exact hdis j h2 (by omega)
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      rw [← h11]
      xnormt
      xsep hm
    · rw [rc_succ32b _ hK]; omega

end ConLecheX86.F2.Prove.F10.PrepareC16
