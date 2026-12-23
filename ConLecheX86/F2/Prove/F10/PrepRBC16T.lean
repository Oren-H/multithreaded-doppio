import ConLecheX86.F2.Prove.F10.PrepRBC16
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

theorem r_bRecT {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k) (dh : Nat) (x : Args H) (R : SepProp)
    (ra : Int64) (t : MachineData) (cs : List (BitVec 32)) :
    (cuts dh x R ra t).Region ((F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t) (.bRec cs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
    ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h10, h11, h8, hb0, hb1, hb2, hb3, hb4⟩, ⟨hlen, hdrop⟩,
    hpk, hcol, hq6, hqn, hrdx⟩ := hpre
  have hS := hsa.1
  have hOw' : WrOK s.regs.r11.toBitVec (4 * cs.length) := by rw [h11, hlen]; exact hoa
  have hcl : x.d.n ≤ cs.length := by rw [hlen]; exact Nat.le_trans hds.nle hcap.1
  have hrl := restIdx_length_le (sel x) (s.regs.rax.toBitVec.toNat - 5)
  have hBl : (cellsB x cs (s.regs.rax.toBitVec.toNat - 5)).length = cs.length :=
    rb_cellsB_length x cs _ (by omega)
  have hOwB : WrOK s.regs.r11.toBitVec (4 * (cellsB x cs (s.regs.rax.toBitVec.toNat - 5)).length) := by
    rw [hBl]; exact hOw'
  have hi4 := rb_idx4 s.regs.rdx.toBitVec (by omega)
  simp only [fr, body, StoreCells2, DeclCells, OrderCells]
  rw [← h11]
  have hN64 : x.d.n < 2 ^ 64 := by omega
  have hsz : x.d.n = 5 + x.ds.size := by rw [hds.size, Array.size_append, hpre5]
  have hlen5 := rb_picks_len x hpre5 hkeys
  have hq32 : s.regs.rax.toBitVec.toNat + 1 < 2 ^ 32 := by omega
  xrun hk
  ·
    rename_i hne n0 n1 n2 n3 n4
    have hne' := rb_neN h8 hN64 hne
    have hlt : s.regs.rdx.toBitVec.toNat < (cellsB x cs (s.regs.rax.toBitVec.toNat - 5)).length := by
      omega
    have hc : (sel x).contains (s.regs.rax.toBitVec.toNat + 1 - 1 - 5) = false := by
      refine rb_notpicked x cs hpk hlen5 (by omega) ?_
      intro k hk
      rw [Nat.add_sub_cancel]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
        rfl | rfl | rfl | rfl | rfl
      · exact rb_ne32 hb0 n0
      · exact rb_ne32 hb1 n1
      · exact rb_ne32 hb2 n2
      · exact rb_ne32 hb3 n3
      · exact rb_ne32 hb4 n4
    rw [Nat.add_sub_cancel] at hc
    xrun hk
    have hq1 : (s.regs.rax.toBitVec + 1#64).toNat - 5 = (s.regs.rax.toBitVec.toNat - 5) + 1 := by
      rw [rb_succ64 _ (by omega)]; omega
    have hv : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 (5 + (s.regs.rax.toBitVec.toNat - 5)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    xcut (.bRec cs)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h10, h11, h8, hb0, hb1, hb2, hb3, hb4⟩, ⟨hlen, hdrop⟩,
        hpk, hcol, ?_, ?_, ?_⟩
      · rw [rb_succ64 _ (by omega)]; omega
      · rw [rb_succ64 _ (by omega)]; omega
      · rw [hq1, rb_rest_add x _ hc, rb_succ64 _ (by omega)]; omega
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      rw [hq1, rb_cellsB_add x cs _ hc (by omega), ← h11]
      rw [hi4, hrdx, hv] at hm
      xnormt
      xsep hm
    · rw [rb_succ64 _ (by omega)]; omega
  ·
    rename_i heq _
    have hqN : s.regs.rax.toBitVec.toNat = x.d.n := by rw [heq, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN64]
    have hqs : s.regs.rax.toBitVec.toNat - 5 = x.ds.size := by omega
    have hrl' := restIdx_length_le (sel x) x.ds.size
    have hrdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 (mOf x) := by
      apply BitVec.eq_of_toNat_eq
      rw [hrdx, BitVec.toNat_ofNat, hqs, mOf, Nat.mod_eq_of_lt (by omega)]
    xcut (.fK cs)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h11, ⟨hlen, hdrop⟩, hpk, hcol, by decide⟩
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      simp only [rb_cellsF_zero]
      rw [← h11]
      rw [hrdx', hqs] at hm
      xnormt
      xsep hm
    · simp <;> omega
  · rename_i hne heq
    have hne' := rb_neN h8 hN64 hne
    have hc := rb_picked x cs hpk (k := 0) (by decide) (rb_eq32 hb0 hq32 heq) hq6
    rb_next
  · rename_i hne _ heq
    have hne' := rb_neN h8 hN64 hne
    have hc := rb_picked x cs hpk (k := 1) (by decide) (rb_eq32 hb1 hq32 heq) hq6
    rb_next
  · rename_i hne _ _ heq
    have hne' := rb_neN h8 hN64 hne
    have hc := rb_picked x cs hpk (k := 2) (by decide) (rb_eq32 hb2 hq32 heq) hq6
    rb_next
  · rename_i hne _ _ _ heq
    have hne' := rb_neN h8 hN64 hne
    have hc := rb_picked x cs hpk (k := 3) (by decide) (rb_eq32 hb3 hq32 heq) hq6
    rb_next
  · rename_i hne _ _ _ _ heq
    have hne' := rb_neN h8 hN64 hne
    have hc := rb_picked x cs hpk (k := 4) (by decide) (rb_eq32 hb4 hq32 heq) hq6
    rb_next

end ConLecheX86.F2.Prove.F10.PrepareC16
