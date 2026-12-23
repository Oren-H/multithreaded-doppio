import ConLecheX86.F2.Prove.F1.PsLines2Entry
import ConLecheX86.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- The keys at the entry's limit 0 are clean. -/
theorem clean_of_bare {p : PState} {m : IdImg} {g : Rd} (h : RdSt LG p m g) (h0 : g.lim = 0#64) : RdClean g := by
  obtain ⟨e1, e2, e3⟩ := h.bare h0
  exact ⟨⟨_, e1.trans (set0 4095 _ _)⟩, ⟨_, e2.trans (set0 1023 _ _)⟩, ⟨_, e3.trans (set0 1023 _ _)⟩, h.num.lv, h.nam.lv, h.lst.lv⟩

set_option maxHeartbeats 1000000 in
/-- **The loop's head**: line `k`'s first bytes choose the path; behind the last line the tables are emptied, when they were used. -/
theorem r_next {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.next j p q g) := by
  xenter hk
  obtain ⟨hpre, hcn⟩ := hpre
  have hL := hpre
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hP⟩ := hpre
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have r1 : RdOK (s.regs.r14.toBitVec + 2424888#64) 8 := rdTab_rd hwT 2424888 8 (by decide) (by decide)
  clear hwT
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  rcases Nat.lt_or_ge j x.ls.length with hj | hj
  · have hne : s.regs.rbx.toBitVec ≠ x.base + BitVec.ofNat 64 (enc x.ls).length := by
      rw [hbx]; intro h; have := (cursor_eq_iff hLA hjl x.base).1 h; omega
    have hin := in_bytes hLA hj (Nat.zero_le _) (show 8 ≤ 64 by omega)
    have r0 := rd_at (Q := LoopMem dc x R ra t q g s.regs.rsp.toBitVec) (addr := s.regs.rbx.toBitVec)
      (off x.ls j) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hbx
    have hrd : X86WP.RdOK s.regs.rbx.toBitVec 8 :=
      X86WP.RdOK.within hrL (by rw [hbx, off_toNat (by have := hLA.2.2.2; omega)]; omega)
    have hw8 : (List.take 8 (List.drop (off x.ls j) x.L)).length = 8 := by
      simp only [List.length_take, List.length_drop]; omega
    have hD8 : (D x j).take 8 = bytesU (List.take 8 (List.drop (off x.ls j) x.L)) := by
      simp only [D, bytesU_take]
    have hD4 : (D x j).take 4 = bytesU ((List.take 8 (List.drop (off x.ls j) x.L)).take 4) := by
      rw [bytesU_take, ← hD8, List.take_take]; simp
    clear h11 hP hst
    simp only [LoopMem] at r0 ⊢
    xrun hk
    ·
      rename_i hc
      xcut (.app j p q g)
      · refine ⟨hL, hj, ?_, hcn⟩
        rw [hD8]
        exact wob_eq (w := .W64) hw8 (by decide) (by rw [hc]; decide)
      · exact hm
      · omega
    ·
      rename_i hc
      xcut (.lam j p q g)
      · refine ⟨hL, hj, ?_, hcn⟩
        rw [hD4]
        exact wob_eq (w := .W32) (by simp only [List.length_take, hw8]; decide) (by decide)
          (by rw [← wob_low32 hw8, hc]; decide)
      · exact hm
      · omega
    ·
      rename_i hc
      xcut (.pi j p q g)
      · refine ⟨hL, hj, ?_, hcn⟩
        rw [hD8]
        exact wob_eq (w := .W64) hw8 (by decide) (by rw [hc]; decide)
      · exact hm
      · omega
    ·
      rename_i hc
      xcut (.nm j p q g)
      · refine ⟨hL, hj, ?_, hcn⟩
        rw [hD4]
        exact wob_eq (w := .W32) (by simp only [List.length_take, hw8]; decide) (by decide)
          (by rw [← wob_low32 hw8, hc]; decide)
      · exact hm
      · omega
    ·
      rename_i hc
      xcut (.cst j p q g)
      · refine ⟨hL, hj, ?_, hcn⟩
        rw [hD8]
        exact wob_eq (w := .W64) hw8 (by decide) (by rw [hc]; decide)
      · exact hm
      · omega
    ·
      xcut (.gen j p q g)
      · exact ⟨hL.norm, hj⟩
      · exact hm
      · omega
  · have hjl' : j = x.ls.length := by omega
    have heq : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length := by
      rw [hbx, (cursor_eq_iff hLA hjl x.base).2 hjl']
    simp only [LoopMem, RdCells]
    rw [← h14, ← h15]
    clear h11 hP
    xrun hk stops ["ps_lines__wipe"]
    · xcut (.wipe .num 0 p q g g.kn)
      · refine ⟨hsp, h14, h15, hdf, hkept, by rw [hjl', List.take_length] at hlm; exact hlm, hok, hacc, hgr, hkp, hidk, hstk0, hdc,
          hst.num.lv, hst.nam.lv, hst.lst.lv, rfl, by decide, hst.num.lk, ⟨rfl, hst.nam.lk, hst.lst.lk⟩, rfl, rfl⟩
      · simp only [LoopMem, RdCells]
        rw [← h14, ← h15]
        exact hm
      · show 150 * 2 + (512 - 0) < _
        omega
    ·
      rename_i h0
      xend
      refine ps_ret2 (r := s.regs.rsp.toBitVec) hdc p q g (clean_of_bare hst h0) hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨by rw [hjl', List.take_length] at hlm; exact hlm, hok, hacc, hgr, hkp, hidk⟩ ?_
      simp only [LoopMem, RdCells]
      rw [← h14, ← h15]
      exact hm

end ConLecheX86.F2.Prove.F1.PsLines2
