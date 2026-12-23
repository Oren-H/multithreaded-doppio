import ConLecheX86.F2.Prove.F1.PsLines2GenB
import ConLecheX86.F2.Prove.F1.PsLines2Step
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

set_option maxHeartbeats 4000000 in
/-- **`ps_lines__gen_n`**: the last expression's handle is read anew; a line that made an expression goes to `ps_lines__step`. -/
theorem r_genn {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (N : Nat) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.genn j p q g N) := by
  xenter hk
  obtain ⟨hC, hcn, hbx, hN, h12, hP, hw⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  have hsz := hok.1.ex.size
  have hle := hok.1.ex.le
  have hlen := hok.1.ex.len
  have hcap := hok.1.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := hacc.2.2.1.2.2
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem, PCells, IdCells, toW]
  rw [← h14, ← h15]
  generalize hT : RdCells s.regs.r14.toBitVec g = T
  xrun hk stops ["ps_lines__next", "ps_lines__step"]
  ·
    rename_i h0
    have h0' : p.exprs.size = 0 := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this; omega
    xcut (.next j p q g)
    · refine ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun h => absurd (h12 h) (by omega), ?_⟩, hcn⟩
      rw [h0', ← show N = 0 by omega]; exact hP
    · simp only [LoopMem, PCells, IdCells, toW]
      rw [← h14, ← h15, hT]
      xsep hm
    · show 10 * (x.ls.length - j) + 1009 < 10 * (x.ls.length - j) + 1012
      omega
  rename_i h0
  have hpos : 0 < q.ids.ne := by
    rcases Nat.eq_zero_or_pos q.ids.ne with h | h
    · rw [h] at h0; simp at h0
    · exact h
  have hix : (q.ids.ex.base + (BitVec.ofNat 64 q.ids.ne * 4#64 - 4#64) - q.ids.ex.base).toNat = 4 * (q.ids.ne - 1) := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have k1 : RdOK (q.ids.ex.base + (BitVec.ofNat 64 q.ids.ne * 4#64 - 4#64)) 4 := RdOK.of_wr (hEx.within (by rw [hix]; omega))
  have hi4 : (BitVec.ofNat 64 q.ids.ne * 4#64 - 4#64).toNat / 4 = p.exprs.size - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hw32 : (BitVec.setWidth 32 (BitVec.ofNat 64 q.ids.ne) = g.w20) ↔ p.exprs.size = N := by
    rw [hw, hsz]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    · intro h
      rw [h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xrun hk stops ["ps_lines__next", "ps_lines__step"]
  ·
    rename_i hne
    have hN' : p.exprs.size = N + 1 := by
      have : ¬ p.exprs.size = N := fun h => by rw [hw32.2 h] at hne; simp at hne
      omega
    xcut (.step j p q g)
    · refine ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, ⟨by omega, ?_⟩, ?_⟩, hcn⟩
      · show BitVec.setWidth 64 (q.ids.ex.cells.getD _ 0#32) = _
        rw [hi4]
      · rw [show p.exprs.size - 1 = N by omega]; exact hP.mid
    · simp only [LoopMem, PCells, IdCells, toW]
      rw [← h14, ← h15, hT]
      xsep hm
    · show 10 * (x.ls.length - j) + 1011 < 10 * (x.ls.length - j) + 1012
      omega
  ·
    rename_i he
    have hN' : p.exprs.size = N := hw32.1 (by simpa using he)
    xcut (.next j p q g)
    · refine ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨by omega, ?_⟩, ?_⟩, hcn⟩
      · show BitVec.setWidth 64 (q.ids.ex.cells.getD _ 0#32) = _
        rw [hi4]
      · rw [hN']; exact hP
    · simp only [LoopMem, PCells, IdCells, toW]
      rw [← h14, ← h15, hT]
      xsep hm
    · show 10 * (x.ls.length - j) + 1009 < 10 * (x.ls.length - j) + 1012
      omega

end ConLecheX86.F2.Prove.F1.PsLines2
