import ConLecheX86.Plain.F2.Prove.F1.PsLines3WrapL
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Entry

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem x_wrap {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.wrap j p q g c0 t0) := by
  xenter hk
  obtain ⟨⟨hcore, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hw, hlive, h13, h57, hl0, hl1, hcnt⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hcore
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have h9 := hr9
  rw [← hsz] at h9
  have htw := top_w htop
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have k1 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hLP 2425112 8 (by decide) (by decide)
  have h6b := byte6_one s.regs.r12.toBitVec
  rw [← h13] at h6b
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by omega⟩
  clear hLP hacc
  simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  ·
    xcut (.carry j p q g c0 t0)
    · exact ⟨⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hlive, h13, h57, hcnt⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
      rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    have h10 : 20 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (20#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h; omega
    xcut (.on j p q { g with cnt := g.cnt - 20#64 } c0 t0)
    · refine LpStW.enter (hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj hw hbx hr8 hr9 hr10 ⟨hpos, hr11⟩ htop ?_ ?_ ?_ hcnt h10
      · exact hlv
      · obtain ⟨d1, d2, -, -, -, -, -, h, -⟩ := hlive; exact h
      · obtain ⟨d1, d2, -, h, -, -, -, -, h'⟩ := hlive; exact fun hn => ⟨d1, h, h' hn⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    xcut (.noroom j p q { g with cnt := g.cnt - 20#64 })
    · exact ⟨⟨hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, hr11⟩, hlv.pred (by omega) (by omega) hpos hlive⟩, hj, hw, hr10⟩
    · rw [h9, htw] at hm
      simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
