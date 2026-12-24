import ConLecheX86.Hand.Prove.F7.ProjLazyAppBase
import ConLecheX86.Prove.F7.ReduceNatBinEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__khead`**: the body's head name against `Nat.succ`'s slot and its flag byte;
every run reaches `proj_lazy__kok` or `proj_lazy__none`. -/
theorem r_khead {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (g : G W) (hh na b f' kh : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.khead g hh na b f' kh) := by
  xenter hk
  obtain ⟨hbase, hHd, h12, h13, hdi, hfnb, ⟨kk, us', hvk⟩, hlf, hlb, hna, htie⟩ := hpre
  have hbase0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlimt, hargs, hacc, hrep, hgeo, hext, hφ1, hpk⟩ := hbase0
  obtain ⟨h14t, h15t, hregs, -, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc0, -, harea⟩ := hacc
  have hacc1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc1
  have hok := hrep.1
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hB : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  obtain ⟨⟨nv, hnd⟩, ⟨lus, hlus⟩, hk32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvk
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hvk
  have hu8 : (Node.e (NodeE.const kk us')).units = 8 := by simp [Node.units, Node.small, Node.words]
  rw [hu8] at hend
  have hB' : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [hB]; exact hsA.2.1
  have hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * g.x1.hs.length) := by rw [hS]; exact hhA
  have hdi8 : s.regs.rdi.toBitVec.toNat + 8 ≤ g.x1.img.us.length := by omega
  have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hk32 hus32
  have hrN : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = kk := by
    rw [hdi]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hk32
  obtain ⟨-, hkk6, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.name_facts hok hnd
  have hF := hRn x.fe g.x1 g.σ1 hrep
  have hwk5 : (g.x1.hs.getD 5 0).toNat = x.fe.wk.get .natSuccName := hF.1
  obtain ⟨us0, hz70, hl0⟩ := hF.2.1
  have h70 : 70 < g.x1.hs.length := ConLecheX86.Prove.F7.ReduceNat.slot70 hok.wf hz70
  have hR5 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 :=
    RdOK.within hH (by rw [ConLecheX86.Prove.F7.ReduceNat.hs_off5]; omega)
  simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
  rw [← hS, ← hB]
  have hF32 : (u64At g.x1.img.us (kk + 4) >>> 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  xrun hk
  ·
    rename_i heq5
    rw [hdi] at heq5
    have hc5 : kk = (g.x1.hs.getD 5 0).toNat := ap_slot_eq hu23.1 hk32 heq5
    have hwk : M3c.wkIs x.fe kk .natSuccName = true :=
      ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mpr (by rw [hc5, hwk5])
    xcut (.none_ g)
    · exact ⟨hbase, Tie.pure W K L (v := none) (Tie.of_eq W K L htie (by
        rw [ap_tail hfnb hvk]
        simp [hwk]))⟩
    · refine SepProp.Satisfies.mono (Mem.weaken W (w := BitVec.ofNat 64 b)) ?_
      simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
      rw [← hS, ← hB]
      exact hm
  ·
    rename_i hne5 _ hjbe
    rw [hdi] at hne5
    have hc5 : kk ≠ (g.x1.hs.getD 5 0).toNat := ap_slot_ne hu23.1 hk32 hne5
    have hwk : M3c.wkIs x.fe kk .natSuccName = false := ap_wk_false (by rw [← hwk5]; exact hc5)
    simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe
    rw [hrN] at hjbe
    have h8 := ConLecheX86.Prove.F7.ReduceNat.fl_le8 hF32 hjbe
    have hno : opNameH x.fe kk = false :=
      ap_opName_false hF hnd (by omega)
    xcut (.kok g hh na b f')
    · exact ⟨hbase, hHd, h12, h13, hlf, hlb, hna, Tie.of_eq W K L htie (by
        rw [ap_tail hfnb hvk, ite_eq_right (by simp [hwk, hno])])⟩
    · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
      rw [← hS, ← hB]
      exact hm
  ·
    rename_i hne5 _ hjbe hja
    rw [hdi] at hne5
    have hc5 : kk ≠ (g.x1.hs.getD 5 0).toNat := ap_slot_ne hu23.1 hk32 hne5
    simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe hja
    rw [hrN] at hjbe hja
    have h9 := ConLecheX86.Prove.F7.ReduceNat.fl_ge9 hF32 hjbe
    have h24 := ap_fl_le24 hF32 h9 hja
    have hop : opNameH x.fe kk = true := (ap_opName_iff hF hnd).mpr ⟨h9, h24⟩
    xcut (.none_ g)
    · exact ⟨hbase, Tie.pure W K L (v := none) (Tie.of_eq W K L htie (by
        rw [ap_tail hfnb hvk]
        simp [hop]))⟩
    · refine SepProp.Satisfies.mono (Mem.weaken W (w := BitVec.ofNat 64 b)) ?_
      simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
      rw [← hS, ← hB]
      exact hm
  ·
    rename_i hne5 _ hjbe hja
    rw [hdi] at hne5
    have hc5 : kk ≠ (g.x1.hs.getD 5 0).toNat := ap_slot_ne hu23.1 hk32 hne5
    have hwk : M3c.wkIs x.fe kk .natSuccName = false := ap_wk_false (by rw [← hwk5]; exact hc5)
    simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe hja
    rw [hrN] at hjbe hja
    have h9 := ConLecheX86.Prove.F7.ReduceNat.fl_ge9 hF32 hjbe
    have h24 := ap_fl_gt24 hF32 h9 hja
    have hno : opNameH x.fe kk = false :=
      ap_opName_false hF hnd (by omega)
    xcut (.kok g hh na b f')
    · exact ⟨hbase, hHd, h12, h13, hlf, hlb, hna, Tie.of_eq W K L htie (by
        rw [ap_tail hfnb hvk, ite_eq_right (by simp [hwk, hno])])⟩
    · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
      rw [← hS, ← hB]
      exact hm

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
