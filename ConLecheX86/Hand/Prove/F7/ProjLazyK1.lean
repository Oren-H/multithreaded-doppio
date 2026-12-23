import ConLecheX86.Hand.Prove.F7.ProjLazyAppBase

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
/-- **The region of `proj_lazy__k1`**: the level-list test and the name against the slots of `Nat.succ` and
`ByteArray.size`; every run reaches `proj_lazy__def` or `proj_lazy__none`. -/
theorem r_k1 {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (h c us : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.k1 x1 φ1 h c us) := by
  xenter hk
  obtain ⟨hbase, hhead, htie⟩ := hpre
  have hbase0 := hbase
  have hhead0 := hhead
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlimt, hargs, hacc, hrep, hgeo, hext, hφ1, hpk⟩ := hbase0
  obtain ⟨hbp, h12, hvh, hfn, hna⟩ := hhead0
  try dsimp only at hrep hgeo hext hφ1 hpk
  obtain ⟨h14t, h15t, hregs, -, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc0, -, harea⟩ := hacc
  replace hacc0 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc0
  have hok := hrep.1
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hB : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  obtain ⟨⟨nv, hnd⟩, ⟨lus, hlus⟩, hc32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hvh
  have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  rw [hu8] at hend
  have hB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB]; exact RdOK.of_wr hsA.2.1
  have hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by rw [hS]; exact hhA
  have hbp8 : s.regs.rbp.toBitVec.toNat + 8 ≤ x1.img.us.length := by omega
  simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
  rw [← hS, ← hB]
  xrun hk
  have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hc32 hus32
  have hrdx : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = us := by
    rw [hbp]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
  generalize BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32) = rU at hrdx ⊢
  obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hlus
  have hrU4 : rU.toNat + 4 ≤ x1.img.us.length := by omega
  xstep
  ·
    rename_i hz0
    have hlsne : lus ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hlus hrdx hz0
    clear hz0
    xrun hk
    xcut (.dfn x1 φ1 h c us 1)
    · exact ⟨hbase, hhead, Tie.of_eq W K L htie (by
        have hb : (x.σ.store.viewLs? us == some []) = false := by rw [hlus]; simpa using hlsne
        rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_lnil x.σ us), hb]
        simp)⟩
    · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
      rw [← hS, ← hB]
      exact hm
  ·
    rename_i hz0
    have hnil : lus = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hlus hrdx hz0
    clear hz0
    subst hnil
    have hrN : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = c := by
      rw [hbp]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hc32
    generalize BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32) = rN at hrN ⊢
    have hF := hRn x.fe x1 x.σ hrep
    have hwk5 := @id ((x1.hs.getD 5 0).toNat = x.fe.wk.get .natSuccName) hF.1
    obtain ⟨us0, hz70, hl0⟩ := hF.2.1
    have h70 := @id (70 < x1.hs.length) (ConLecheX86.Prove.F7.ReduceNat.slot70 hok.wf hz70)
    have hR5 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 :=
      RdOK.within hH (by rw [ConLecheX86.Prove.F7.ReduceNat.hs_off5]; omega)
    have hb : (x.σ.store.viewLs? us == some []) = true := by rw [hlus]; rfl
    xstep 1
    xstep
    ·
      rename_i heq5
      have hc5 := @id (c = (x1.hs.getD 5 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_eq hrN hc32 heq5)
      have hwk : M3c.wkIs x.fe c .natSuccName = true :=
        ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mpr (by rw [hc5, hwk5])
      xcut (.none_ ⟨x1, x.σ, φ1⟩)
      · exact ⟨hbase, Tie.pure W K L (v := none) (σ := x.σ) (Tie.of_eq W K L htie (by
          rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_lnil x.σ us), hb]
          simp [hwk]))⟩
      · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
          ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
        rw [← hS, ← hB]
        refine SepProp.Satisfies.mono ?_ hm
        xent
    ·
      rename_i hne5
      have h101 := @id (101 < x1.hs.length) hF.2.2.2.2.2
      have hR101 : RdOK (s.regs.r14.toBitVec + 8596#64) 4 :=
        RdOK.within hH (by rw [ap_hs_off101]; omega)
      xrun hk
      ·
        rename_i heqS
        have hsz := @id ((x1.hs.getD 101 0).toNat = x.fe.wk.get .byteArraySizeName) hF.2.2.2.2.1
        have hcS := @id (c = (x1.hs.getD 101 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_eq hrN hc32 heqS)
        have hwk : M3c.wkIs x.fe c .byteArraySizeName = true := ap_size_iff.mpr (by rw [hcS, hsz])
        xcut (.none_ ⟨x1, x.σ, φ1⟩)
        · exact ⟨hbase, Tie.pure W K L (v := none) (σ := x.σ) (Tie.of_eq W K L htie (by
            rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_lnil x.σ us), hb]
            simp [hwk]))⟩
        · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
            ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
          rw [← hS, ← hB]
          refine SepProp.Satisfies.mono ?_ hm
          xent
      ·
        rename_i hneS
        have hc5 := @id (c ≠ (x1.hs.getD 5 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrN hc32 hne5)
        have hwk : M3c.wkIs x.fe c .natSuccName = false := by
          cases hw : M3c.wkIs x.fe c .natSuccName with
          | false => rfl
          | true => exact absurd (by rw [hwk5]; exact ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mp hw) hc5
        have hsz := @id ((x1.hs.getD 101 0).toNat = x.fe.wk.get .byteArraySizeName) hF.2.2.2.2.1
        have hcS := @id (c ≠ (x1.hs.getD 101 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrN hc32 hneS)
        have hwkS : M3c.wkIs x.fe c .byteArraySizeName = false := by
          cases hw : M3c.wkIs x.fe c .byteArraySizeName with
          | false => rfl
          | true => exact absurd (by rw [hsz]; exact ap_size_iff.mp hw) hcS
        xcut (.dfn x1 φ1 h c us 1)
        · exact ⟨hbase, hhead, Tie.of_eq W K L htie (by
            rw [ConLecheX86.Prove.F7.RM.bind_ok (ap_lnil x.σ us), hb]
            simp [hwk, hwkS])⟩
        · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
            ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, ConLecheX86.Prove.Store.StoreCells2]
          rw [← hS, ← hB]
          refine SepProp.Satisfies.mono ?_ hm
          xent

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
