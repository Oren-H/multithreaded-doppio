import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

set_option exponentiation.threshold 1000

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
/-- The byte offset of cell `r` from the base. -/
theorem r3_idx4K (a r : BitVec 64) (hr : 4 * r.toNat < 2 ^ 64) :
    (a + r * 4#64 - a).toNat = 4 * r.toNat := by
  have e : a + r * 4#64 - a = r * 4#64 := by
    generalize r * 4#64 = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The byte offset of a carved part from the area's base. -/
theorem r3_offK (a : BitVec 64) (o : Nat) (ho : o < 2 ^ 64) : (a + BitVec.ofNat 64 o - a).toNat = o := by
  have e : a + BitVec.ofNat 64 o - a = BitVec.ofNat 64 o := by
    generalize BitVec.ofNat 64 o = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]

omit [XHost] in
theorem r3_r8_cellsK (M : Nat) : 4 * (r8Of M / 4) = r8Of M := by
  unfold r8Of
  lia

omit [XHost] in
theorem r3_r8_geK (M : Nat) : M ≤ r8Of M / 4 := by
  unfold r8Of
  lia

omit [XHost] in
theorem r3_take_succK (os cs : List (BitVec 32)) (j : Nat) (hj : j < os.length) (hjc : j < cs.length)
    (h : os.take j = cs.take j) :
    (os.set j (cs.getD j 0#32)).take (j + 1) = cs.take (j + 1) := by
  have hj' : j < (os.set j (cs.getD j 0#32)).length := by rw [List.length_set]; exact hj
  rw [List.take_succ_eq_append_getElem hj', List.take_set_of_le (Nat.le_refl j), h,
    List.take_succ_eq_append_getElem hjc, List.getElem_set_self,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, Option.getD_some]

theorem r_copyK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (tg : Std.HashMap Nat Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.copy g im tg) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, h2t, htg, htgeq, hcs, hrcx, hrsi, hrdi, hrdx, hos⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hsr, hsw, hargs, hacc, hm6, hmn, hn28, htop⟩ := hcom
  obtain ⟨hok, hds, hneeds, hmle, hcb⟩ := hargs
  obtain ⟨hsa, hda, hoa, hha⟩ := hacc
  obtain ⟨hgl, hv10, hv26, hfit⟩ := hgeo
  obtain ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩ := hlen
  have hlg31 : g.lg ≤ 31 := hgl.2.1
  have hfwlen : im.fw.length = 79 := hfix.1.1
  have hfw14 : im.fw.getD 14 0#64 = aT x g := by
    obtain ⟨-, -, -, -, -, -, -, h, -, -, -⟩ := hfix
    exact h
  have hAw : WrOK x.hi.hb (hxOf x) := by
    have h := hha.1
    rw [hneeds.zero, List.length_replicate] at h
    exact h
  have hOw : WrOK x.o.ob (4 * x.o.cells.length) := hoa
  have hoOff : (aO x g - x.hi.hb).toNat = oOff x.o.m g := by
    refine r3_offK _ _ ?_
    show 8 * 2 ^ g.lg + r8Of x.o.m < 2 ^ 64
    lia
  have hOldW : WrOK (aO x g) (4 * im.os.length) := by
    refine hAw.within ?_
    rw [hoOff, hosl, r3_r8_cellsK]
    show 8 * 2 ^ g.lg + r8Of x.o.m + r8Of x.o.m ≤ hxOf x
    lia
  rw [← hrsi] at hOw
  rw [← hrdi] at hOldW
  simp only [fr, bodyC, OrderCells, areaC]
  rw [← hrsi, ← hrdi]
  have hrdxn : s.regs.rdx.toBitVec.toNat = x.o.m := by
    rw [hrdx, BitVec.toNat_ofNat]; lia
  have hcsm : x.o.m ≤ im.cs.length := by rw [hcsl]; exact hmle
  have hosm : x.o.m ≤ im.os.length := by rw [hosl]; exact r3_r8_geK x.o.m
  xrun hk
  · rename_i hne0
    have hne : s.regs.rcx.toBitVec ≠ s.regs.rdx.toBitVec := by simpa using hne0
    have hlt : s.regs.rcx.toBitVec.toNat < x.o.m := by
      rcases Nat.lt_or_ge s.regs.rcx.toBitVec.toNat x.o.m with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by lia)) hne
    have a4 : (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64 - s.regs.rsi.toBitVec).toNat
        = 4 * s.regs.rcx.toBitVec.toNat := r3_idx4K _ _ (by lia)
    have b4 : (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 4#64 - s.regs.rdi.toBitVec).toNat
        = 4 * s.regs.rcx.toBitVec.toNat := r3_idx4K _ _ (by lia)
    have j4 : 4 * s.regs.rcx.toBitVec.toNat / 4 = s.regs.rcx.toBitVec.toNat := by lia
    xrun hk
    have jc : BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4 = s.regs.rcx.toBitVec.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    have hrcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    simp only [jc]
    xcut (.copy g { im with os := im.os.set s.regs.rcx.toBitVec.toNat (im.cs.getD s.regs.rcx.toBitVec.toNat 0#32) } tg)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩,
        ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩,
        ⟨hixl, htsl, ?_, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, hcs, ?_, hrsi, hrdi, hrdx, ?_⟩
      · show (im.os.set _ _).length = r8Of x.o.m / 4
        rw [List.length_set]; exact hosl
      · rw [hrcx1]; lia
      · rw [hrcx1]
        show (im.os.set _ _).take _ = _
        rw [hcs]
        exact r3_take_succK im.os x.o.cells _ (by lia) (by lia) (hcs ▸ hos)
    · simp only [fr, bodyC, OrderCells, areaC]
      rw [← hrsi, ← hrdi]
      xnormt
      xsep hm
    · rw [hrcx1]; lia
  · have hceq : s.regs.rcx.toBitVec.toNat = x.o.m := by
      have h : s.regs.rcx.toBitVec = s.regs.rdx.toBitVec := by assumption
      rw [h]; exact hrdxn
    have f112 : (s.regs.rsp.toBitVec + 112#64 - s.regs.rsp.toBitVec).toNat = 112 :=
      r3_offK _ 112 (by lia)
    xrun hk
    xcut (.mP g im tg)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩,
        ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩,
        ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, ?_, ?_, ?_, ?_, hfw14, hrdi, hrsi,
        hrdx, ?_⟩
      · rw [← hceq]; exact hos
      · lia
      · rw [preL_zero]; rfl
      · simp
      · rw [preL_zero]; simpa using hcs
    · simp only [fr, bodyC, OrderCells, areaC]
      rw [← hrsi, ← hrdi]
      xnormt
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F10.HoistC16
