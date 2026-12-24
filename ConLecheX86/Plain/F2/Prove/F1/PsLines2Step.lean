import ConLecheX86.Plain.F2.Prove.F1.PsLines2Made

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- The state with other registers than those of the frame. -/
theorem core_same {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}
    (hC : LoopCore LG room dc x t j p q g s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) :
    LoopCore LG room dc x t j p q g s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hC
  exact ⟨by rw [hrsp]; exact h1, by rw [hrsp]; exact h2, h14.trans h3, h15.trans h4, hdf.trans h5, Kept.trans' h6 hk, by rw [hbp]; exact h7, h8⟩

/-- The tables' memory does not name the prediction. -/
theorem rdCells_pred (S : BitVec 64) (g : Rd) (f i : BitVec 64) (o : BitVec 32) (c : BitVec 64) :
    RdCells S { g with fn := f, ie := i, off := o, cnt := c } = RdCells S g := rfl

/-- The state with another prediction. -/
theorem core_pred {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}
    (hC : LoopCore LG room dc x t j p q g s) (f i : BitVec 64) (o : BitVec 32)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hk : Kept s s') (hbp : s'.regs.rbp.toBitVec = i) :
    LoopCore LG room dc x t j p q { g with fn := f, ie := i, off := o, cnt := g.cnt } s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13, h14', h15', h16, h17, h18, h19, h20⟩ := hC
  exact ⟨by rw [hrsp]; exact h1, by rw [hrsp]; exact h2, h14.trans h3, h15.trans h4, hdf.trans h5, Kept.trans' h6 hk, hbp, h8, h9, h10,
    h11, h12, h13, h14', h15', h16, h17, h18, h19, ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`ps_plain__step`.** -/
theorem r_step {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.step j p q g) := by
  xenter hk
  obtain ⟨⟨hC, hbx, ⟨hpos, h11⟩, hmid⟩, hcn⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by lia⟩
  have hmid0 := hmid
  rw [hN, Nat.add_sub_cancel] at hmid
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  obtain ⟨d1, d2, hie, hfn⟩ := hmid.textsPlain
  simp only [LoopMem]
  clear hacc hrL hrN
  xrun hk stops ["ps_plain__next", "ps_plain__carry"]
  ·
    rename_i c1
    xcut (.carry j p q g)
    · exact ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, ⟨hpos, h11⟩, hmid0⟩, hcn, rfl, c1⟩
    · exact hm
    · show 10 * (x.ls.length - j) + 1010 < 10 * (x.ls.length - j) + 1011
      lia
  ·
    rename_i c1
    xcut (.next j p q g)
    · refine ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, h11⟩, ?_⟩, hcn⟩
      rw [hN]; exact hmid.step (nextImg_one c1)
    · exact hm
    · show 10 * (x.ls.length - j) + 1009 < 10 * (x.ls.length - j) + 1011
      lia

set_option maxHeartbeats 4000000 in
/-- **`ps_plain__carry`.** -/
theorem r_carry {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.carry j p q g) := by
  xenter hk
  obtain ⟨⟨hC, hbx, ⟨hpos, h11⟩, hmid⟩, hcn, h1213, c1⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by lia⟩
  have hmid0 := hmid
  rw [hN, Nat.add_sub_cancel] at hmid
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  obtain ⟨d1, d2, hie, hfn⟩ := hmid.textsPlain
  simp only [LoopMem]
  clear hacc hrL hrN
  xrun hk stops ["ps_plain__next", "ps_plain__carry"]
  ·
    rename_i c2
    xcut (.next j p q g)
    · refine ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, h11⟩, ?_⟩, hcn⟩
      rw [hN, h1213]; exact hmid.step (by rw [nextImg_nine c1, ite_eq_left (byte_ne57 (k := 6) rfl c2)]; exact congrArg some (by unfold cSum1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
    · exact hm
    · show 10 * (x.ls.length - j) + 1009 < 10 * (x.ls.length - j) + 1010
      lia
  ·
    rename_i c2 _ _ c3
    xcut (.next j p q g)
    · refine ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, h11⟩, ?_⟩, hcn⟩
      rw [hN, h1213]; exact hmid.step (by rw [nextImg_nine c1, ite_eq_right (not_not_intro (byte_eq57 (k := 6) rfl c2)), ite_eq_left (byte_ne57 (k := 5) rfl c3)]; exact congrArg some (by unfold cSum2; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
    · exact hm
    · show 10 * (x.ls.length - j) + 1009 < 10 * (x.ls.length - j) + 1010
      lia
  ·
    rename_i c2 _ _ c3 _ _ c4
    xcut (.next j p q g)
    · refine ⟨⟨core_same hC0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, h11⟩, ?_⟩, hcn⟩
      rw [hN, h1213]; exact hmid.step (by rw [nextImg_nine c1, ite_eq_right (not_not_intro (byte_eq57 (k := 6) rfl c2)), ite_eq_right (not_not_intro (byte_eq57 (k := 5) rfl c3)), ite_eq_left (byte_ne57 (k := 4) rfl c4)]; exact congrArg some (by unfold cSum3; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
    · exact hm
    · show 10 * (x.ls.length - j) + 1009 < 10 * (x.ls.length - j) + 1010
      lia
  ·
    rw [hie, putW_ie, hfn, putW_fn]
    xcut (.next j p q { g with fn := fnW 255#8 255#8, ie := ieW 255#8, off := 0#32, cnt := g.cnt })
    · exact ⟨⟨core_pred hC0 _ _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun h0 => absurd rfl h0, PredSt.reset _⟩, hcn⟩
    · simp only [LoopMem]
      rw [rdCells_pred]
      xsep hm
    · show 10 * (x.ls.length - j) + 1009 < 10 * (x.ls.length - j) + 1010
      lia

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
