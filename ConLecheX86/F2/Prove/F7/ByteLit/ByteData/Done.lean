import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Core
import ConLecheX86.F2.Prove.Store.WordRd

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ByteData
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView)

theorem done_at {k : Nat} (hk : XInfixAt code k) : XInfixAt b2 (k + b0.length + b1.length) := by
  have h := X86WP.infix_append_right (show XInfixAt ((b0 ++ b1) ++ b2) k from hk)
  simpa only [List.length_append, Nat.add_assoc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- No byte is left. -/
theorem r_done {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 32 ≤ nd)
    (hnat : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : (mkAppK V nc).Meets 0 (Kraken.Labels.label! "st_mk_app")) (hview : LitView V)
    (x : KArgs V ConLecheX86.Prove.F7.N1) (b : ByteArray) (hb : x.σ.store.viewB? x.a.v = some b) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (byteDataK V nd).args x t) (hacc0 : (byteDataK V nd).acc x t)
    (j : Nat) (e : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat) (h0 : j = 0) :
    (cuts V nd x b R ra t).Region ((byteDataK V nd).Outcome 0 x R ra t) (.loop j e σ' x' φ') := by
  xenter hk
  obtain ⟨hsp, hal0, hbp, h14, h15, hdf, hkept, hbx, h12, h13, inv⟩ := hpre
  obtain ⟨ht14, ht15, -, hrep0, hφn, hφt, hlim, hneed0⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc0
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact ht14
  have hBx : s.regs.r15.toBitVec = x.B := by rw [h15]; exact ht15
  have hok' := inv.rep.1
  have hb' := ByteLit.viewB_ext inv.ext hb
  obtain ⟨-, hspan, hn32, hbyte⟩ := ByteLit.bytes_at hok' (V.payload inv.rep.2.1) hb'
  have hL := hview _ _ _ hrep0
  have hlen := hL.len
  have hhs : x'.hs = x.x.hs := inv.geo.2.2.2.1
  have hus : x'.img.us.length ≤ 2 ^ 32 := by rw [hok'.arena.len]; exact hok'.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := by
    rw [hBx]; exact (hacc.of_geom inv.geo).1.2.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x'.hs.length) := by
    rw [hS]; exact (hacc.of_geom inv.geo).2.2.2.1
  have hneed1 : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed0
  have htl := t.regs.rsp.toBitVec.isLt
  have hrs : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    have : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := by rw [hsp, BitVec.add_sub_cancel]
    rw [this]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by lia)
    rwa [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hj32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt inv.le hn32
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hlen' : 108 ≤ x'.hs.length := by rw [hhs]; exact hlen
  have hw0 : RdOK s.regs.rsp.toBitVec 8 := rd_stack harea (by lia) (by lia)
  have hw1 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := rd_stack harea
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hw2 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := rd_stack harea
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hw3 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := rd_stack harea
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  simp only [LMem, KCells, StoreCells2]
  rw [← hS, ← hBx]
  xstep 3
  rotate_left
  · rename_i hz
    rw [h12, h0] at hz; exact absurd hz (by decide)
  · rename_i hz
    refine X86WP.Loop.exit_goto_at (done_at hk) (X86WP.Loop.label_head (done_at hk) rfl) rfl ?_
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hslot (S := s.regs.r14.toBitVec) (hs := x'.hs)
      107 8620 (by xent) (by lia) rfl (by decide)) fun hR => ?_
    have hRa : RdOK (s.regs.r14.toBitVec + 8620#64) 4 := by
      refine RdOK.within hHr ?_
      rw [show s.regs.r14.toBitVec + 8620#64 - (s.regs.r14.toBitVec + 8192#64) = 428#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      show 428 + 4 ≤ _
      lia
    xstep 3
    clear hR hRa
    xcallK2 happ with
      (⟨x.S, x.B, x.fe, x', σ', φ', x.e, x.lo, x.lim, ⟨(x.x.hs.getD 107 0#32).toNat, e⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F0)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
      rw [← hS, ← hBx]
      xent
    case h14 => exact hS
    case h15 => exact hBx
    case hregs =>
      exact ⟨by show (BitVec.setWidth 64 (x'.hs.getD 107 0#32)).toNat = _; rw [zext32, hhs],
          zx32 h13 (live_lt V inv.rep inv.live), LiveE.ext inv.ext hL.live107, inv.live⟩
    case hrep => exact inv.rep
    case hn => exact Nat.le_trans inv.fuel hφt
    case htop => exact Nat.le_trans inv.fuel hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hacc.of_geom inv.geo
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      obtain ⟨hr1, hl1⟩ := hres1
      have hG1 : KGeom V x.x x1 := inv.geo.trans hgeo1
      have hX1 : x.σ.store.Ext σ1.store := inv.ext.trans hext1
      have hP1 := KPadsKept.trans inv.ext hext1 inv.pads hpk1
      have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 inv.fuel
      have hhs1 : x1.hs = x.x.hs := hG1.2.2.2.1
      have hlen1 : 108 ≤ x1.hs.length := by rw [hhs1]; exact hlen
      have hHr1 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by
        rw [hS]; exact (hacc.of_geom hG1).2.2.2.1
      simp only [KCells, StoreCells2]
      rw [← hS, ← hBx]
      xrun hk
      xend
      refine rmC.out_ret V v1 σ1 x1 φ1 ?_ (by first | rfl | exact hdf) ⟨rfl, hbp, rfl, rfl, h14, h15⟩ hkept
        ⟨run_done h0 hb (hL.terms x.σ rfl) inv.fold hm1, ⟨hr1, hl1⟩, hrep1, hG1, hX1, hΦ1, hP1⟩ ?_
      · show s.regs.rsp.toBitVec + 32#64 = _
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · have c := fun a v => pointsTo64_memRegion a v
        have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono_left (c _ _)))))))) hm
        simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj, KCells, StoreCells2]
        rw [frame_up hsp h24, ← hS, ← hBx, hsp]
        xsep hm2

end Region
end
end ConLecheX86.F2.Prove.F7.ByteData
