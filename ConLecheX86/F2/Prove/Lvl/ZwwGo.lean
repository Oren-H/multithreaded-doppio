import ConLecheX86.F2.Prove.Lvl.ZwwSeek

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of tagNe)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Zww

open ConLecheX86.Prove.Lvl.Zww (allZ_zero allZ_succ allZ_max allW hasW view_of_decodeL)

variable [XHost]

theorem go_entry {k : Nat} (hk : XInfixAt goCode k) (n : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (gcuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hsi, hst, hP⟩, hun⟩, ⟨⟨hrB, hrS, hsa⟩, hrL, hwL⟩, hstk⟩ := hpre
  simp only [goBelow, goC, Cells, MachineData.noMem]
  have e12 := hsaved.2.2.1
  rw [← h14, ← h15, ← e12]
  rw [← h14] at hrS
  xstep 2
  xstep 1
  · xend
    exact go_exh (n := n) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    obtain ⟨hwf, har, hdl, hdm, hlim⟩ := hst
    have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
    rw [← hsp, split24 (by lia)]
    xrun hk
    xcut .loop
    · obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
      refine ⟨?_, h12 ▸ hrL, h12 ▸ hwL⟩
      unfold LoopRegs
      refine ⟨?_, ?_, h12, h13, h14', h15', hdf, hkept, h14, h15, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hrB,
        h14 ▸ hrS, hsp ▸ hsa, ?_, ?_, ?_, ?_, x.u, x.l, ?_, Nat.le_refl _, hdl, rfl⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hr32
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hw32
      · rw [← hsp]; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.v
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (a := s.regs.rsi.toBitVec.toNat % 2 ^ 32) (by lia)]
        exact hsi
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.u
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (a := s.regs.rdi.toBitVec.toNat % 2 ^ 32) (by lia)]
        exact hdi
    · obtain ⟨hbx, hbp, -, -, -, -⟩ := hsaved
      simp only [GoFrame, Cells]
      rw [← hbx, ← hbp, ← h14, ← h15, ← e12]
      have e1 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e3 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2, e3]
      refine SepProp.Satisfies.mono ?_ hm
      simp only [sepConj_assoc]
      generalize LCells x s.regs.r12.toBitVec = Z
      xent
    · have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).isLt
      lia

set_option maxHeartbeats 4000000 in
theorem go_loop {k : Nat} (hk : XInfixAt goCode k) (n : Nat)
    (hrec : (goBelow n).Meets 0 (Kraken.Labels.label! "lvl_zww_all_go")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (gcuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hrB, hrS, hsa,
    hr40, hw40, hlo32, hbp, h, lh, hbx, hhu, hdh, hI⟩, hrL, hwL⟩ := hpre
  simp only [GoFrame, Cells]
  rw [← hS, ← hB]
  rw [← hS] at hrS
  rw [← hB] at hrB
  have hcap := hwf.cap_le
  have hlenc := har.len
  obtain ⟨ps, hps⟩ : ∃ ps, Level.zeronessOf x.m = .ifAllZero ps := by
    rcases e : Level.zeronessOf x.m with _ | ps
    · exact absurd e hP
    · exact ⟨ps, rfl⟩
  have hvlt : x.v < 2 ^ 32 := by
    obtain ⟨ent, hent⟩ := view_of_decodeL hdm
    have := (lnode hwf har hent).1
    lia
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := hsa.2.1; rw [hsp] at hlo32 this ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlo32 this ⊢; lia
  rcases lh with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | q
  ·
    have hv := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 16 := hbx ▸ htag
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 16 := tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n20 := tagNe hX 20
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · show (BitVec.ofNat 64 1 : BitVec 64) = BitVec.ofNat 64 (allW x.m x.l).toNat
      rw [hI, allW_eq hps, allZ_zero]; rfl
    · rw [← hS, ← hB]; exact hm
  ·
    obtain ⟨a, hv, -, -⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 17 := hbx ▸ htag
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 17 := tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    xrun hk
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · show (0#64 : BitVec 64) = BitVec.ofNat 64 (allW x.m x.l).toNat
      rw [hI, allW_eq hps, allZ_succ]; rfl
    · rw [← hS, ← hB]; exact hm
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 18 := hbx ▸ htag
    replace hfo : u64At x.us (h + 2) = pack a b := hfo
    obtain ⟨hanU, hbnU⟩ := kids_units hfo (by lia) (by lia)
    rw [← hbx] at hanU hbnU
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 18 := tagXu htag
    have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    have hh : h < 2 ^ 32 := by lia
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, a, l1, x.v, x.m⟩ : Args) (frame := F)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, LCells, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← hS, ← hB, h12]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hS, hB, (by rw [hanU]; lia), ?_, ⟨hwf, har, hda, hdm, hlim⟩, hP⟩, by lia⟩
      simp only [BitVec.toNat_setWidth, hbp]; lia
    case hacc =>
      simp only [goBelow, goC, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hB ▸ hrB, hS ▸ hrS, ?_⟩, h12 ▸ hrL, h12 ▸ hwL⟩
      have h32 := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32
      exact h32
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goBelow, goC, walkC, afterCall, MachineData.noMem, allR] at hres
      simp only [goBelow, goC, Cells, sepConj_assoc]
      rw [← hS, ← hB]
      have e2 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = (allW x.m l1).toNat := by
        rw [hres]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        cases allW x.m l1 <;> rfl
      have hbn := hbnU
      have hLeq : ∀ S B, LCells (⟨S, B, x.st, x.us, x.lo, x.lim, a, l1, x.v, x.m⟩ : Args) = LCells x := fun _ _ => rfl
      xrun hk
      ·
        have hc1 : allW x.m l1 = true := by
          have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          cases e : allW x.m l1
          · rw [hres, e] at h1; exact absurd h1 (by decide)
          · rfl
        xcut .loop
        · refine ⟨?_, hrL, hwL⟩
          unfold LoopRegs
          refine ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun,
            hB ▸ hrB, hS ▸ hrS, hsa, hr40, hw40, hlo32, hbp, b, l2, hbn, by lia, hdb, ?_⟩
          show allW x.m x.l = allW x.m l2
          rw [hI, allW_eq hps, allZ_max, allW_eq hps]
          rw [allW_eq hps] at hc1
          rw [hc1, Bool.true_and]
        · simp only [GoFrame, Cells, split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
          rw [← hS, ← hB, ← h12]
          rw [hLeq] at hm
          xsep hm
        · rw [hbn, hbx]; lia
      ·
        have hc0 : allW x.m l1 = false := by
          have h1 := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          have h2 := congrArg BitVec.toNat h1
          rw [e2] at h2
          cases e : allW x.m l1
          · rfl
          · rw [e] at h2; exact absurd h2 (by decide)
        xend
        refine go_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
        · show s'.regs.rax.toBitVec = BitVec.ofNat 64 (allW x.m x.l).toNat
          rw [hres, hI, hc0, allW_eq hps, allZ_max]
          rw [allW_eq hps] at hc0
          rw [hc0, Bool.false_and]
        · simp only [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
          rw [← hS, ← hB, ← h12]
          rw [hLeq] at hm
          xsep hm
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 19 := hbx ▸ htag
    replace hfo : u64At x.us (h + 2) = pack a b := hfo
    obtain ⟨hanU, hbnU⟩ := kids_units hfo (by lia) (by lia)
    rw [← hbx] at hanU hbnU
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 19 := tagXu htag
    have n18 := tagNe hX 18; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    xrun hk
    have hh : h < 2 ^ 32 := by lia
    have hbn := hbnU
    xcut .loop
    · refine ⟨?_, hrL, hwL⟩
      unfold LoopRegs
      exact ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hB ▸ hrB,
        hS ▸ hrS, hsa, hr40, hw40, hlo32, hbp, b, l2, hbn, by lia, hdb,
        by show allW x.m x.l = allW x.m l2; rw [hI]; rfl⟩
    · simp only [GoFrame, Cells]; rw [← hS, ← hB]; xsep hm
    · rw [hbn, hbx]; lia
  ·
    obtain ⟨qa, hv, -, hdq⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := hbx ▸ htag
    have hj : s.regs.rbx.toBitVec.toNat < x.us.length := by lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
        BitVec.ofNat 32 20 := tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n16 := tagNe hX 16; have n17 := tagNe hX 17
    have hh : h < 2 ^ 32 := by lia
    unfold LCells
    refine wpS_openL (fun ks hks => ?_)
    have hkl : 0 < ks.length := by rw [hks.1]; decide
    have hrL' := hrL
    have hwL' := hwL
    rw [← h12] at hrL' ⊢
    xrun hk
    have hcx : (BitVec.setWidth 64 (ks.getD 0 0#32)).toNat = (ks.getD 0 0#32).toNat := by
      simp only [BitVec.toNat_setWidth]; have := (ks.getD 0 0#32).isLt; lia
    xcut .seek
    · refine ⟨⟨?_, hrL, hwL⟩, by rw [hcx]; exact hks.2.1⟩
      unfold LoopRegs
      exact ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hB ▸ hrB,
        hS ▸ hrS, hsa, hr40, hw40, hlo32, hbp, h, .param q, hbx, hhu, hdh, hI, q, rfl⟩
    · refine SepProp.Satisfies.mono (sepConj_mono_left (scells_intro hks (i := _) (by rw [hcx]; exact Nat.le_refl _))) ?_
      simp only [GoFrame, Cells]
      rw [← h12, ← hS, ← hB]
      xsep hm
    · rw [hcx]; have := hks.2.1; lia

/-- `lvl_zww_all_go` meets its contract for handles below `n`, by induction on `n`, given `lvl_zww_has`'s. -/
theorem go_below {k : Nat} (hk : XInfixAt goCode k) (hhas : hasC.Meets 0 (Kraken.Labels.label! "lvl_zww_has")) :
    ∀ n, (goBelow n).Meets 0 (Kraken.Labels.label! "lvl_zww_all_go")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := go_below hk hhas n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (gcuts (n + 1) x R ra t).runs_label
      (fun | .entry => go_entry hk (n + 1) x R ra t | .loop => go_loop hk n hrec x R ra t
           | .seek => go_seek hk n hhas x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem go_meets_code {k : Nat} (hk : XInfixAt goCode k)
    (hhas : hasC.Meets 0 (Kraken.Labels.label! "lvl_zww_has")) :
    goC.Meets 0 (Kraken.Labels.label! "lvl_zww_all_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact go_below hk hhas (x.u + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.Lvl.Zww
