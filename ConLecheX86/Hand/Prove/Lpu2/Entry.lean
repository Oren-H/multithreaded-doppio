import ConLecheX86.Hand.Prove.Lpu2.Out
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Hand.Prove.Lpu (tOff tOff8 tWords uidx uoff RCells)

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code
open ConLecheX86.F2.Store.Given (wpS_rd)

/-- The code of `lpu2_go`, block by block (`codeGo` unfolded to its blocks). -/
private abbrev codeGoB : Program :=
  j0 ++ j1 ++ j2 ++ j3 ++ j4 ++ j5 ++ j6 ++ j7 ++ j8 ++ j9 ++ j10 ++ j11 ++ j12 ++ j13 ++ j14 ++ j15 ++ j16 ++
    j17 ++ j18 ++ j19 ++ j20 ++ j21 ++ j22 ++ j23 ++ j24 ++ j25 ++ j26 ++ j27

/-- A first-table slot whose key word is the handle `h` (at least 2) gives the claim of its mask word for `h`'s
used names. -/
private theorem t_hit_claim {st : Store} {U : Handle → Option (List Handle)} {D : List Handle}
    {ws : List (BitVec 64)} {i : Nat} {r : BitVec 64} {h : Handle} (hinv : LpInvU st U D ws)
    (hi : 2 * i + 1 < ws.length) (hkey : ws.getD (2 * i) 0#64 = r) (hr : r.toNat = h) (h2 : 2 ≤ h) :
    Claim D (U h) (ws.getD (2 * i + 1) 0#64) := by
  have g0 : ws.getD (2 * i) 0#64 = ws[2 * i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * i < ws.length by omega),
      Option.getD_some]
  have g1 : ws.getD (2 * i + 1) 0#64 = ws[2 * i + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [g0] at hkey
  rw [g1]
  have hk0 : ws[2 * i] ≠ 0 := by
    rw [hkey]
    intro h0
    have h2' : 2 ≤ r.toNat := by rw [hr]; exact h2
    rw [h0] at h2'
    exact absurd h2' (by decide)
  have hc := hinv.hit hi hk0
  rw [hkey, hr] at hc
  exact hc

/-- A side slot whose key word is the handle `h` (at least 2) gives the claim of its two mask words for `h`'s used
names. -/
private theorem s_hit_claim {st : Store} {U : Handle → Option (List Handle)} {D D2 : List Handle}
    {ws : List (BitVec 64)} {i : Nat} {r : BitVec 64} {h : Handle} (hinv : LpInv2 st U D D2 ws)
    (hi : 4 * i + 2 < ws.length) (hkey : ws.getD (4 * i) 0#64 = r) (hr : r.toNat = h) (h2 : 2 ≤ h) :
    Claim2 D D2 (U h) (ws.getD (4 * i + 1) 0#64) (ws.getD (4 * i + 2) 0#64) := by
  have g0 : ws.getD (4 * i) 0#64 = ws[4 * i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 * i < ws.length by omega),
      Option.getD_some]
  have g1 : ws.getD (4 * i + 1) 0#64 = ws[4 * i + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 * i + 1 < ws.length by omega),
      Option.getD_some]
  have g2 : ws.getD (4 * i + 2) 0#64 = ws[4 * i + 2] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [g0] at hkey
  rw [g1, g2]
  have hk0 : ws[4 * i] ≠ 0 := by
    rw [hkey]
    intro h0
    have h2' : 2 ≤ r.toNat := by rw [hr]; exact h2
    rw [h0] at h2'
    exact absurd h2' (by decide)
  have hc := hinv.hit hi hk0
  rw [hkey, hr] at hc
  exact hc

variable [XHost]

/-- The side slot's block (`lpu2_go__side`) in the code. -/
theorem at_j1 {k : Nat} (hk : XInfixAt codeGo k) : XInfixAt j1 (k + List.length j0) := by
  unfold codeGo at hk
  iterate 26 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk rfl

set_option maxHeartbeats 4000000 in
/-- The region of `lpu2_go:`. -/
theorem r_entry {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) .entry := by
  have hk : XInfixAt codeGoB k := hk
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs0 := hargsT
  have hacc0 := haccT
  obtain ⟨h14, h15, hbx, hdi, hwf, har, ⟨v, hv, hkd⟩, hlp, hspec, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo,
    hRb⟩ := hargs0
  obtain ⟨hrB, hrL, hrR, hrT, hwD2, hwS, hsa⟩ := hacc0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hregs]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hdi
  obtain ⟨hl1, hl2, hl3, hl4⟩ := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hh : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [hdis]; simp only [Handle] at *; omega
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  have hu1 := uslot_lt s.regs.rdi.toBitVec
  have hJ16 : (16 * uslot s.regs.rdi.toBitVec) % 16 = 0 := by omega
  have hJl : 16 * uslot s.regs.rdi.toBitVec / 8 + 1 < x.ws.length := by rw [hwl]; unfold tWords; omega
  have hTr : RdOK ((x.R + tOff) + BitVec.ofNat 64 (16 * uslot s.regs.rdi.toBitVec)) 16 :=
    RdOK.within hrT (by
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold tWords; omega)
  have hKr : RdOK (x.R + uoff s.regs.rdi.toBitVec + tOff) 8 := by
    rw [uslot_key]
    exact hTr.within (by rw [BitVec.sub_self]; decide)
  have hMr : RdOK (x.R + uoff s.regs.rdi.toBitVec + tOff8) 8 := by
    rw [uslot_mask]
    exact hTr.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  have hslot : s.regs.rbx.toBitVec + uidx s.regs.rdi.toBitVec * 8#64 = x.R + uoff s.regs.rdi.toBitVec := by
    rw [hbxs]; rfl
  have hu2 := sslot_lt s.regs.rdi.toBitVec
  have hJ32 : (32 * sslot s.regs.rdi.toBitVec) % 32 = 0 := by omega
  have hJs : 32 * sslot s.regs.rdi.toBitVec / 8 + 2 < x.ws2.length := by rw [hwl2]; unfold sWords; omega
  have hSr : RdOK ((x.R + sOff) + BitVec.ofNat 64 (32 * sslot s.regs.rdi.toBitVec)) 24 :=
    RdOK.within_wr hwS (by
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold sWords; omega)
  have hK2r : RdOK (x.R + sidx2 s.regs.rdi.toBitVec * 8#64 + sOff) 8 := by
    rw [sslot_key]
    exact hSr.within (by rw [BitVec.sub_self]; decide)
  have hM1r : RdOK (x.R + sidx2 s.regs.rdi.toBitVec * 8#64 + sOff8) 8 := by
    rw [sslot_m1]
    exact hSr.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  have hM2r : RdOK (x.R + sidx2 s.regs.rdi.toBitVec * 8#64 + sOff16) 8 := by
    rw [sslot_m2]
    exact hSr.within (by rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]; decide)
  have hslot2 : s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 =
      x.R + sidx2 s.regs.rdi.toBitVec * 8#64 := by
    rw [hbxs]
  rw [show lpu2C.pre x t.noMem = U2Cells x x.D2 x.dw2 x.ws2 t.regs.rsp.toBitVec from rfl]
  simp only [U2Cells, RCells, R2Cells]
  rw [← h14s, ← h15s, ← hsp]
  rw [ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← uslot_mask, ← uslot_key]
  rw [slot_split3 (x.R + sOff) x.ws2 hJ32 hJs, ← sslot_m2, ← sslot_m1, ← sslot_key]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  generalize hC : x.R + uoff s.regs.rdi.toBitVec = C at hslot hKr hMr ⊢
  generalize hC2 : x.R + sidx2 s.regs.rdi.toBitVec * 8#64 = C2 at hslot2 hK2r hM1r hM2r ⊢
  obtain ⟨hsb, hsbp, hs12, hs13, hs14, hs15⟩ := id hsaved
  xstep 6
  · xend
    exact u2_exh hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  rw [idx_eq]
  rw [← hslot] at hKr hMr ⊢
  xrun hk stops ["lpu2_go__side"]
  rotate_left 2
  · have hkey : x.ws.getD (16 * uslot s.regs.rdi.toBitVec / 8) 0#64 = s.regs.rdi.toBitVec := by assumption
    have hmsb0 : (x.ws.getD (16 * uslot s.regs.rdi.toBitVec / 8 + 1) 0#64).msb = false := by assumption
    have hmsb : (x.ws.getD (16 * uslot s.regs.rdi.toBitVec / 8 + 1) 0#64).getMsbD 0 = false := hmsb0
    xend
    refine u2_ret0 (D2 := x.D2) (dw2 := x.dw2) (ws2 := x.ws2)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_refl _, hdict2, hwl2, hinv2, ?_⟩ ?_
    · show Claim2 x.D x.D2 (x.U x.h) (x.ws.getD (16 * uslot s.regs.rdi.toBitVec / 8 + 1) 0#64) 0#64
      rw [show 16 * uslot s.regs.rdi.toBitVec / 8 = 2 * uslot s.regs.rdi.toBitVec by omega] at hkey hmsb ⊢
      exact Claim2.of_claim (t_hit_claim hinv (by rw [hwl]; exact uslot_words _) hkey hdis hl1) hmsb
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [U2Cells, RCells, R2Cells]
      rw [← h14s, ← h15s, ← hsp, memRegion_zero,
        ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← uslot_mask, ← uslot_key, hC,
        ← hslot, slot_split3 (x.R + sOff) x.ws2 hJ32 hJs, ← sslot_m2, ← sslot_m1, ← sslot_key, hC2]
      xent
  · refine X86WP.Loop.exit_goto_at (at_j1 hk) (X86WP.Loop.label_head (at_j1 hk) rfl) rfl ?_
    xstep 4
    rw [sidx2_eq]
    rw [← hslot2] at hK2r hM1r hM2r ⊢
    xnorm
    have b1 : RdOK (s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971520#64) 8 := hK2r
    refine wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971520#64)
      (v := x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8) 0#64) (by xent)) (fun g1 => ?_)
    xstep 2
    rotate_left 1
    have b2 : RdOK (s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971528#64) 8 := hM1r
    refine wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971528#64)
      (v := x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 1) 0#64) (by xent)) (fun g2 => ?_)
    xstep 1
    have b3 : RdOK (s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971536#64) 8 := hM2r
    refine wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971536#64)
      (v := x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 2) 0#64) (by xent)) (fun g3 => ?_)
    xrun hk
    rotate_right 1
    · xcut (.miss v)
      · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hkept, ?_⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv, ?_, ?_⟩
        · xnormt; exact hsp
        · xnormt; exact hsb
        · xnormt; exact hsbp
        · xnormt; exact hs12
        · xnormt; exact hs13
        · xnormt; exact hs14
        · xnormt; exact hs15
        · xnormt; exact hdf
        · xnormt; exact hdiT
        · show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
          rw [hdis]
        · show sidx2 s.regs.rdi.toBitVec = _
          rw [hdiT]
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [Mem0, U2Cells, RCells, R2Cells]
        rw [← h14s, ← h15s, ← hsp, memRegion_zero,
          ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← uslot_mask, ← uslot_key, hC,
          ← hslot, slot_split3 (x.R + sOff) x.ws2 hJ32 hJs, ← sslot_m2, ← sslot_m1, ← sslot_key, hC2, ← hslot2]
        xent
      all_goals decide
    · have hkey2 : x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8) 0#64 = s.regs.rdi.toBitVec := by assumption
      xend
      refine u2_ret0 (D2 := x.D2) (dw2 := x.dw2) (ws2 := x.ws2)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨List.prefix_refl _, hdict2, hwl2, hinv2, ?_⟩ ?_
      · show Claim2 x.D x.D2 (x.U x.h) (x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 1) 0#64)
          (x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 2) 0#64)
        rw [show 32 * sslot s.regs.rdi.toBitVec / 8 = 4 * sslot s.regs.rdi.toBitVec by omega] at hkey2 ⊢
        exact s_hit_claim hinv2 (by rw [hwl2]; exact sslot_words _) hkey2 hdis hl1
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [U2Cells, RCells, R2Cells]
        rw [← h14s, ← h15s, ← hsp, memRegion_zero,
          ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← uslot_mask, ← uslot_key, hC,
          ← hslot, slot_split3 (x.R + sOff) x.ws2 hJ32 hJs, ← sslot_m2, ← sslot_m1, ← sslot_key, hC2, ← hslot2]
        xent
  · refine X86WP.Loop.exit_goto_at (at_j1 hk) (X86WP.Loop.label_head (at_j1 hk) rfl) rfl ?_
    xstep 4
    rw [sidx2_eq]
    rw [← hslot2] at hK2r hM1r hM2r ⊢
    xnorm
    have b1 : RdOK (s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971520#64) 8 := hK2r
    refine wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971520#64)
      (v := x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8) 0#64) (by xent)) (fun g1 => ?_)
    xstep 2
    rotate_left 1
    have b2 : RdOK (s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971528#64) 8 := hM1r
    refine wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971528#64)
      (v := x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 1) 0#64) (by xent)) (fun g2 => ?_)
    xstep 1
    have b3 : RdOK (s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971536#64) 8 := hM2r
    refine wpS_rd (X86WP.Heap.MemRd.of_pts64 (a := s.regs.rbx.toBitVec + sidx2 s.regs.rdi.toBitVec * 8#64 + 20971536#64)
      (v := x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 2) 0#64) (by xent)) (fun g3 => ?_)
    xrun hk
    rotate_right 1
    · xcut (.miss v)
      · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hkept, ?_⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv, ?_, ?_⟩
        · xnormt; exact hsp
        · xnormt; exact hsb
        · xnormt; exact hsbp
        · xnormt; exact hs12
        · xnormt; exact hs13
        · xnormt; exact hs14
        · xnormt; exact hs15
        · xnormt; exact hdf
        · xnormt; exact hdiT
        · show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
          rw [hdis]
        · show sidx2 s.regs.rdi.toBitVec = _
          rw [hdiT]
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [Mem0, U2Cells, RCells, R2Cells]
        rw [← h14s, ← h15s, ← hsp, memRegion_zero,
          ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← uslot_mask, ← uslot_key, hC,
          ← hslot, slot_split3 (x.R + sOff) x.ws2 hJ32 hJs, ← sslot_m2, ← sslot_m1, ← sslot_key, hC2, ← hslot2]
        xent
      all_goals decide
    · have hkey2 : x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8) 0#64 = s.regs.rdi.toBitVec := by assumption
      xend
      refine u2_ret0 (D2 := x.D2) (dw2 := x.dw2) (ws2 := x.ws2)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨List.prefix_refl _, hdict2, hwl2, hinv2, ?_⟩ ?_
      · show Claim2 x.D x.D2 (x.U x.h) (x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 1) 0#64)
          (x.ws2.getD (32 * sslot s.regs.rdi.toBitVec / 8 + 2) 0#64)
        rw [show 32 * sslot s.regs.rdi.toBitVec / 8 = 4 * sslot s.regs.rdi.toBitVec by omega] at hkey2 ⊢
        exact s_hit_claim hinv2 (by rw [hwl2]; exact sslot_words _) hkey2 hdis hl1
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [U2Cells, RCells, R2Cells]
        rw [← h14s, ← h15s, ← hsp, memRegion_zero,
          ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← uslot_mask, ← uslot_key, hC,
          ← hslot, slot_split3 (x.R + sOff) x.ws2 hJ32 hJs, ← sslot_m2, ← sslot_m1, ← sslot_key, hC2, ← hslot2]
        xent

end ConLecheX86.Hand.Prove.Lpu2
