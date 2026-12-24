import ConLecheX86.Hand.Prove.Lpu.Out
import ConLecheX86.F2.Prove.F9.LpMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- The code of the three entries, block by block (`codeL` unfolded to its blocks). -/
private abbrev codeLB : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k9c ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16 ++
    k22 ++ k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21a ++ k21

/-- A slot whose key word is the handle `h` (at least 2) gives the claim of its mask word for `h`'s used names. -/
private theorem t_hit_claim {st : Store} {U : Handle → Option (List Handle)} {D : List Handle} {ws : List (BitVec 64)}
    {i : Nat} {r : BitVec 64} {h : Handle} (hinv : LpInvU st U D ws) (hi : 2 * i + 1 < ws.length)
    (hkey : ws.getD (2 * i) 0#64 = r) (hr : r.toNat = h) (h2 : 2 ≤ h) :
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

variable [XHost]

/-- The region of `lpu_go:`. -/
theorem r_entry {k : Nat} (hk : XInfixAt codeL k) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) .entry := by
  have hk : XInfixAt codeLB k := hk
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs0 := hargsT
  have hacc0 := haccT
  obtain ⟨h14, h15, hbx, hdi, hwf, har, ⟨v, hv, hkd⟩, hspec, hinv, hdict, hwl, hlo, hRb⟩ := hargs0
  obtain ⟨hrB, hrL, hwR, hwT, hsa⟩ := hacc0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hdi
  obtain ⟨hl1, hl2, hl3, hl4⟩ := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hlpI : (x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) ↔ x.st.hasLP x.h = false := by
    rw [hdis]; exact ConLecheX86.F2.Prove.F9.Lp.rd_lp2 har hv
  have hlpB : (x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false → x.st.hasLP x.h = true := by
    intro hb
    cases hc : x.st.hasLP x.h
    · exact absurd (hlpI.2 hc) (by simpa using hb)
    · rfl
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  rw [show lpuC.pre x t.noMem = UCells x x.D x.dw x.ws t.regs.rsp.toBitVec from rfl]
  simp only [UCells, RCells]
  rw [← h14s, ← h15s, ← hsp]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  have hh : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [hdis]; simp only [Handle] at *; omega
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  xrun hk
  · xend
    exact u_exh hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  · xcut .t
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hlpB ‹_›, ?_⟩
      show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
      rw [hdis]
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [Mem0, UCells, RCells]
      rw [← h14s, ← h15s, ← hsp, memRegion_zero]
      xent
  · xend
    refine u_ret0 (D := x.D) (dw := x.dw) (ws := x.ws) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      hsaved hkept ⟨List.prefix_refl _, hdict, hwl, hinv, ?_⟩ ?_
    · show Claim x.D (x.U x.h) 0#64
      rw [UsedSpec.cut hspec hv hkd (hlpI.1 ‹_›)]
      exact Claim.nil x.D
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [UCells, RCells]
      rw [← h14s, ← h15s, ← hsp, memRegion_zero]
      xent

/-- The region of `lpu_go_set:`. -/
theorem r_eset {k : Nat} (hk : XInfixAt codeL k) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) .eset := by
  have hk : XInfixAt codeLB k := hk
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT, hlpT⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs0 := hargsT
  have hacc0 := haccT
  obtain ⟨h14, h15, hbx, hdi, hwf, har, ⟨v, hv, hkd⟩, hspec, hinv, hdict, hwl, hlo, hRb⟩ := hargs0
  obtain ⟨hrB, hrL, hwR, hwT, hsa⟩ := hacc0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hdi
  obtain ⟨hl1, hl2, hl3, hl4⟩ := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  rw [show lpuC.pre x t.noMem = UCells x x.D x.dw x.ws t.regs.rsp.toBitVec from rfl]
  simp only [UCells, RCells]
  rw [← h14s, ← h15s, ← hsp]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  have hh : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [hdis]; simp only [Handle] at *; omega
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  xrun hk
  · xend
    exact u_exh hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  · xcut .t
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hlpT, ?_⟩
      show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
      rw [hdis]
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [Mem0, UCells, RCells]
      rw [← h14s, ← h15s, ← hsp, memRegion_zero]
      xent

/-- The region of `lpu_go_m:`. -/
theorem r_em {k : Nat} (hk : XInfixAt codeL k) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) .em := by
  have hk : XInfixAt codeLB k := hk
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT, hlpT, hrcx⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs0 := hargsT
  have hacc0 := haccT
  obtain ⟨h14, h15, hbx, hdi, hwf, har, ⟨v, hv, hkd⟩, hspec, hinv, hdict, hwl, hlo, hRb⟩ := hargs0
  obtain ⟨hrB, hrL, hwR, hwT, hsa⟩ := hacc0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hdi
  obtain ⟨hl1, hl2, hl3, hl4⟩ := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  rw [show lpuC.pre x t.noMem = UCells x x.D x.dw x.ws t.regs.rsp.toBitVec from rfl]
  simp only [UCells, RCells]
  rw [← h14s, ← h15s, ← hsp]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  have hh : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [hdis]; simp only [Handle] at *; omega
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  xrun hk
  · xend
    exact u_exh hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  · xcut (.miss v)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv, hlpT, ?_, ?_⟩
      · show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
        rw [hdis]
      · rw [hregs, hrcx]
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [Mem0, UCells, RCells]
      rw [← h14s, ← h15s, ← hsp, memRegion_zero]
      xent

/-- The region of `lpu_go__t:`. -/
theorem r_t {k : Nat} (hk : XInfixAt codeL k) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) .t := by
  have hk : XInfixAt codeLB k := hk
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hlpT, hrax⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v, hv, hkd⟩, hspec, hinv, hdict, hwl, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  obtain ⟨hl1, hl2, hl3, hl4⟩ := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hu := uslot_words s.regs.rdi.toBitVec
  have hJ16 : (16 * uslot s.regs.rdi.toBitVec) % 16 = 0 := by omega
  have hJl : 16 * uslot s.regs.rdi.toBitVec / 8 + 1 < x.ws.length := by rw [hwl]; omega
  have hTr : RdOK ((x.R + tOff) + BitVec.ofNat 64 (16 * uslot s.regs.rdi.toBitVec)) 16 :=
    RdOK.within_wr hwT (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hKr : RdOK (slotA x s.regs.rdi.toBitVec + tOff) 8 := by
    rw [slot_key]
    exact hTr.within (by rw [BitVec.sub_self]; decide)
  have hMr : RdOK (slotA x s.regs.rdi.toBitVec + tOff8) 8 := by
    rw [slot_mask]
    exact hTr.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  have hslot : s.regs.rbx.toBitVec + uidx s.regs.rdi.toBitVec * 8#64 = slotA x s.regs.rdi.toBitVec := by
    rw [hbxs]; rfl
  simp only [Mem0, UCells, RCells]
  rw [← h14s, ← h15s, ← hsp, memRegion_zero]
  rw [ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← slot_mask, ← slot_key]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  generalize hC : slotA x s.regs.rdi.toBitVec = C at hslot hKr hMr ⊢
  xrun hk
  rw [idx_eq]
  rw [← hslot] at hKr hMr ⊢
  obtain ⟨hsb, hsbp, hs12, hs13, hs14, hs15⟩ := id hsaved
  xrun hk
  · refine X86WP.Loop.exit_cut (C := ucuts x R ra t) (.miss v) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
    · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hkept, ?_⟩, hent, hv, hlpT, ?_, ?_⟩
      · xnormt; exact hsp
      · xnormt; exact hsb
      · xnormt; exact hsbp
      · xnormt; exact hs12
      · xnormt; exact hs13
      · xnormt; exact hs14
      · xnormt; exact hs15
      · xnormt; exact hdf
      · xnormt; exact hdiT
      · xnormt; exact hrax
      · xnormt; rw [hdiT]
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [Mem0, UCells, RCells]
      rw [← h14s, ← h15s, ← hsp, memRegion_zero,
        ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← slot_mask, ← slot_key, hC, ← hslot]
      xent
    · show 2 ^ 34 < 2 ^ 35
      decide
  · have hkey : x.ws.getD (16 * uslot s.regs.rdi.toBitVec / 8) 0#64 = s.regs.rdi.toBitVec := by assumption
    xend
    refine u_ret0 (D := x.D) (dw := x.dw) (ws := x.ws) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      hsaved hkept ⟨List.prefix_refl _, hdict, hwl, hinv, ?_⟩ ?_
    · show Claim x.D (x.U x.h) (x.ws.getD (16 * uslot s.regs.rdi.toBitVec / 8 + 1) 0#64)
      rw [show 16 * uslot s.regs.rdi.toBitVec / 8 = 2 * uslot s.regs.rdi.toBitVec by omega] at hkey ⊢
      exact t_hit_claim hinv (by rw [hwl]; exact uslot_words _) hkey hdis hl1
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [UCells, RCells]
      rw [← h14s, ← h15s, ← hsp, memRegion_zero,
        ConLecheX86.F2.Prove.F9.Lp.slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← slot_mask, ← slot_key, hC, ← hslot]
      xent

end ConLecheX86.Hand.Prove.Lpu
