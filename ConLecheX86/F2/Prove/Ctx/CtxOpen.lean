import ConLecheX86.F2.Prove.Ctx.CtxOpenCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

/-! ## What a turn of the loop leaves -/

section Turn

variable {V : Tables2} {x : OpenArgs V} {q : Nat} {tp : BitVec 64} {ws : List (BitVec 32)}

omit [XHost] in
theorem TabAt.own (hT : CtxTab x.st (padTo x.opened (q + 1)) (padTo x.lows (q + 1)) tp ws) (hq : q + 1 ≤ x.opened.length) (hl : x.lows.length = x.opened.length)
    (h64 : q < 65536) (hf : cwd ws q 1 = q) : TabAt x q ws := by
  have h := hT.pop_own (top' := BitVec.ofNat 64 q) (padTo_length _ _) hf (by rw [BitVec.toNat_ofNat]; omega)
  rw [padTo_pop hq, padTo_pop (by rw [hl]; exact hq)] at h
  exact ⟨_, h⟩

omit [XHost] in
theorem TabAt.link (hT : CtxTab x.st (padTo x.opened (q + 1)) (padTo x.lows (q + 1)) tp ws) (hq : q + 1 ≤ x.opened.length) (hl : x.lows.length = x.opened.length)
    (h64 : q < 65536) (hf : cwd ws q 1 ≠ q) : TabAt x q (ws.set (4 * cwd ws q 1 + 2) (ws.getD (4 * q + 2) 0#32)) := by
  have h := hT.pop_link (top' := BitVec.ofNat 64 q) (padTo_length _ _) hf (by rw [BitVec.toNat_ofNat]; omega)
  rw [padTo_pop hq, padTo_pop (by rw [hl]; exact hq)] at h
  exact ⟨_, h⟩

omit [XHost] in
/-- `cmpl %eax, %ecx`: the place is its own first. -/
theorem own_iff {X : BitVec 64} (hX : X.toNat = q) (h64 : q < 65536) : ws.getD (4 * q + 1) 0#32 = BitVec.setWidth 32 X ↔ cwd ws q 1 = q := by
  have e : (BitVec.setWidth 32 X).toNat = q := by rw [BitVec.toNat_setWidth, hX]; omega
  constructor
  · intro h; unfold cwd; rw [h]; exact e
  · intro h; exact BitVec.eq_of_toNat_eq (h.trans e.symm)

end Turn

section Regions

variable {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData)

set_option maxHeartbeats 1000000 in
include hk in
/-- `ctx_open__off`: the youngest entry is taken off. -/
theorem r_off (p : Nat) (ws : List (BitVec 32)) : (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) (.off p ws) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hax, hdp, hpl, tp, hT⟩ := hpre
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : q < 65536 := by have := hT0.le; omega
  have hlen : (padTo x.opened (q + 1)).length = q + 1 := padTo_length _ _
  have hL := hT.len
  rw [← h14] at hwC
  have hX1 : (s.regs.rax.toBitVec - 1#64).toNat = q := by
    have := s.regs.rax.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hF := hT.own_le (p := q) (by rw [hlen]; omega)
  have hX2 : (BitVec.setWidth 64 (ws.getD (4 * q + 1) 0#32)).toNat = cwd ws q 1 := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ws.getD (4 * q + 1) 0#32).isLt (by decide))
  have a1 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 1) (c := 277872644) hX1 hq (by decide) (by omega)
  have a2 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 2) (c := 277872648) hX1 hq (by decide) (by omega)
  have a3 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 2) (c := 277872648) hX2 (by omega) (by decide) (by omega)
  have r1 := a1.rd hwC
  have r2 := a2.rd hwC
  have w3 := a3.wr hwC
  have b1 : 4 * q + 1 < ws.length := by omega
  have b2 : 4 * q + 2 < ws.length := by omega
  have b3 : 4 * cwd ws q 1 + 2 < ws.length := by omega
  have K := fun (_ : Unit) => And.intro hX1 (And.intro hX2 (And.intro hF (And.intro hlen hax)))
  clear hX1 hX2 hF hlen hax
  simp only [OpenMem, CtxCells]
  rw [← h14, ← h15]
  xstep 3
  refine rd_in (rdC rfl a1 (by xent) b1) fun hrd => ?_
  xrun hk
  ·
    rename_i hw
    refine rd_in (rdC rfl a2 (by xent) b2) fun hrd2 => ?_
    xstep 2
    refine wr_in (wrC (v := ws.getD (4 * q + 2) 0#32) rfl a3 (by xent) b3) fun hwr => ?_
    xrun hk
    all_goals
      have hX1 := (K ()).1
      have hf : cwd ws q 1 ≠ q := fun h => by
        rw [(own_iff (ws := ws) hX1 hq).mpr h] at hw
        simp at hw
    ·
      rename_i hd
      have hne : q ≠ t.regs.rdi.toBitVec.toNat := by
        intro e
        rw [show s.regs.rax.toBitVec - 1#64 = s.regs.rdi.toBitVec from BitVec.eq_of_toNat_eq (hX1.trans (e.trans (by rw [hdi])))] at hd
        simp at hd
      xcut (.off q (ws.set (4 * cwd ws q 1 + 2) (ws.getD (4 * q + 2) 0#32)))
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hX1, by omega, by omega, TabAt.link hT hpl hT0.lowsLen hq hf⟩
      · simp only [OpenMem, CtxCells]
        rw [← h14, ← h15]
        xsep hm
      · show _ + _ < _ + _
        omega
    ·
      rename_i hd
      have he : q = t.regs.rdi.toBitVec.toNat := by rw [← hdi, ← hd]; exact hX1.symm
      xcut (.top (ws.set (4 * cwd ws q 1 + 2) (ws.getD (4 * q + 2) 0#32)) x.sers)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, by omega, by rw [← he]; exact TabAt.link hT hpl hT0.lowsLen hq hf, .start hPT (by omega)⟩
      · simp only [OpenMem, CtxCells]
        rw [← h14, ← h15]
        xsep hm
      · show _ < _ + _
        omega
  all_goals
    have hX1 := (K ()).1
    have hf : cwd ws q 1 = q := (own_iff hX1 hq).mp (by with_reducible assumption)
  ·
    rename_i hd
    have hne : q ≠ t.regs.rdi.toBitVec.toNat := by
      intro e
      rw [show s.regs.rax.toBitVec - 1#64 = s.regs.rdi.toBitVec from BitVec.eq_of_toNat_eq (hX1.trans (e.trans (by rw [hdi])))] at hd
      simp at hd
    xcut (.off q ws)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hX1, by omega, by omega, TabAt.own hT hpl hT0.lowsLen hq hf⟩
    · simp only [OpenMem, CtxCells]
      rw [← h14, ← h15]
      exact hm
    · show _ + _ < _ + _
      omega
  ·
    rename_i hd
    have he : q = t.regs.rdi.toBitVec.toNat := by rw [← hdi, ← hd]; exact hX1.symm
    xcut (.top ws x.sers)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, by omega, by rw [← he]; exact TabAt.own hT hpl hT0.lowsLen hq hf, .start hPT (by omega)⟩
    · simp only [OpenMem, CtxCells]
      rw [← h14, ← h15]
      exact hm
    · show _ < _ + _
      omega

end Regions

end ConLecheX86.F2.Prove.Ctx
