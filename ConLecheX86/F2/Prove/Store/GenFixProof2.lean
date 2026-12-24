import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.AppKeepGen
import ConLecheX86.F2.Prove.Store.GenFixCode2
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.FixLemmas2
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Store.GenFixCuts2
import ConLecheX86.F2.Prove.Store.GenFixCode2Text
import ConLecheX86.F2.Prove.Store.FixMissRun2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenFix
open_if_ns ConLecheX86.Prove.Store.GenFix ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_gen_fix__probe`: the slot at step `d` is loaded and its low half compared with the hash. -/
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  xrun hk
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    rw [hr10] at hlo
    have hh := low_eq hlo
    rw [hi] at hh
    xcut (.tag d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, hh⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slots.getD (x.slotAt d) 0#64
      rw [hi]
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    rw [hr10] at hlne
    have hl := low_ne hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, ?_⟩
      · show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 ↔ x.g.slots.getD (x.slotAt d) 0#64 = 0#64
        rw [hi]
      · intro hs
        exact hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inl hl)
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_gen_fix__look`: the slot at step `d` is loaded and its low half compared with the hash. -/
theorem r_look {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.look d) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  xrun hk
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    rw [hr10] at hlne
    have hl := low_ne hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, ?_⟩
      · show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 ↔ x.g.slots.getD (x.slotAt d) 0#64 = 0#64
        rw [hi]
      · intro hs
        exact hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inl hl)
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    rw [hr10] at hlo
    have hh := low_eq hlo
    rw [hi] at hh
    xcut (.tag d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, hh⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slots.getD (x.slotAt d) 0#64
      rw [hi]
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_gen_fix__chk`: an empty slot goes to the miss; past an occupied slot (another node) the search goes on. -/
theorem r_chk {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.chk d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hz11, hocc⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  xrun hk
  ·
    have h0 : s.regs.r11.toBitVec = 0#64 := by assumption
    xcut (.miss d)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        hz11.mp h0⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 0 < 4 * (x.g.seqLen - d) + 1
      omega
  ·
    have hn0 : (s.regs.r11.toBitVec == 0#64) = false := by assumption
    have hs : x.g.slot (x.slotAt d) ≠ 0#64 := fun h => by rw [hz11.mpr h] at hn0; exact absurd hn0 (by decide)
    xcut (.next d)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        hs, hocc hs⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 4 * (x.g.seqLen - d) < 4 * (x.g.seqLen - d) + 1
      omega

set_option maxHeartbeats 4000000 in
/-- `st_gen_fix__next`: the count goes up; the next slot is one further, or, where 8 slots of a home are used, the key's next
home. -/
theorem r_next {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩, hs, hne⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hu16 : x.v.units < 16 := by
    have h1 := gen_units2 (show inGen x.v = true by simp [inGen, hfx])
    have h2 := genFixed_words hfx
    omega
  have hprev1 : ∀ e, e < d + 1 → x.g.slot (x.slotAt e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (x.slotAt e)) ≠ some x.v := by
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | rfl
    · exact hprev e h
    · exact ⟨hs, hne⟩
  have hd1 : d + 1 < x.g.seqLen := hg.next_lt (fun e he => (hprev1 e he).1)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hc : BitVec.setWidth 32 s.regs.r8.toBitVec = up x.v.units d := by
    rw [hr8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := (up x.v.units d).isLt; omega
  have hsh : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
      (BitVec.ofNat 64 (61 - x.g.lg)))))).toNat &&& 63 = 61 - x.g.lg := shamt8 hg.lg_pos hg.lg_le
  have hU := up_last (u := x.v.units) hu16 (n := d)
  have hC := up_carry (u := x.v.units) hu16 d
  xstep
  ·
    rename_i hcar
    rw [hc] at hcar ⊢
    have h16 : (d + 1) % 8 = 0 := hC.mp (by have := of_decide_eq_true hcar; omega)
    have hU' := hU h16
    clear hcar hc hU hC
    xrun hk stops ["st_gen_fix__look"]
    ·
      have hlt : (up x.v.units d + 536870912#32).ult 1040#32 = true := by with_reducible assumption
      have hn : d + 1 < 528 := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt
        refine Nat.lt_of_not_le fun h => absurd (hU'.mpr h) (Nat.not_le.mpr hlt)
      have hX := hg.far_step (v := x.v) (n := d) (w := foldW (foldW (BitVec.ofNat 64 (Hand.Prove.Store.HotSeq.placeOf (d + 1))) (genW3 x.v)) (genW1 x.v))
        (fold_fix (gen_genFixed_genVar hfx) _).symm h16 hn
      rw [up_far1 hu16 h16 hn, up_seed hu16 h16, foldW_reg, foldW_reg, hrdx, hrsi, hsh]
      rw [BitVec.mul_comm, show HC = 11400714819323198485#64 from rfl] at hX
      obtain ⟨w, hw⟩ : ∃ w, foldW (foldW (BitVec.ofNat 64 (Hand.Prove.Store.HotSeq.placeOf (d + 1))) (genW3 x.v)) (genW1 x.v) *
          11400714819323198485#64 = w := ⟨_, rfl⟩
      rw [hw] at hX ⊢
      obtain ⟨X, hXe⟩ : ∃ X, (w >>> (61 - x.g.lg)) &&& 18446744073709551608#64 = X := ⟨_, rfl⟩
      rw [hXe] at hX ⊢
      clear hw hXe
      xcut (.look (d + 1))
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
          ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, rfl, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hX, hd1, hprev1⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · show 4 * (x.g.seqLen - (d + 1)) + 3 < 4 * (x.g.seqLen - d)
        omega
    ·
      have hge : (up x.v.units d + 536870912#32).ult 1040#32 = false := by with_reducible assumption
      have hn : 528 ≤ d + 1 := hU'.mp (by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hge
        exact Nat.le_of_not_lt hge)
      rw [up_stay hu16 h16 hn]
      xcut (.look (d + 1))
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
          ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, rfl, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10,
          hg.on_step hrax (Or.inr hn), hd1, hprev1⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · show 4 * (x.g.seqLen - (d + 1)) + 3 < 4 * (x.g.seqLen - d)
        omega
  ·
    rename_i hcar
    rw [hc] at hcar ⊢
    have h16 : (d + 1) % 8 ≠ 0 := fun h => absurd (hC.mpr h) (by have := of_decide_eq_false hcar; omega)
    clear hcar hc hU hC
    xrun hk stops ["st_gen_fix__look"]
    rw [up_on hu16 h16]
    xcut (.look (d + 1))
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, rfl, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10,
        hg.on_step hrax (Or.inl h16), hd1, hprev1⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 4 * (x.g.seqLen - (d + 1)) + 3 < 4 * (x.g.seqLen - d)
      omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_gen_fix__tag`: the tag byte, word 1 and (a key word 3) word 3 of the node at the slot's handle against the
call's; a hit returns the handle, a mismatch goes to `st_gen_fix__chk` with `r11` the handle. -/
theorem r_tag {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.tag d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hr11, hh⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hb := fixBounds_of_kids hok.wf hkids hfit hfx
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  have hhd : (s.regs.r11.toBitVec >>> 32).toNat = x.g.hdl (x.slotAt d) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr11]; rfl
  have hz32 := hdl_zero_iff hok hg hwl hr11
  have hlenu : x.img.us.length = x.st.cap := hok.arena.len
  have htopc := hok.wf2.top_le
  have hcap32 := hok.wf2.cap_le
  have htop2 := hok.wf2.top_two
  by_cases hs : x.g.slot (x.slotAt d) = 0#64
  ·
    have hh0 : x.g.hdl (x.slotAt d) = 0 := by
      show (x.g.slot (x.slotAt d)).toNat / 2 ^ 32 = 0
      rw [hs]; rfl
    have hW1 : (s.regs.r11.toBitVec >>> 32).toNat < x.img.us.length := by
      rw [hhd, hh0]; omega
    have hW32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by rw [hhd, hh0]; decide
    have hu0 : x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32 = 0#32 := by
      rw [hhd, hh0]; exact hok.arena.unit0
    have htn : (BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
        BitVec.setWidth 8 s.regs.rdi.toBitVec) = false :=
      tag_unit_zero_ne hu0 hhdr.fld_tag_ne_zero
    have ra0 := FixRun.rd_unit0 (n := 1) (idx := s.regs.r11.toBitVec >>> 32) hB (by omega)
    refine FixRun.wpS_rdU (FixRun.rd_tagU (idx := s.regs.r11.toBitVec >>> 32) (by xent) hW1) (fun rd0 => ?_)
    xstep 4
    rotate_left
    · rename_i he
      exact absurd (htn.symm.trans (beq_iff_eq.mpr he)) (by decide)
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        hz32, fun h => absurd hs h⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    obtain ⟨v', hv', hin', hh1, hhl, hhw, hlow⟩ := hg.occupied hok.wf hwl hs
    obtain ⟨ent', hent', hev'⟩ := node?_eq_some hv'
    have hspan := hok.wf2.span _ ent' hent'
    have hsm : v'.small = false := inGen_not_small2 hin'
    have hu4 : 4 ≤ v'.units := by
      have := gen_two_le_words v'; unfold Node.units; rw [hsm]; simp only [Bool.false_eq_true, ite_false]; omega
    rw [hev'] at hspan
    obtain ⟨-, hspan⟩ := hspan
    simp only [Handle] at hspan
    have hW4 : (s.regs.r11.toBitVec >>> 32).toNat + 4 ≤ x.img.us.length := by
      rw [hhd]; omega
    have hW32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by
      rw [hhd]; exact hhl
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r11.toBitVec >>> 32))).toNat =
        x.g.hdl (x.slotAt d) := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hhd]; omega
    have hlt : x.g.hdl (x.slotAt d) < x.img.top := by rw [hok.top]; omega
    have ra0 := FixRun.rd_unit0 (n := 1) (idx := s.regs.r11.toBitVec >>> 32) hB (by omega)
    have ra1 : RdOK (s.regs.r15.toBitVec + s.regs.r11.toBitVec >>> 32 * 4#64 + 8#64) 8 :=
      FixRun.rd_unit (n := 8) (c := 8) hB (by omega) (by decide)
    refine FixRun.wpS_rdU (FixRun.rd_tagU (idx := s.regs.r11.toBitVec >>> 32) (by xent) (by omega)) (fun rd0 => ?_)
    refine FixRun.wpS_rdU (FixRun.rd_w1U (idx := s.regs.r11.toBitVec >>> 32) (by xent) (by omega)) (fun rd1 => ?_)
    xstep 8
    ·
      have htne : (BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
          BitVec.setWidth 8 s.regs.rdi.toBitVec) = false := by assumption
      rw [hhd] at htne
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v := by
        refine hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inl fun he => ?_))
        rw [fld_hdrAt_tag, ← hhdr.tag] at he
        exact tag_unit_ne htne he
      xcut (.chk d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
          ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
          hz32, fun _ => hne⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · omega
    ·
      have hw1ne : (u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) ==
          s.regs.rsi.toBitVec) = false := by assumption
      rw [hhd, hrsi] at hw1ne
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v := by
        refine hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inr (Or.inl fun he => ?_)))
        rw [he] at hw1ne; simp at hw1ne
      xcut (.chk d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
          ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
          hz32, fun _ => hne⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · omega
    ·
      xrun hk
      have htE : BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
          BitVec.setWidth 8 s.regs.rdi.toBitVec := by assumption
      have hw1E : u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) = s.regs.rsi.toBitVec := by assumption
      have hr9z : s.regs.r9.toBitVec = 0#64 := by assumption
      rw [hhd] at htE hw1E
      rw [hrsi] at hw1E
      have hk3f := nokey3_of_r9 hr9 hr9z
      have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us (x.g.hdl (x.slotAt d))) 0 8 = tagOf x.v :=
        ((fld_hdrAt_tag _ _).trans (tag_unit_eq htE)).trans hhdr.tag
      have hv := hg.hit_fix2 hok.wf hok.arena hp hfx hb hwl hs hh htag hw1E
        (fun hk => by rw [hk3f] at hk; cases hk)
      xend
      refine fix_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_, AppKeep.refl _⟩ ?_
      · rw [hval]; exact intern2_hit hok.wf hv
      · intro w _ hle
        rw [hval] at hle
        exact absurd hle (Nat.not_le.mpr hlt)
      · intro hgt
        rw [hval] at hgt
        exact absurd hgt (Nat.lt_asymm hlt)
      · show m ⊨ _
        rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
    ·
      have htE : BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
          BitVec.setWidth 8 s.regs.rdi.toBitVec := by assumption
      have hw1E : u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) = s.regs.rsi.toBitVec := by assumption
      have hr9n : (s.regs.r9.toBitVec == 0#64) = false := by assumption
      rw [hhd] at htE hw1E
      rw [hrsi] at hw1E
      have hk3 := key3_of_r9 hr9 hr9n
      have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us (x.g.hdl (x.slotAt d))) 0 8 = tagOf x.v :=
        ((fld_hdrAt_tag _ _).trans (tag_unit_eq htE)).trans hhdr.tag
      have h4 : v'.words = 4 := words4_of_tag hk3 ((tag_of_live2 hok.arena hv').symm.trans htag)
      have hu8 : v'.units = 8 := by unfold Node.units; rw [hsm, h4]; rfl
      have hW8 : (s.regs.r11.toBitVec >>> 32).toNat + 8 ≤ x.img.us.length := by
        rw [hhd]; omega
      have ra3 : RdOK (s.regs.r15.toBitVec + s.regs.r11.toBitVec >>> 32 * 4#64 + 24#64) 8 :=
        FixRun.rd_unit (n := 8) (c := 24) hB (by omega) (by decide)
      refine FixRun.wpS_rdU (FixRun.rd_w3U (idx := s.regs.r11.toBitVec >>> 32) (by xent) (by omega)) (fun rd3 => ?_)
      xrun hk
      ·
        have he3 : (u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 6) ==
            s.regs.rdx.toBitVec) = false := by assumption
        rw [hhd, hrdx] at he3
        have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v :=
          hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inr (Or.inr ⟨hk3, by
            intro he; rw [he] at he3; simp at he3⟩)))
        xcut (.chk d)
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
            ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
            hz32, fun _ => hne⟩
        · rw [hsp, h14, h15, hrcx] at hm
          simp only [StoreCells2, HotCells, GenCells]
          xsep hm
        · omega
      ·
        have he3 : u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 6) = s.regs.rdx.toBitVec := by
          assumption
        rw [hhd, hrdx] at he3
        have hv := hg.hit_fix2 hok.wf hok.arena hp hfx hb hwl hs hh htag hw1E (fun _ => he3)
        xend
        refine fix_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
          ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_, AppKeep.refl _⟩ ?_
        · rw [hval]; exact intern2_hit hok.wf hv
        · intro w _ hle
          rw [hval] at hle
          exact absurd hle (Nat.not_le.mpr hlt)
        · intro hgt
          rw [hval] at hgt
          exact absurd hgt (Nat.lt_asymm hlt)
        · show m ⊨ _
          rw [hsp, h14, h15, hrcx] at hm
          simp only [StoreCells2, HotCells, GenCells]
          xsep hm

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hz⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  have hin : inGen x.v = true := by simp [inGen, hfx]
  have hun : x.v.units = 2 * x.v.words := gen_units2 hin
  have hwd := genFixed_words hfx
  have hu6 : 6 ≤ x.v.units := by omega
  have hu8 : x.v.units ≤ 8 := by omega
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; omega
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  have h8x : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 15#32) = BitVec.ofNat 64 x.v.units := by
    have h8e : BitVec.setWidth 32 s.regs.r8.toBitVec = up x.v.units d := by
      rw [hr8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := (up x.v.units d).isLt; omega
    rw [h8e, up_units (units_lt hfx)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  replace hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 15#32)).toNat = x.v.units := by
    rw [h8x, BitVec.toNat_ofNat]; omega
  clear h8x
  xstep 10
  ·
    xend; exact fix_exh hsp h14 h15 hdf hkept hm
  ·
    xend; exact fix_exh hsp h14 h15 hdf hkept hm
  · have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    have hroom := ‹(BitVec.ofNat 64 x.img.limit).ult _ = false›
    have hroomU : x.img.top + x.img.top % 2 + x.v.units ≤ x.img.us.length := by
      have h := GenChunkMk.ult_false hroom
      simp only [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, hr8] at h
      omega
    have htl : x.img.top < x.img.us.length := by omega
    have hplace := GenChunkMk.place_code (top := x.img.top) (by omega)
    have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
    have hPl : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_ofNat]; omega
    refine FixRun.wpS_fixPut (us := x.img.us) (ss := x.g.slots) (pb := BitVec.ofNat 64 (x.img.top + x.img.top % 2))
      (j := x.slotAt d) (F := ?FF) (by xent) (hP.2.unit (i := BitVec.ofNat 64 x.img.top) rfl (by rw [hT]; exact hok.floor) (by rw [hT]; omega) hcap)
      (by rw [hlen]; exact hG') hS hplace hcap (by rw [hT]; exact htl)
      (by rw [hPl]; omega) hrax (by rw [hlen]; exact hwl) ?_
    intro st
    have hsm : x.v.small = false := inGen_not_small2 hin
    have hplS : placeU x.st.top x.v = x.st.top + x.st.top % 2 := by
      unfold placeU; rw [hsm]; rfl
    have hpl : placeU x.img.top x.v = x.img.top + x.img.top % 2 := by
      unfold placeU; rw [hsm]; rfl
    have habs := hg.absent hok.wf hin (notLet_of_entered hfl) hz (fun e he => (hprev e he).2)
    have hroom' : placeU x.st.top x.v + x.v.units ≤ x.st.cap := by
      rw [hplS]; have := hok.top; have := hok.limit; omega
    have hlim : x.g.count < x.g.limit := by
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcnt
      omega
    obtain ⟨st', hint, hok', hg', hp'⟩ := StoreImgOK2.miss_fix hok hg hp hfx hkids hfit habs hroom'
      (HdrOK.or_high hdi hhdr (hash32 x.v) (hash32_lt _)) (FvrW.or_high hdi hfv (hash32 x.v) (hash32_lt _))
      (NatBitOK.or_high hdi hnb (hash32 x.v) (hash32_lt _))
      hz (fun e he => (hprev e he).1) hlim
    have hg'' : GenOKx st' (x.g.put (x.slotAt d) (slotWord x.v (x.img.top + x.img.top % 2))) := by
      rw [hok.top, ← hplS]; exact hg'
    have hrx : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat =
        x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have h32 : x.img.top + x.img.top % 2 < 2 ^ 32 := by omega
    have h9 : BitVec.ofNat 64 x.img.top + (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 15#32)) + 1#64 &&& 18446744073709551614#64 =
        BitVec.ofNat 64 (x.img.top + x.img.top % 2 + x.v.units) := by
      apply BitVec.eq_of_toNat_eq
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, hr8]
      omega
    have hc1 : BitVec.ofNat 64 x.g.count + 1#64 = BitVec.ofNat 64 (x.g.count + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      omega
    have hfresh : ∀ w ∈ freshW x.v, Fresh02 x.img
        (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat w := by
      intro w hw _
      rw [hrx, ← hpl]
      rcases freshW_cases hfx hw with rfl | ⟨rfl, h4', hk3'⟩
      · exact fixWs2_w2 (by rw [hpl]; omega)
      · show u64At (fixWs2 x.img.us x.img.top x.v _) (placeU x.img.top x.v + 6) = 0
        rw [fixWs2_w3 h4' (by rw [hpl]; omega), ConLecheX86.Prove.Store.genW3_of_not_key hk3']
        rfl
    have hpad : Pad02 x.img (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat := by
      intro hlt
      have hlt' : x.img.top < placeU x.img.top x.v := by rw [hpl, ← hrx]; exact hlt
      exact fixWs2_pad hlt' htl
    have hint' : x.st.intern2 x.v = some ((BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat, st') := by
      rw [hrx, hok.top, ← hplS]; exact hint
    have e3 : x.img.top + x.img.top % 2 + 2 + 1 = x.img.top + x.img.top % 2 + 3 := rfl
    have e5 : x.img.top + x.img.top % 2 + 4 + 1 = x.img.top + x.img.top % 2 + 5 := rfl
    have e7 : x.img.top + x.img.top % 2 + 6 + 1 = x.img.top + x.img.top % 2 + 7 := rfl
    xstep 2
    rotate_left
    ·
      have h88 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 15#32)) = 8#64 := by assumption
      have hu8' : x.v.units = 8 := by rw [← hr8, h88]; rfl
      have h4w : x.v.words = 4 := by omega
      refine FixRun.wpS_fixW3 (F := ?FG) (by xent)
        (by simpa only [List.length_set] using hP.2.unit (i := BitVec.ofNat 64 (x.img.top + x.img.top % 2)) rfl (by rw [hPl]; exact Nat.le_trans hok.floor (Nat.le_add_right _ _)) (by rw [hPl]; omega) hcap)
        (by simpa only [List.length_set] using hcap) (by simp only [List.length_set]; rw [hPl]; omega) ?_
      xrun hk
      xend
      refine fix_ret st' (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (x.g.put (x.slotAt d) (slotWord x.v (x.img.top + x.img.top % 2)))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨hint', hok', hg'', hp', Grow2.fix _ _ _ hfx, rfl, rfl, hfresh, hpad, ⟨rfl, rfl⟩⟩ ?_
      show m ⊨ _
      rw [hT, hPl, hi, hr10, slot_or h32, ofNat_shl32, hrsi, hrdx, h9, hc1, hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells, GenImg.put_n]
      simp only [fixImg2, fixWs2, GenImg.put, h4w, ite_true]
      rw [hpl, hu8']
      rw [e3, e5, e7, hu8'] at hm
      xsep hm
    ·
      xrun hk
      have h88 : ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 15#32)) == 8#64) = false := by assumption
      have h3w : x.v.words = 3 := by
        rcases hwd with h | h
        · exact h
        · exfalso
          have hr8'' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 15#32)) = 8#64 := by
            apply BitVec.eq_of_toNat_eq; rw [hr8, hun, h]; rfl
          rw [hr8''] at h88; simp at h88
      have hn4 : ¬ x.v.words = 4 := by omega
      have hu6' : x.v.units = 6 := by omega
      xend
      refine fix_ret st' (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (x.g.put (x.slotAt d) (slotWord x.v (x.img.top + x.img.top % 2)))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨hint', hok', hg'', hp', Grow2.fix _ _ _ hfx, rfl, rfl, hfresh, hpad, ⟨rfl, rfl⟩⟩ ?_
      show m ⊨ _
      rw [hT, hPl, hi, hr10, slot_or h32, ofNat_shl32, hrsi, h9, hc1, hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells, GenImg.put_n]
      simp only [fixImg2, fixWs2, GenImg.put, hn4, ite_false]
      rw [hpl, hu6']
      rw [e3, e5, hu6'] at hm
      xsep hm

theorem st_gen_fix_room_code {k : Nat} (hk : XInfixAt code k) :
    genFixRC.Meets 0 (Kraken.Labels.label! "st_gen_fix") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .probe d => r_probe hk x R ra t d
         | .look d => r_look hk x R ra t d
         | .next d => r_next hk x R ra t d
         | .chk d => r_chk hk x R ra t d
         | .tag d => r_tag hk x R ra t d
         | .miss d => r_miss hk x R ra t d)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- The first contract of `st_gen_fix`, at every placement of its code. -/
theorem st_gen_fix_meets_code {k : Nat} (hk : XInfixAt code k) :
    genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix") :=
  meets_weaken (st_gen_fix_room_code hk) fun _ _ _ => GenMadeRPost2.weaken

theorem st_gen_fix_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix k) :
    genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix") :=
  st_gen_fix_meets_code (by rw [← code_eq_text] at hk; exact hk.append_left)

/-- **`st_gen_fix`, with T_APP's limit and count kept.** -/
theorem st_gen_fix_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix k) :
    genFixRC.Meets 0 (Kraken.Labels.label! "st_gen_fix") :=
  st_gen_fix_room_code (by rw [← code_eq_text] at hk; exact hk.append_left)

end ConLecheX86.F2.Prove.Store.GenFix
