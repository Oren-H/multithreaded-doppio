import ConLecheX86.F2.Prove.Walk.LiftGoStep
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.Prove.Walk.LiftGoEnds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

omit [XHost] in
/-- The facts of the post at `lift_go__out`: the memo entry just written is stable at the final store. -/
theorem out_facts {V : Tables2} {x : LiftArgs V} {t : MachineData} {r : Nat} {ls : LS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hh32 : (hOf t) < 2 ^ 32) (hc : cOf t < satLbr)
    (hhd : (x.st.decodeE (hOf t)).isSome) (hrun : lw x.amount (hOf t) (cOf t) x.st = some (r, ls.st))
    (hr32 : r < 2 ^ 32) (hls : LS.OK x S ls) :
    let res : BitVec 32 := BitVec.ofNat 32 r
    MemoOK (LiftP x.amount ls.st) liftKind x.gen (wPut ls.ws (slotIx t) (keyOf t) x.gen res) ∧
    StampsLe x.gen (wPut ls.ws (slotIx t) (keyOf t) x.gen res) ∧
    (wPut ls.ws (slotIx t) (keyOf t) x.gen res).length = aWords ∧
    ∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws x.gen (wPut ls.ws (slotIx t) (keyOf t) x.gen res) := by
  intro res
  have hs := slotOf_lt (keyOf t)
  have hj : 2 * slotIx t + 1 < ls.ws.length := by
    rw [hls.len]; unfold slotIx kslot liftKind; simp only [kSlots, aWords, kWords] at *; omega
  refine ⟨memo_put hls.memo hls.len (by decide) hs ?_, stamps_put hls.stamps _ hj _ _,
    by rw [length_wPut, hls.len], fun k hk hne => (hls.live k hk hne).put_ne hne hs _ _ _⟩
  intro e c he hc' hk
  have hc16 : cOf t < 2 ^ 16 := by simp only [satLbr] at hc; omega
  obtain ⟨rfl, rfl⟩ := liftKey_inj hh32 hc16 he hc' hk
  have hres : res.toNat = r := by simp only [res, BitVec.toNat_ofNat]; omega
  rw [hres]
  exact Stable.of_run hiok.wf hhd hrun (Ext.refl _) hls.img.wf

omit [XHost] in
/-- **The memo slot written at `lift_go__out`** at three addresses whose offsets from the area's address are
`16 j`, `16 j + 8`, `16 j + 12` (key at word `2j`, stamp at the low half and result at the high half of word
`2j + 1`) is `wPut`. -/
theorem area_put_at (ws : List (BitVec 64)) (a0 a8 a12 wbase : BitVec 64) (j : Nat) (key : BitVec 64)
    (g res : BitVec 32) (h0 : (a0 - wbase).toNat = 16 * j) (h8 : (a8 - wbase).toNat = 16 * j + 8)
    (h12 : (a12 - wbase).toNat = 16 * j + 12) :
    ((ws.set ((a0 - wbase).toNat / 8) key).set ((a8 - wbase).toNat / 8)
        (putW ((ws.set ((a0 - wbase).toNat / 8) key).getD ((a8 - wbase).toNat / 8) 0#64)
          ((a8 - wbase).toNat % 8) Width.W32 g)).set ((a12 - wbase).toNat / 8)
      (putW (((ws.set ((a0 - wbase).toNat / 8) key).set ((a8 - wbase).toNat / 8)
        (putW ((ws.set ((a0 - wbase).toNat / 8) key).getD ((a8 - wbase).toNat / 8) 0#64)
          ((a8 - wbase).toNat % 8) Width.W32 g)).getD ((a12 - wbase).toNat / 8) 0#64)
        ((a12 - wbase).toNat % 8) Width.W32 res) = wPut ws j key g res := by
  rw [h0, h8, h12]
  have e1 : 16 * j / 8 = 2 * j := by omega
  have e2 : (16 * j + 8) / 8 = 2 * j + 1 := by omega
  have e3 : (16 * j + 8) % 8 = 0 := by omega
  have e4 : (16 * j + 12) / 8 = 2 * j + 1 := by omega
  have e5 : (16 * j + 12) % 8 = 4 := by omega
  rw [e1, e2, e3, e4, e5]
  rfl

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : LiftArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hwA2 : WrOK x.wbase 16777216 := hwA
  have hlen2 : ls.ws.length = 2097152 := hls.len
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hslot : 2 * slotIx t + 1 < ls.ws.length := by
    have := slotOf_lt (keyOf t)
    rw [hlen2]; unfold slotIx kslot liftKind; simp only [kSlots] at *; omega
  have hrcx : (slotAddr x t).toNat + 3145728 = x.wbase.toNat + 16 * slotIx t := by
    have := slotOf_lt (keyOf t)
    unfold slotAddr slotIx kslot liftKind at *
    simp only [kSlots, aWords, kWords] at *
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨A0, hA0e⟩ : ∃ A0, slotAddr x t + 3145728#64 = A0 := ⟨_, rfl⟩
  have hAc : slotAddr x t = A0 - 3145728#64 := by rw [← hA0e, BitVec.add_sub_cancel]
  have hb : x.wbase.toNat + 16 * slotIx t < 2 ^ 64 := by
    have h2 := hslot
    have h3 := hnw
    rw [hls.len] at h2
    simp only [ConLecheX86.Prove.Walk.aWords, ConLecheX86.Prove.Walk.kWords] at h2 h3
    omega
  have hrA0 : A0.toNat = x.wbase.toNat + 16 * slotIx t := by
    rw [← hA0e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3145728 < 2 ^ 64), hrcx,
      Nat.mod_eq_of_lt hb]
  obtain ⟨ho0, ho8, ho12⟩ := slot_offs hrA0 hnw (by rw [← hls.len]; exact hslot)
  have hj2 : 16 * slotIx t + 16 ≤ 16777216 := by
    have h2 := hslot
    rw [hls.len] at h2
    omega
  have hwr0 : WrOK A0 8 := WrOK.within hwA2 (by rw [ho0]; omega)
  have hwr8 : WrOK (A0 + 8#64) 4 := WrOK.within hwA2 (by rw [ho8]; omega)
  have hwr12 : WrOK (A0 + 12#64) 4 := WrOK.within hwA2 (by rw [ho12]; omega)
  clear hj2
  rw [hAc]
  clear hAc hA0e hrcx hrA0 hb
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by omega)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  obtain ⟨hf1, hf2, hf3, hf4⟩ := out_facts hiok hh32 hc hhd hrun hr32 hls
  as_aux_lemma =>
    xrun hk
    xend
    have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    rw [hres, area_put_at _ _ _ _ _ _ _ _ _ ho0 ho8 ho12] at hm
    refine go_ret (by show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; bv_omega)
      hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (by omega) ?_
    rw [ht, region5 _ (by omega) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of ls.st ls.img ls.vi _
        ⟨by rw [hrax]; exact hrun, hls.img, hls.vok, hls.vacc, hls.grow, hf3, hf1, hf2, hf4⟩)))) ?_
    rw [h14, h15] at hm
    simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
    xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGo
