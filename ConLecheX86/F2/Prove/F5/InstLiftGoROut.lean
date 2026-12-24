import ConLecheX86.Prove.F5.InstLiftGoROut
import ConLecheX86.F2.Prove.F5.InstLiftGoREntry
import ConLecheX86.Prove.Walk.MemoStamp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The facts of the post at `inst_lift_go__out`: the entry written is stable at the final store, so the memo
invariant, the stamps, the area's length and the other kinds' live slots hold after `wPut`. -/
theorem il_out_facts {V : Tables2} {x : GoArgs V} {t : MachineData} {r : Nat} {ls : LS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hvs : VsOK x.st x.vs) (hh32 : hOf t < 2 ^ 32) (hc : cOf t < satLbr)
    (hhd : (x.st.decodeE (hOf t)).isSome) (hrun : ilw x.vs (hOf t) (cOf t) x.st = some (r, ls.st))
    (hr32 : r < 2 ^ 32) (hls : LS.OK x S ls) :
    MemoOK (ILiftP x.vs ls.st) ilKind ls.gen.own (wPut ls.ws (slotIx t) (keyOf t) ls.gen.own (BitVec.ofNat 32 r)) ∧
    ILStamps ls.gen (wPut ls.ws (slotIx t) (keyOf t) ls.gen.own (BitVec.ofNat 32 r)) ∧
    (wPut ls.ws (slotIx t) (keyOf t) ls.gen.own (BitVec.ofNat 32 r)).length = aWords ∧
    ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind →
      LiveFrom k x.gen.walk x.ws ls.gen.walk (wPut ls.ws (slotIx t) (keyOf t) ls.gen.own (BitVec.ofNat 32 r)) := by
  have hs := slotOf_lt (keyOf t)
  have hj : 2 * slotIx t + 1 < ls.ws.length := by rw [hls.len]; exact il_slot_lt t
  refine ⟨memo_put hls.memo hls.len (by decide) hs ?_, ⟨stamps_put_le hls.stamps.1 hls.stamps.2.2 _ hj _ _, hls.stamps.2⟩,
    by rw [length_wPut, hls.len], fun k hk hne hne4 => (hls.live k hk hne hne4).put_ne hne4 hs _ _ _⟩
  intro e c he hc' hk
  have hc16 : cOf t < 2 ^ 16 := by simp only [satLbr] at hc; lia
  obtain ⟨rfl, rfl⟩ := LiftGo.liftKey_inj hh32 hc16 he hc' hk
  have hres : (BitVec.ofNat 32 r).toNat = r := by simp only [BitVec.toNat_ofNat]; lia
  rw [hres]
  exact IStable.of_run hiok.wf hvs hhd hrun (Ext.refl _) hls.img.wf

variable [XHost]

omit [XHost] in
/-- **The memo slot written at `inst_lift_go__out`** at three addresses whose offsets from the area's address are
`16 j`, `16 j + 8`, `16 j + 12` (key at word `2j`, stamp at the low half and result at the high half of word
`2j + 1`) is `wPut`. -/
theorem il_area_put_at (ws : List (BitVec 64)) (a0 a8 a12 wbase : BitVec 64) (j : Nat) (key : BitVec 64)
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
  have e1 : 16 * j / 8 = 2 * j := by lia
  have e2 : (16 * j + 8) / 8 = 2 * j + 1 := by lia
  have e3 : (16 * j + 8) % 8 = 0 := by lia
  have e4 : (16 * j + 12) / 8 = 2 * j + 1 := by lia
  have e5 : (16 * j + 12) % 8 = 4 := by lia
  rw [e1, e2, e3, e4, e5]
  rfl

set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc⟩, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hwA2 : WrOK x.wbase (8 * ls.ws.length) := by rw [hls.len]; exact hwA
  simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hslot : 2 * slotIx t + 1 < ls.ws.length := by rw [hls.len]; exact il_slot_lt t
  have hrcx := il_slot_toNat x t hnw
  obtain ⟨A, hAe⟩ : ∃ A, slotAddr x t + 4194304#64 = A := ⟨_, rfl⟩
  have hAc : A - 4194304#64 = slotAddr x t := by rw [← hAe, BitVec.add_sub_cancel]
  have hb : x.wbase.toNat + 16 * slotIx t < 2 ^ 64 := by
    have h2 := il_slot_lt t
    have h3 := hnw
    simp only [aWords, kWords] at h2 h3
    lia
  have hAN : A.toNat = x.wbase.toNat + 16 * slotIx t := by
    rw [← hAe, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4194304 < 2 ^ 64), hrcx,
      Nat.mod_eq_of_lt hb]
  obtain ⟨ho0, ho8, ho12⟩ := il_slot_offs hAN hnw (il_slot_lt t)
  rw [← hAc]
  clear hAe hAc hrcx hb
  have hwr0 : WrOK A 8 := WrOK.within hwA2 (by lia)
  have hwr8 : WrOK (A + 8#64) 4 := WrOK.within hwA2 (by lia)
  have hwr12 : WrOK (A + 12#64) 4 := WrOK.within hwA2 (by lia)
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  rw [ht]
  xnormt
  obtain ⟨hf1, hf2, hf3, hf4⟩ := il_out_facts hiok (il_vsOK hcs) hh32 hc hhd hrun hr32 hls
  as_aux_lemma =>
    xrun hk
    xend
    have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    rw [hres, il_area_put_at _ _ _ _ _ _ _ _ _ ho0 ho8 ho12] at hm
    refine il_go_ret (by show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, il_region5 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (il_post_of ls.st ls.img ls.vi ls.gen _
        ⟨by rw [hrax]; exact hrun, hls.img, hls.vok, hls.vacc, hls.grow, hf3, hf1, hf2, hf4⟩)))) ?_
    rw [h14, h15] at hm
    simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
    xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
