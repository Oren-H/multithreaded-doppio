import ConLecheX86.F2.Prove.F5.InstLiftGoESlot

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The facts of the post at `inst_lift_go_e__out`: the entry written is stable at the final store, so the memo
invariant, the stamps, the area's length and the other kinds' live slots hold after `wPut`. -/
theorem e_out_facts {V : Tables2} {x : GoArgs V} {t : MachineData} {r : Nat} {ls : LS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hvs : VsOK x.st x.vs) (hh32 : hOf t < 2 ^ 32)
    (hhd : (x.st.decodeE (hOf t)).isSome) (hrun : ilw x.vs (hOf t) satLbr x.st = some (r, ls.st))
    (hr32 : r < 2 ^ 32) (hls : LS.OK x S ls) :
    MemoOK (ILiftP x.vs ls.st) ilKind ls.gen.own (wPut ls.ws (eIx t) (eKey t) ls.gen.own (BitVec.ofNat 32 r)) ∧
    ILStamps ls.gen (wPut ls.ws (eIx t) (eKey t) ls.gen.own (BitVec.ofNat 32 r)) ∧
    (wPut ls.ws (eIx t) (eKey t) ls.gen.own (BitVec.ofNat 32 r)).length = aWords ∧
    ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind →
      LiveFrom k x.gen.walk x.ws ls.gen.walk (wPut ls.ws (eIx t) (eKey t) ls.gen.own (BitVec.ofNat 32 r)) := by
  have hs := slotOf_lt (eKey t)
  have hj : 2 * eIx t + 1 < ls.ws.length := by rw [hls.len]; exact eIx_lt t
  refine ⟨memo_put hls.memo hls.len (by decide) hs ?_, ⟨stamps_put_le hls.stamps.1 hls.stamps.2.2 _ hj _ _, hls.stamps.2⟩,
    by rw [length_wPut, hls.len], fun k hk hne hne4 => (hls.live k hk hne hne4).put_ne hne4 hs _ _ _⟩
  intro e c he hc' hk
  rw [eKey_eq] at hk
  obtain ⟨rfl, rfl⟩ := LiftGo.liftKey_inj hh32 (by decide) he hc' hk
  have hres : (BitVec.ofNat 32 r).toNat = r := by simp only [BitVec.toNat_ofNat]; lia
  rw [hres]
  exact IStable.of_run hiok.wf hvs hhd hrun (Ext.refl _) hls.img.wf

variable [XHost]

seal eKey eSlot eIx in
set_option maxHeartbeats 1000000 in
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat) (x : GoArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((instLiftGoEC V mk dd).Outcome dd x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hls0⟩, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hwA2 : WrOK x.wbase (8 * ls.ws.length) := by rw [hls.len]; exact hwA
  simp only [Mem, Pushed, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hslot : 2 * eIx t + 1 < ls.ws.length := by rw [hls.len]; exact eIx_lt t
  have hrcx := eSlot_toNat x t hnw
  obtain ⟨A, hAe⟩ : ∃ A, eSlot x t + 4194304#64 = A := ⟨_, rfl⟩
  have hAc : A - 4194304#64 = eSlot x t := by rw [← hAe, BitVec.add_sub_cancel]
  have hb : x.wbase.toNat + 16 * eIx t < 2 ^ 64 := by
    have h2 := eIx_lt t
    have h3 := hnw
    simp only [aWords, kWords] at h2 h3
    lia
  have hAN : A.toNat = x.wbase.toNat + 16 * eIx t := by
    rw [← hAe, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4194304 < 2 ^ 64), hrcx,
      Nat.mod_eq_of_lt hb]
  obtain ⟨ho0, ho8, ho12⟩ := il_slot_offs hAN hnw (eIx_lt t)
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
  obtain ⟨hf1, hf2, hf3, hf4⟩ := e_out_facts hiok (il_vsOK hcs) hh32 hhd hrun hr32 hls
  as_aux_lemma =>
    xrun hk
    xend
    have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    rw [hres, il_area_put_at _ _ _ _ _ _ _ _ _ ho0 ho8 ho12] at hm
    refine go_ret (by show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, il_region5 _ (by lia) hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of
        (ls := ⟨ls.st, ls.img, ls.vi, ls.gen, wPut ls.ws (eIx t) (eKey t) ls.gen.own (BitVec.ofNat 32 r)⟩) (by rw [hrax]; exact hrun)
        ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hf3, hf1, hf2, hf4⟩)))) ?_
    rw [h14, h15] at hm
    simp only [LSCells, StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange]
    xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
