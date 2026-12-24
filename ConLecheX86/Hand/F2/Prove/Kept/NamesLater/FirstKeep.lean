import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp LpAns LpNo)
open ConLecheX86.Hand.Lp (usedN allLP_of_usedN LpInvU DictOK Claim)
open ConLecheX86.Hand.Prove.Lpu (UArgs RCells tOff tOff8 tWords uslot uidx slotA slot_key slot_mask uslot_words idx_eq)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (TArgs2 RInv2 TCells2 TArgsOK2 TPost2 TAcc2 allLPU2 firstC firstW FirstSays)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

omit [XHost] in
/-- An expression with a view decodes. -/
theorem decodes_of_view {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewE? h).isSome) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  exact hwf.decodes_node (ConLecheX86.Link.node?_of_viewE hv)

omit [XHost] in
/-- The address of an entry of the list, as the text computes it. -/
theorem ent_addr {S i : BitVec 64} : S + i * 4#64 + 58720320#64 = S + 58720320#64 + BitVec.ofNat 64 (4 * i.toNat) := by
  rw [show i * 4#64 = BitVec.ofNat 64 (4 * i.toNat) by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia]
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), ← BitVec.add_assoc]

omit [XHost] in
/-- A store of an entry of the list. -/
theorem ent_wr {P F : SepProp} {S i ea : BitVec 64} {ws : List (BitVec 32)} {v : BitVec 32} (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 58720320#64) ws) ∗ F) (he : ea = S + 58720320#64 + BitVec.ofNat 64 (4 * i.toNat))
    (hi : i.toNat < ws.length) (h64 : 4 * i.toNat < 2 ^ 64) : X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies ((X86WP.Heap.pointsToWords32 (S + 58720320#64) (ws.set i.toNat v)) ∗ F)) := by
  have hk : (ea - (S + 58720320#64)).toNat = 4 * i.toNat := by rw [he, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  have := X86WP.Heap.MemWr.of_words32_in (v := v) h hk (by lia) (by lia : 4 * i.toNat / 4 < ws.length)
  rwa [show 4 * i.toNat / 4 = i.toNat by lia] at this

/-- A store that the proof states itself, given to the stepper. -/
theorem wpS_given {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop}
    (hw : MemWr (Satisfies P) a w v M) (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

set_option maxHeartbeats 1000000 in
/-- Where the list has room the term is entered behind the last one, and the answer is 1. -/
theorem f_keep {k : Nat} (hk : XInfixAt firstCode k) (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (aws : List (BitVec 64)) (v : BitVec 64) : (fcuts x R ra t).Region (firstC.Outcome 0 x R ra t) (.keep g aws v) := by
  xenter hk
  obtain ⟨hmid, hwk, hall⟩ := hpre
  obtain ⟨hsp, ⟨hbp, h13, h14, h15⟩, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hlpT⟩ := id hmid
  obtain ⟨hargsN, ⟨hR1, hRb, hR2, hRb2, hlo48, hq0⟩, hlo64⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS, hqa⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  have hC := FrLater.CAP_eq
  have hnW : WrOK (s.regs.r14.toBitVec + 58265664#64) 8 := by rw [h14]; exact hqa.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hnR := RdOK.of_wr hnW
  have hle32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by
    obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
    have := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har (ConLecheX86.Prove.F9.Lp.node_of_viewE hvE)
    simp only [Handle] at *; lia
  have hwl : x.q.ws.length = FrLater.CAP := hq0.1
  have hvN : (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat = t.regs.rsi.toBitVec.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hle32
  have hasked : FrLater.Asked x.n.st (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat := by rw [hvN]; exact ⟨decodes_of_view hwf.toWF hve, hlpT⟩
  simp only [FMem, FrLater.cells, acct]
  rw [← hsp, e1, e2, e0, ← h14, ← h15]
  xrun hk
  ·
    xcut (.late g aws v)
    · exact ⟨⟨hsp, ⟨hbp, h13, h14, h15⟩, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hlpT⟩, hwk⟩
    · simp only [FMem, FrLater.cells, acct]
      rw [← hsp, e1, e2, e0, ← h14, ← h15]
      xsep hm
  ·
    have hn : x.q.n.toNat < 2097136 := by
      have h : x.q.n.ult 2097136#64 = true := by assumption
      simpa [BitVec.ult] using h
    have hwW : WrOK (s.regs.r14.toBitVec + x.q.n * 4#64 + 58720320#64) 4 := by
      rw [ent_addr, h14]
      exact hqa.2.1.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), hwl, hC]; lia)
    refine wpS_given (ent_wr (S := s.regs.r14.toBitVec) (i := x.q.n) (ws := x.q.ws) (v := BitVec.setWidth 32 t.regs.rsi.toBitVec) (by xent) ent_addr (by rw [hwl, hC]; exact hn) (by lia)) (fun hw => ?_)
    xrun hk
    xend
    refine f_ret g aws ⟨x.D, x.dw, x.ws, x.D2, x.dw2, x.ws2⟩ { x.q with n := x.q.n + 1#64, sum := v, ws := x.q.ws.set x.q.n.toNat (BitVec.setWidth 32 t.regs.rsi.toBitVec) } (some true) ?_ hdf
      ⟨rfl, hbp, rfl, h13, h14, h15⟩ hkept hwk ⟨hR1, hR2⟩ ⟨List.prefix_refl _, List.prefix_refl _⟩ ((FrLater.Holds.setSum hq0 v).put (by rw [hC]; exact hn) hasked)
      (fun b hb => by cases hb; exact hall) rfl ?_
    · show s.regs.rsp.toBitVec + 32#64 = _
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [NCells, FrLater.cells]
      rw [area_cut3 (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia), ← hsp, e1, e2, e0, ← h14, ← h15]
      simp only [NCells] at hm
      xsep hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
