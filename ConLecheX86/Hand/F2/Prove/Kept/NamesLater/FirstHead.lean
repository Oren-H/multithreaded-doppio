import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstCuts
import ConLecheX86.F2.Prove.F9.LpMark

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
/-- A slot of the first table by its key word: the address as the text computes it. -/
theorem key_at (Rb h : BitVec 64) : Rb + uidx h * 8#64 + tOff = Rb + tOff + BitVec.ofNat 64 (16 * uslot h) :=
  slot_key (⟨0#64, 0#64, Store.empty 0, [], Rb, fun _ => none, [], [], [], 0#64, 0#64, 0⟩ : UArgs) h

omit [XHost] in
/-- And by its mask word. -/
theorem mask_at (Rb h : BitVec 64) : Rb + uidx h * 8#64 + tOff8 = Rb + tOff + BitVec.ofNat 64 (16 * uslot h) + 8#64 :=
  slot_mask (⟨0#64, 0#64, Store.empty 0, [], Rb, fun _ => none, [], [], [], 0#64, 0#64, 0⟩ : UArgs) h

omit [XHost] in
/-- **A slot with the term's key**: its mask says which names of the first list the term uses. -/
theorem hit_claim {st : Store} {U : Handle → Option (List Handle)} {D : List Handle} {ws : List (BitVec 64)} {i : Nat} {r : BitVec 64} (hinv : LpInvU st U D ws)
    (hi : 2 * i + 1 < ws.length) (hkey : ws.getD (2 * i) 0#64 = r) (h2 : 2 ≤ r.toNat) : Claim D (U r.toNat) (ws.getD (2 * i + 1) 0#64) := by
  have g0 : ws.getD (2 * i) 0#64 = ws[2 * i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * i < ws.length by lia), Option.getD_some]
  have g1 : ws.getD (2 * i + 1) 0#64 = ws[2 * i + 1] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [g0] at hkey
  rw [g1]
  have hk0 : ws[2 * i] ≠ 0 := by
    rw [hkey]; intro h0; rw [h0] at h2; exact absurd h2 (by decide)
  have hc := hinv.hit hi hk0
  rwa [hkey] at hc

/-- A load that the proof states itself, given to the stepper. -/
theorem wpS_givenR {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : MemRd (Satisfies P) a w v) (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

set_option maxHeartbeats 1000000 in
/-- The entry: with no question open or for a term without a level name nothing is asked (2); else three words are pushed and a kept mask of the term is asked against the names. -/
theorem f_entry {k : Nat} (hk : XInfixAt firstCode k) (hsub : ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset")) (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts x R ra t).Region (firstC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargs, hacc, hal16, hretT⟩ := hpre

  obtain ⟨hargsN, ⟨hR1, hRb, hR2, hRb2, hlo48, hq0⟩, hlo64⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS, hqa⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  have hnode := ConLecheX86.Prove.F9.Lp.node_of_viewE hvE
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hnode
  have hrsp := t.regs.rsp.toBitVec.isLt
  have he32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh : t.regs.rsi.toBitVec.toNat < x.n.us.length := by simp only [Handle] at *; lia
  have hlp : (x.n.us.getD t.regs.rsi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) ↔ x.n.st.hasLP t.regs.rsi.toBitVec.toNat = false := ConLecheX86.F2.Prove.F9.Lp.rd_lp2 har hnode
  have hnR : RdOK (t.regs.r14.toBitVec + 58265664#64) 8 := RdOK.of_wr (hqa.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
  have hW : WrOK (t.regs.rsp.toBitVec - 24#64) 32 := (StackArea.guard (slack := 24) hsa (by lia)).2
  have hW8 : WrOK (t.regs.rsp.toBitVec - 8#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hW16 : WrOK (t.regs.rsp.toBitVec - 16#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have h24x : WrOK (t.regs.rsp.toBitVec - 24#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hs24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [show firstC.pre x t.noMem = TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q t.regs.rsp.toBitVec from rfl]
  simp only [TCells2, TCells, NCells, FrLater.cells]
  rw [area_cut3 (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia)]
  obtain ⟨rg, zm, fl, df, dm⟩ := s
  dsimp only at hregs hdf hkept hmem ⊢
  subst hregs
  xrun hk
  rotate_left
  ·
    xend
    refine f_ret x.n.gen x.n.aws ⟨x.D, x.dw, x.ws, x.D2, x.dw2, x.ws2⟩ x.q none rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hkept (Walked.refl hml hst) ⟨hR1, hR2⟩ ⟨List.prefix_refl _, List.prefix_refl _⟩ hq0
      (fun b hb => by cases hb) rfl ?_
    simp only [NCells, FrLater.cells]
    rw [area_cut3 (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia)]
    xsep hm
  ·
    xend
    refine f_ret x.n.gen x.n.aws ⟨x.D, x.dw, x.ws, x.D2, x.dw2, x.ws2⟩ x.q none rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hkept (Walked.refl hml hst) ⟨hR1, hR2⟩ ⟨List.prefix_refl _, List.prefix_refl _⟩ hq0
      (fun b hb => by cases hb) rfl ?_
    simp only [NCells, FrLater.cells]
    rw [area_cut3 (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia)]
    xsep hm
  have hlpT : x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true := by
    have hc : (x.n.us.getD t.regs.rsi.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false := by assumption
    cases h : x.n.st.hasLP t.regs.rsi.toBitVec.toNat
    · exact absurd (hlp.mpr h) (by simpa using hc)
    · rfl
  have hwl : x.ws.length = tWords := hR1.2.1
  have hu := uslot_words t.regs.rsi.toBitVec
  have hJ16 : (16 * uslot t.regs.rsi.toBitVec) % 16 = 0 := by lia
  have hJl : 16 * uslot t.regs.rsi.toBitVec / 8 + 1 < x.ws.length := by rw [hwl]; lia
  have hRbe : t.regs.r14.toBitVec + rOff = t.regs.r14.toBitVec + 276824064#64 := rfl
  rw [idx_eq]
  rw [hRbe] at hwR hwT hRb ⊢
  generalize hRbE : t.regs.r14.toBitVec + 276824064#64 = Rb at hwR hwT hRb ⊢
  have hTr : RdOK (Rb + tOff + BitVec.ofNat 64 (16 * uslot t.regs.rsi.toBitVec)) 16 :=
    RdOK.within_wr hwT (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
  have hKr : RdOK (Rb + uidx t.regs.rsi.toBitVec * 8#64 + tOff) 8 := by rw [key_at]; exact hTr.within (by rw [BitVec.sub_self]; decide)
  have hMr : RdOK (Rb + uidx t.regs.rsi.toBitVec * 8#64 + tOff8) 8 := by rw [mask_at]; exact hTr.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)
  simp only [RCells]
  rw [ConLecheX86.F2.Prove.F9.Lp.slot_split2 (Rb + tOff) x.ws hJ16 hJl, ← mask_at, ← key_at]
  refine wpS_givenR (MemRd.of_pts64 (a := Rb + uidx t.regs.rsi.toBitVec * 8#64 + tOff) (by xent)) (fun hr1 => ?_)
  refine wpS_givenR (MemRd.of_pts64 (a := Rb + uidx t.regs.rsi.toBitVec * 8#64 + tOff8) (by xent)) (fun hr2 => ?_)
  have hacR : Unit → RdOK Rb 260 := fun _ => RdOK.of_wr hwR
  have hacP : Unit → RdOK t.regs.rdi.toBitVec (4 * x.n.pv.length) := fun _ => hrP
  have hacS : Unit → RdOK (t.regs.rsp.toBitVec - 24#64) 32 := fun _ => RdOK.of_wr hW
  have hret : Unit → RdOK t.regs.rsp.toBitVec 8 := fun _ => hretT
  clear hwR hrP hW8 hW16 h24x hW hnR hwD2 hwS hwG hr928 hrL hwA hrB hwT hTr hretT hqa
  xrun hk
  ·
    xcut .try
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, hdf, hkept, hargs, hacc, hal16, hret () , hlpT⟩
    · simp only [FMem, NCells, FrLater.cells, acct, RCells]
      rw [hRbe, hRbE, ConLecheX86.F2.Prove.F9.Lp.slot_split2 (Rb + tOff) x.ws hJ16 hJl, ← mask_at, ← key_at]
      xsep hm
  ·
    xcut .try
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, hdf, hkept, hargs, hacc, hal16, hret () , hlpT⟩
    · simp only [FMem, NCells, FrLater.cells, acct, RCells]
      rw [hRbe, hRbE, ConLecheX86.F2.Prove.F9.Lp.slot_split2 (Rb + tOff) x.ws hJ16 hJl, ← mask_at, ← key_at]
      xsep hm
  clear hr1 hr2
  have hkey : x.ws.getD (16 * uslot t.regs.rsi.toBitVec / 8) 0#64 = t.regs.rsi.toBitVec := by assumption
  have hmsb : (x.ws.getD (16 * uslot t.regs.rsi.toBitVec / 8 + 1) 0#64).getMsbD 0 = false := by rw [← BitVec.msb_eq_getMsbD_zero]; assumption
  generalize hmk : x.ws.getD (16 * uslot t.regs.rsi.toBitVec / 8 + 1) 0#64 = mk at hmsb ⊢
  have hcl : Claim x.D (usedN x.n.st t.regs.rsi.toBitVec.toNat) mk := by
    rw [← hmk]
    rw [show 16 * uslot t.regs.rsi.toBitVec / 8 = 2 * uslot t.regs.rsi.toBitVec by lia] at hkey ⊢
    exact hit_claim hR1.2.2 (by rw [hwl]; exact hu) hkey hlive.1
  obtain ⟨Ns, hN, hmN, hND⟩ := hcl hmsb
  have hc8 : t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 24#64 - 8#64 := rfl
  have hs32 : (t.regs.rsp.toBitVec - 24#64 - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsa8 : StackArea x.n.lo (t.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = t.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  rw [area_cut (lo := x.n.lo) (r := t.regs.rsp.toBitVec - 24#64) (by lia)]
  xcallHe hsub with (⟨Rb, x.dw, x.D, x.n.pv, mk⟩ : ConLecheX86.Hand.Prove.Lpu.Sub.Args) (frame := Fs)
  case Fs =>
    exact (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.n.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗
      ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗ (x.n.A ↦₆₄* x.n.aws) ∗ memRegion x.n.lo ((t.regs.rsp.toBitVec - 24#64 - 8#64).toNat - x.n.lo.toNat) ∗
      ((Rb + uidx t.regs.rsi.toBitVec * 8#64 + tOff) ↦₆₄ x.ws.getD (16 * uslot t.regs.rsi.toBitVec / 8) 0#64) ∗ ((Rb + uidx t.regs.rsi.toBitVec * 8#64 + tOff8) ↦₆₄ mk) ∗
      ConLecheX86.F2.Prove.F9.Lp.MarkRest (Rb + tOff) x.ws (16 * uslot t.regs.rsi.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R2Cells Rb x.D2 x.dw2 x.ws2 ∗ ((t.regs.r14.toBitVec + 58265664#64) ↦₆₄ x.q.n) ∗ ((t.regs.r14.toBitVec + 58265672#64) ↦₆₄ x.q.sum) ∗
      ((t.regs.r14.toBitVec + 58265680#64) ↦₆₄ x.q.cnt) ∗ (X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 58720320#64) x.q.ws) ∗ R
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC, ConLecheX86.Hand.Prove.Lpu.Sub.DCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hc8, memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; lia
  case hdf => exact hdf
  case hargs => exact ⟨rfl, rfl, ⟨hR1.2.2.1, hR1.2.2.2.1, hR1.1⟩, hps⟩
  case hacc =>
    simp only [ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hacR (), hacP ()⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hc8]
    exact hsa8.guard (by lia)
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres
    obtain ⟨⟨b, hb, hrax⟩, -⟩ := hres
    rw [afterCall_noMem_rax] at hrax
    dsimp only at hb
    have h1 : b = true ↔ ∀ n ∈ Ns, n ∈ names x.n.pv := hb.trans (ConLecheX86.Hand.Prove.Lpu.Sub.maskIn_iff_subset hmN hND)
    have hans : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some b := by
      rw [allLP_of_usedN hvE hN]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, h1]
      simp only [List.contains_iff_mem]
    have hrax' : s2.regs.rax.toBitVec = BitVec.ofNat 64 b.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [hrax]; cases b <;> rfl
    simp only [ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC, ConLecheX86.Hand.Prove.Lpu.Sub.DCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hc8, memRegion_zero, SepProp.emp_sepConj]
    have h32e : t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hR0 : RdOK t.regs.rsp.toBitVec 8 := hret ()
    have hR8 : RdOK (t.regs.rsp.toBitVec - 8#64) 8 := (hacS ()).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hR16 : RdOK (t.regs.rsp.toBitVec - 16#64) 8 := (hacS ()).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hR24 : RdOK (t.regs.rsp.toBitVec - 24#64) 8 := (hacS ()).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    ·
      have hbt : b = true := by
        cases b
        · have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          rw [hrax'] at h; exact absurd h (by decide)
        · rfl
      subst hbt
      xcut (.keep x.n.gen x.n.aws x.q.sum)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hkept, hargs, hacc, hal16, hret (), hlpT⟩, Walked.refl hml hst, hans⟩
      · simp only [FMem, NCells, FrLater.cells, acct, RCells]
        rw [hRbe, hRbE, ConLecheX86.F2.Prove.F9.Lp.slot_split2 (Rb + tOff) x.ws hJ16 hJl, ← mask_at, ← key_at, area_cut (lo := x.n.lo) (r := t.regs.rsp.toBitVec - 24#64) (by lia), h32e, hmk]
        xsep hm
    ·
      have hbf : b = false := by
        cases b
        · rfl
        · have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
          rw [hrax'] at h; exact absurd h (by decide)
      subst hbf
      xend
      refine f_ret x.n.gen x.n.aws ⟨x.D, x.dw, x.ws, x.D2, x.dw2, x.ws2⟩ x.q (some false) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hkept (Walked.refl hml hst) ⟨hR1, hR2⟩ ⟨List.prefix_refl _, List.prefix_refl _⟩ hq0
        (fun b hb => by cases hb; exact hans) (by show s2.regs.rax.toBitVec.toNat = 0; rw [hrax']; rfl) ?_
      simp only [NCells, FrLater.cells, RCells]
      rw [hRbe, hRbE, ConLecheX86.F2.Prove.F9.Lp.slot_split2 (Rb + tOff) x.ws hJ16 hJl, ← mask_at, ← key_at, area_cut3 (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia),
        area_cut (lo := x.n.lo) (r := t.regs.rsp.toBitVec - 24#64) (by lia), h32e, hmk]
      xsep hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
