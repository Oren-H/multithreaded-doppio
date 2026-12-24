import ConLecheX86.Hand.Prove.F1.PsHexCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes psStrC clsAddr)
open ConLecheX86.Prove.F1.PsStr (clsBytes)

namespace ConLecheX86.Hand.Prove.F1.PsHex

variable [XHost]

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hstr : psStrC.Meets dg (Kraken.Labels.label! "ps_str")) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts dg x R ra t).Region (psHexC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
  obtain ⟨hdi, hsi, h14, hinv, hbuf, hcap⟩ := hargs
  obtain ⟨hrL, hrC, hrS, hwS, hwB, hrK⟩ := hacc
  have hrR : X86WP.RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hwP : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    refine hstk.2.within ?_
    have e : s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) =
        BitVec.ofNat 64 (dg + 8) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
  have hrP := X86WP.RdOK.of_wr hwP
  simp only [psHexC, psStrC]
  rw [slot_eq, ← h14, ← hsi, grant_pad _ _ hdg]
  rw [← h14] at hrS hrK
  rw [← hsi] at hwS
  have hrS0 := X86WP.RdOK.of_wr hwS
  xrun hk
  xcallHe hstr with (x : StrArgs) (frame := F)
  case hd => lia
  case hmem =>
    simp only [psStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, slot_eq, ← h14, ← hsi]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hdi, hsi, h14, hinv, hbuf, hcap⟩
  case hacc =>
    rw [h14] at hrS hrK
    rw [hsi] at hwS
    exact ⟨hrL, hrC, hrS, hwS, hwB, hrK⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact stackAt_call16 hstk hdg
  case hend =>
    intro ra' a' s' hends hm'
    refine X86WP.Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hkept, ?_⟩))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
    intro s' _
    simp only [psStrC]
    refine wpS_open2 (fun ptr buf' hsr => ?_)
    rw [slot_eq, ← h14, ← hsi]
    xrun hk
    · xend
      refine Or.inr ⟨⟨rej, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩, ?_⟩
      have hm1 := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
      repeat (first | with_reducible exact hm1 | replace hm1 := any_absorb hm1)
    · xend
      refine Or.inr ⟨⟨exh, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩, ?_⟩
      have hm1 := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
      repeat (first | with_reducible exact hm1 | replace hm1 := any_absorb hm1)
    · rename_i heven _ _ hroom _
      have hst : StrRes x s'.regs.rax.toBitVec s'.regs.rdx.toBitVec ptr buf' := hsr
      obtain ⟨hx, hi, hv, hs, hb, hr, hd⟩ := HInv.start hinv hbuf hcap hst heven hroom
      xcut (.pair hx)
      · refine ⟨hsp, hsaved, rfl, hkept, hrR, hrL, hwB, hr, hd, hs.symm, rfl, ?_, hi⟩
        rw [hv]; rfl
      · show m ⊨ loopMem dg x hx R ra s.regs.rsp.toBitVec
        unfold loopMem
        rw [hr] at hm
        rw [← h14, ← hsi, hb, grant_pad _ _ hdg]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
          (pointsTo64_memRegion _ s.regs.rsi.toBitVec)))) ?_
        xsep hm
      · show (hx.m - hx.v.length) * 3 + 2 < 2 ^ 64 * 3
        have := hi.room; have := hi.c28; lia

end ConLecheX86.Hand.Prove.F1.PsHex
