import ConLecheX86.F2.Prove.F9.LpMark

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_compound {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Node) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.compound v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hlp, hrax⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v', hv', hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have haok := aok_init (ans := ans) hal hmo hst
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [hsaved.2.2.1]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 6291456#64 := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  simp only [Mem0, LpCells]
  rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  have hslot : s.regs.rbx.toBitVec + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
      18446744073709551600#64) = x.A + BitVec.ofNat 64 (16 * kslot lpKind (slotOf s.regs.rdi.toBitVec)) := by
    rw [hbxs, BitVec.add_comm, slot_addr6 _ _ hA]
  have hrA : RdOK x.A (8 * aWords) := RdOK.of_wr hwA
  have hrG : RdOK (s.regs.r14.toBitVec + 532#64) 4 := RdOK.of_wr hwG
  have hj := slot_lt6 s.regs.rdi.toBitVec
  have hsl := slotOf_lt s.regs.rdi.toBitVec
  generalize hJ : kslot lpKind (slotOf s.regs.rdi.toBitVec) = J at hslot hj
  have hJ16 : (16 * J) % 16 = 0 := by omega
  have hJl : 16 * J / 8 + 1 < x.aws.length := by rw [hal]; omega
  have hAw : WrOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := hwA.within (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hAr : RdOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := RdOK.of_wr hAw
  rw [slot_split2 x.A x.aws hJ16 hJl]
  generalize hA' : x.A + BitVec.ofNat 64 (16 * J) = Aa at hslot hAw hAr ⊢
  have hpad : Aa = padT t := by rw [← hslot]; unfold padT; rw [hsaved.1, hdiT]
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((Aa ↦₆₄ x.aws.getD (16 * J / 8) 0#64) ∗
        ((Aa + 8#64) ↦₆₄ x.aws.getD (16 * J / 8 + 1) 0#64) ∗ MarkRest x.A x.aws (16 * J)) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R → m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0, LpCells]
    rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, slot_split2 x.A x.aws hJ16 hJl, hA']
    exact SepProp.Satisfies.mono (by xent) hm
  obtain ⟨hsb, hsbp, hs12, hs13, hs14, hs15⟩ := id hsaved
  xrun hk
  generalize hH : (11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&& 18446744073709551600#64 = H at hslot ⊢
  rw [hslot]
  generalize hF : Flags.add s.regs.rbx.toBitVec H = fl at ⊢
  xrun hk
  · generalize hF2 : Flags.sub (x.aws.getD (16 * J / 8) 0#64) s.regs.rdi.toBitVec = fl2 at ⊢
    refine X86WP.Loop.exit_cut (C := gcuts ans x R ra t) (.miss v) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
    · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hkept, ?_⟩, hent, hv, hcp, hlp, ?_, ?_⟩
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
      · xnormt; exact hpad
    · exact hmem0 m hm
    · show 2 ^ 33 < 2 ^ 34
      decide
  · generalize hF2 : Flags.sub (BitVec.setWidth 32 (x.aws.getD (16 * J / 8 + 1) 0#64)) x.gen = fl2 at ⊢
    generalize hD : BitVec.setWidth 64 x.gen = D at ⊢
    refine X86WP.Loop.exit_cut (C := gcuts ans x R ra t) (.miss v) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
    · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hkept, ?_⟩, hent, hv, hcp, hlp, ?_, ?_⟩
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
      · xnormt; exact hpad
    · exact hmem0 m hm
    · show 2 ^ 33 < 2 ^ 34
      decide
  · rename_i hkey hgen
    generalize hF2 : Flags.sub (BitVec.setWidth 32 (x.aws.getD (16 * J / 8 + 1) 0#64)) x.gen = fl2 at ⊢
    generalize hD : BitVec.setWidth 64 x.gen = D at ⊢
    xend
    have e2 : 16 * J / 8 = 2 * J := by omega
    have hkey' : wKey x.aws (kslot lpKind (slotOf s.regs.rdi.toBitVec)) = s.regs.rdi.toBitVec := by
      rw [hJ]; unfold wKey; rw [← e2]; exact hkey
    have hgen' : wGen x.aws (kslot lpKind (slotOf s.regs.rdi.toBitVec)) = x.gen := by
      rw [hJ]; unfold wGen; rw [← e2]; exact hgen
    have hans : ans x.h = some true := by rw [← hdis]; exact memo_hit hmo hsl hkey' hgen'
    exact lp_ret0 (aws := x.aws) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept haok hans rfl (hmem0 m hm)

set_option maxHeartbeats 1000000 in
theorem r_c3 {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Node) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.c3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hlp⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v', hv', hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have haok := aok_init (ans := ans) hal hmo hst
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [hsaved.2.2.1]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 6291456#64 := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  simp only [Mem0, LpCells]
  rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  have hslot : s.regs.rbx.toBitVec + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&&
      18446744073709551600#64) = x.A + BitVec.ofNat 64 (16 * kslot lpKind (slotOf s.regs.rdi.toBitVec)) := by
    rw [hbxs, BitVec.add_comm, slot_addr6 _ _ hA]
  have hrA : RdOK x.A (8 * aWords) := RdOK.of_wr hwA
  have hrG : RdOK (s.regs.r14.toBitVec + 532#64) 4 := RdOK.of_wr hwG
  have hj := slot_lt6 s.regs.rdi.toBitVec
  have hsl := slotOf_lt s.regs.rdi.toBitVec
  generalize hJ : kslot lpKind (slotOf s.regs.rdi.toBitVec) = J at hslot hj
  have hJ16 : (16 * J) % 16 = 0 := by omega
  have hJl : 16 * J / 8 + 1 < x.aws.length := by rw [hal]; omega
  have hAw : WrOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := hwA.within (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hAr : RdOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := RdOK.of_wr hAw
  rw [slot_split2 x.A x.aws hJ16 hJl]
  generalize hA' : x.A + BitVec.ofNat 64 (16 * J) = Aa at hslot hAw hAr ⊢
  have hpad : Aa = padT t := by rw [← hslot]; unfold padT; rw [hsaved.1, hdiT]
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((Aa ↦₆₄ x.aws.getD (16 * J / 8) 0#64) ∗
        ((Aa + 8#64) ↦₆₄ x.aws.getD (16 * J / 8 + 1) 0#64) ∗ MarkRest x.A x.aws (16 * J)) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R → m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0, LpCells]
    rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero, slot_split2 x.A x.aws hJ16 hJl, hA']
    exact SepProp.Satisfies.mono (by xent) hm
  obtain ⟨hsb, hsbp, hs12, hs13, hs14, hs15⟩ := id hsaved
  xrun hk
  generalize hH : (11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&& 18446744073709551600#64 = H at hslot ⊢
  rw [hslot]
  generalize hF : Flags.add s.regs.rbx.toBitVec H = fl at ⊢
  xrun hk
  · generalize hF2 : Flags.sub (x.aws.getD (16 * J / 8) 0#64) s.regs.rdi.toBitVec = fl2 at ⊢
    refine X86WP.Loop.exit_cut (C := gcuts ans x R ra t) (.m3 v) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
    · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hkept, ?_⟩, hent, hv, hcp, hlp, ?_⟩
      · xnormt; exact hsp
      · xnormt; exact hsb
      · xnormt; exact hsbp
      · xnormt; exact hs12
      · xnormt; exact hs13
      · xnormt; exact hs14
      · xnormt; exact hs15
      · xnormt; exact hdf
      · xnormt; exact hdiT
      · xnormt; exact hpad
    · exact hmem0 m hm
    · show 2 ^ 33 < 2 ^ 34
      decide
  · generalize hF2 : Flags.sub (BitVec.setWidth 32 (x.aws.getD (16 * J / 8 + 1) 0#64)) x.gen = fl2 at ⊢
    generalize hD : BitVec.setWidth 64 x.gen = D at ⊢
    refine X86WP.Loop.exit_cut (C := gcuts ans x R ra t) (.m3 v) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
    · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hkept, ?_⟩, hent, hv, hcp, hlp, ?_⟩
      · xnormt; exact hsp
      · xnormt; exact hsb
      · xnormt; exact hsbp
      · xnormt; exact hs12
      · xnormt; exact hs13
      · xnormt; exact hs14
      · xnormt; exact hs15
      · xnormt; exact hdf
      · xnormt; exact hdiT
      · xnormt; exact hpad
    · exact hmem0 m hm
    · show 2 ^ 33 < 2 ^ 34
      decide
  · rename_i hkey hgen
    generalize hF2 : Flags.sub (BitVec.setWidth 32 (x.aws.getD (16 * J / 8 + 1) 0#64)) x.gen = fl2 at ⊢
    generalize hD : BitVec.setWidth 64 x.gen = D at ⊢
    xend
    have e2 : 16 * J / 8 = 2 * J := by omega
    have hkey' : wKey x.aws (kslot lpKind (slotOf s.regs.rdi.toBitVec)) = s.regs.rdi.toBitVec := by
      rw [hJ]; unfold wKey; rw [← e2]; exact hkey
    have hgen' : wGen x.aws (kslot lpKind (slotOf s.regs.rdi.toBitVec)) = x.gen := by
      rw [hJ]; unfold wGen; rw [← e2]; exact hgen
    have hans : ans x.h = some true := by rw [← hdis]; exact memo_hit hmo hsl hkey' hgen'
    exact lp_ret0 (aws := x.aws) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept haok hans rfl (hmem0 m hm)

end ConLecheX86.F2.Prove.F9.Lp
