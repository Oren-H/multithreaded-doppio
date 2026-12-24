import ConLecheX86.Hand.Prove.Lpu2.Call
import ConLecheX86.F2.Prove.F9.LpShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kidsW kids_kind_lt)
open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3 rd_live2 rd_lp2)

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code

/-- At a compound node (not 12 bytes), `stepU` is the union over its children. -/
private theorem last_stepU_c {U : Handle → Option (List Handle)} {v : Node} (hc : Compound v) :
    stepU U v = uAll U (kidsU v) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | rfl | exact False.elim hc

/-- At a 12-byte node (`app`, `lam`, `forallE`), `stepU` is the union over its children. -/
private theorem last_stepU_c3 {U : Handle → Option (List Handle)} {v : Node} (hc : Compound3 v) :
    stepU U v = uAll U (kidsU v) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | rfl | exact False.elim hc

/-- At a node of either compound kind, `stepU` is the union over its children. -/
private theorem last_stepU {U : Handle → Option (List Handle)} {v : Node} (hc : Compound v ∨ Compound3 v) :
    stepU U v = uAll U (kidsU v) := by
  rcases hc with hc | hc
  · exact last_stepU_c hc
  · exact last_stepU_c3 hc

/-- The children of the walk of the model and those whose used names are united are the same list. -/
private theorem last_kidsW (v : Node) : kidsW v = kidsU v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> rfl

/-- The caller's frame around the call from `lpu2_go__last` (`s` the state at the cut, `s.rsp = t.rsp - 24`): the
three pushed words, the return address and `R`. -/
private def lastFr (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R

private theorem last_any {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

private theorem last_anyFr {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ lastFr R ra t s) : m ⊨ anyHeap ∗ R := by
  simp only [lastFr] at hm; exact last_any (last_any (last_any (last_any hm)))

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu2_go__last`**: the last child `c` of `v` (a call when its F_LPARAM bit is set), then
`lpu2_go__mark` with the claim of `v`'s used names. -/
theorem r_last {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args)
    (hb : (lpu2Q fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu2_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) (pre : List Handle) (c : Handle) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.last v pre c D2 dw2 ws2) := by
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hcp, hkids, hrdi, hUS, hcl⟩ := hpre
  obtain ⟨hpD, hdict, hwl, hinv⟩ := id hUS
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hlp, hU, hinv1, hdict1, hwl1, hinv0, hdict0, hwl0,
    hlo, hRb⟩, ⟨hrB, hrL, hrR, hrT, hwD, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hkd : LpKind v := (Option.some.inj (hv'.symm.trans hv)) ▸ hkd'
  have hstep : x.U x.h = cat2 (uAll x.U pre) (x.U c) := by
    rw [UsedSpec.step hU hv hkd hlp, last_stepU hcp, hkids, uAll_snoc]
  have hcmem : c ∈ kidsW v := by
    rw [last_kidsW, hkids]
    exact List.mem_append_right _ (List.mem_singleton_self c)
  obtain ⟨hclt, w, hw, hkw⟩ := kids_kind_lt hwf.toWF hv c hcmem
  obtain ⟨hc2, hcu, hc3, hus⟩ := rd_live2 hwf har hw
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hcU : s.regs.rdi.toBitVec.toNat < x.us.length := by
    rw [hrdi]; simp only [Handle] at *; lia
  have hw' : x.st.node? s.regs.rdi.toBitVec.toNat = some w := by rw [hrdi]; exact hw
  have hlpI : (x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) ↔ x.st.hasLP c = false :=
    (rd_lp2 har hw').trans (by rw [hrdi])
  have hrB0 := hrB
  simp only [Mem3, U2Cells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hmem3 : ∀ (D2' : List Handle) (dw2' : List (BitVec 32)) (ws2' : List (BitVec 64)) m,
      m ⊨ U2Cells x D2' dw2' ws2' s.regs.rsp.toBitVec ∗ lastFr R ra t s → m ⊨ Mem3 x R ra t D2' dw2' ws2' := by
    intro D2' dw2' ws2' m hm
    simp only [Mem3, U2Cells, lastFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → FrN 24 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  xrun hk
  · have hlp0 : x.st.hasLP c = false := hlpI.1 ‹_›
    xcut (.mark v D2 dw2 ws2)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, hUS, ?_⟩
      rw [hstep, UsedSpec.cut hU hw hkw hlp0, cat2_nil_right]
      exact hcl
    · refine hmem3 _ _ _ m ?_
      simp only [U2Cells, lastFr]
      rw [← h15s]
      xsep hm
  · have hbit := ‹(_ == _) = false›
    have hlp1 : x.st.hasLP c = true := by
      cases hc : x.st.hasLP c
      · exact absurd (hlpI.2 hc) (by simpa using hbit)
      · rfl
    refine wpS_callU2 (F := lastFr R ra t s) (by xtgt) hb { x with h := c, D2 := D2, dw2 := dw2, ws2 := ws2 }
      ?_ ?_ ?_ hrB0 hrL hrR hrT hwD hwS hneed harea hal0 hdf ?_ ?_
    · simp only [U2Cells, lastFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w, hw, hkw⟩, hlp1, hU, hinv1, hdict1, hwl1, hinv, hdict, hwl, hlo, hRb⟩
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hrdi
    · show c < x.h
      exact hclt
    · intro s2 D2' dw2' ws2' hpost
      obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
      xrun hk
      xcut (.mark v D2' dw2' ws2')
      · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, ⟨hpD.trans hpre', hdict', hwl', hinv'⟩, ?_⟩
        rw [hstep]
        exact Claim2.cat (hcl.prefix hpre' hinv'.nodup) hcl'
      · refine hmem3 D2' dw2' ws2' m ?_
        simp only [U2Cells, lastFr] at hm ⊢
        xsep hm
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        last_anyFr hm'⟩))

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu2_go__mark`**: the side slot of `rbp` := (`rbp`, `r13`, `r12`), the pair returned in
`rax`, `rdx` after the three pops. -/
theorem r_mark {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Node) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.mark v D2 dw2 ws2) := by
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, ⟨hpD, hdict, hwl, hinv⟩, hcl⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hlp, hU, hinv1, hdict1, hwl1, hinv0, hdict0, hwl0,
    hlo, hRb⟩, ⟨hrB, hrL, hrR, hrT, hwD, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hW : WrOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [e3] at this; exact this
  have hu := sslot_words s.regs.rbp.toBitVec
  have hul := sslot_lt s.regs.rbp.toBitVec
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hk1 : s.regs.rbx.toBitVec + sidx2 s.regs.rbp.toBitVec * 8#64 + sOff =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot s.regs.rbp.toBitVec) := by
    rw [hbxs]; exact sslot_key _ _
  have hk2 : s.regs.rbx.toBitVec + sidx2 s.regs.rbp.toBitVec * 8#64 + sOff8 =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot s.regs.rbp.toBitVec) + 8#64 := by
    rw [hbxs]; exact sslot_m1 _ _
  have hk3 : s.regs.rbx.toBitVec + sidx2 s.regs.rbp.toBitVec * 8#64 + sOff16 =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot s.regs.rbp.toBitVec) + 8#64 + 8#64 := by
    rw [hbxs]; exact sslot_m2 _ _
  have hAw1 : WrOK (s.regs.rbx.toBitVec + sidx2 s.regs.rbp.toBitVec * 8#64 + sOff) 8 := by
    rw [hk1]
    refine hwS.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hAw2 : WrOK (s.regs.rbx.toBitVec + sidx2 s.regs.rbp.toBitVec * 8#64 + sOff8) 8 := by
    rw [hk2]
    refine hwS.within ?_
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hAw3 : WrOK (s.regs.rbx.toBitVec + sidx2 s.regs.rbp.toBitVec * 8#64 + sOff16) 8 := by
    rw [hk3]
    refine hwS.within ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hJ32 : (32 * sslot s.regs.rbp.toBitVec) % 32 = 0 := by lia
  have hJl : 32 * sslot s.regs.rbp.toBitVec / 8 + 2 < ws2.length := by rw [hwl]; lia
  have hJ8 : 32 * sslot s.regs.rbp.toBitVec / 8 = 4 * sslot s.regs.rbp.toBitVec := by lia
  simp only [Mem3, U2Cells, R2Cells]
  rw [e1, e2, e3, e0, slot_split3 (x.R + sOff) ws2 hJ32 hJl, ← hk3, ← hk2, ← hk1]
  xrun hk
  rw [sidx2_eq]
  xrun hk
  xend
  have hm2 : m ⊨ Mem3 x R ra t D2 dw2 (((ws2.set (4 * sslot s.regs.rbp.toBitVec) s.regs.rbp.toBitVec).set
      (4 * sslot s.regs.rbp.toBitVec + 1) s.regs.r13.toBitVec).set (4 * sslot s.regs.rbp.toBitVec + 2)
      s.regs.r12.toBitVec) := by
    simp only [Mem3, U2Cells, R2Cells]
    rw [e1, e2, e3, e0, ← hJ8, ← slot_join3 (x.R + sOff) ws2 hJ32 hJl, ← hk3, ← hk2, ← hk1]
    xsep hm
  have hnode : x.st.nodes[s.regs.rbp.toBitVec.toNat]? ≠ none := by
    rw [hbp]
    intro hn
    simp [Store.node?, hn] at hv
  exact u2_ret3 (by lia) (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
    ⟨hbx3, rfl, rfl, rfl, h143, h153⟩ hkept
    ⟨hpD, hdict, by simp only [List.length_set]; exact hwl,
      hinv.write (sslot s.regs.rbp.toBitVec) hnode (by rw [hbp]; exact hcl), hcl⟩ hm2

end ConLecheX86.Hand.Prove.Lpu2
