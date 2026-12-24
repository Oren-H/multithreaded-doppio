import ConLecheX86.F2.Prove.F9.PinListPass2Base
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.Prove.F9.PinLinkOk
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.Prove.F9.LpsEq
import X86WP.Rules.Call
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2Lt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F9.PinsB

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

variable [XHost]

omit [XHost] in
theorem lt_nTC_bridge (x : LArgs) : BlkMember.nTC x.d.bw x.o = ntcv x := rfl

omit [XHost] in
theorem lt_memW_bridge (x : LArgs) : ∀ i, BlkMember.memW x.d.bw x.o i = memb x i
  | 0 => rfl
  | i + 1 => by
    have ih : BlkMember.memW x.d.bw x.o i = memb x i := lt_memW_bridge x i
    have e1 : BlkMember.memW x.d.bw x.o (i + 1) = BlkMember.memW x.d.bw x.o i + 4 +
        (if BlkMember.nTC x.d.bw x.o ≤ i then
          2 * ((x.d.bw.getD (BlkMember.memW x.d.bw x.o i + 2) 0#64).toNat / 2 ^ 32) else 0) := rfl
    have e2 : memb x (i + 1) =
        memb x i + 4 + (if i < ntcv x then 0 else 2 * hi32 x.d.bw (memb x i + 2)) := rfl
    rw [e1, e2, ih, lt_nTC_bridge, hi32_eq]
    by_cases h : ntcv x ≤ i
    · have h1 : ¬ i < ntcv x := by lia
      simp only [h, h1, ↓reduceIte]
    · have h1 : i < ntcv x := by lia
      simp only [h, h1, ↓reduceIte]

/-! ## The first record with a given name -/

/-! ## What the views give about member `i` and pin record `i` -/

/-- The three lists have `x.n` entries (the header's counts, which PASS 1 checked). -/
theorem lt_facts_len {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    x.block.length = x.n ∧ x.blk.length = x.n ∧ x.pins.length = x.n := by
  obtain ⟨nT, nC, nR, eT, eC, eR, hlen, -⟩ := blockAt_facts h.blockAt
  have hT : cntT (hw x) = nT := eT
  have hC : cntC (hw x) = nC := eC
  have hR : cntR (hw x) = nR := eR
  have hntcv : ntcv x = cntT (hw x) + cntC (hw x) := rfl
  have hbl : x.block.length = x.n := by have := h.cnt; lia
  exact ⟨hbl, by rw [mapM_some_length h.dec, hbl], recsG_length h.recs⟩

/-- **Member `i` as both callees want it**: the word index of its level-parameter list, the list itself as a
`LpsAt` of BLOCK's whole word list, the handles' decode, and that the walk reads inside BLOCK. -/
theorem lt_mem_view {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    LpsAt x.d.bw x.d.bw.length (Lv x i) (lpsL x.d.bw (Lv x i)) ∧
      (∃ l : List Name, x.st.decNs (lpsL x.d.bw (Lv x i)) = some l) ∧
      memb x i + 4 ≤ x.d.bw.length := by
  obtain ⟨nT, nC, nR, eT, eC, eR, hlen, hM⟩ := blockAt_facts h.blockAt
  have hT : cntT (hw x) = nT := eT
  have hC : cntC (hw x) = nC := eC
  have hR : cntR (hw x) = nR := eR
  have hntcv : ntcv x = cntT (hw x) + cntC (hw x) := rfl
  obtain ⟨hbl, -, -⟩ := lt_facts_len h
  have hib : i < x.block.length := by lia
  obtain ⟨hmi, -⟩ := hM i hib
  have hntc : nT + nC = ntcv x := by lia
  have hmi' : MemberAt x.d.bw x.d.top (memb x i) x.block[i] := by
    rw [hntc] at hmi; exact hmi
  obtain ⟨hib2, hci⟩ := mapM_get h.dec hib
  obtain ⟨-, hdl, hdt⟩ := decCV_iff.mp (decCI_cv hci)
  obtain ⟨-, hlps, -⟩ := memberCV hmi' (decodeE_lt h.wf hdt)
  have hle := lpsL_of hlps
  have p1 : LpsAt x.d.bw x.d.bw.length (Lv x i) (lpsL x.d.bw (Lv x i)) := by
    show LpsAt x.d.bw x.d.bw.length (hi32 x.d.bw (memb x i + 1))
      (lpsL x.d.bw (hi32 x.d.bw (memb x i + 1)))
    rw [hle]
    exact PinLinkOk.LpsAt.widen hlps h.tle
  have p2 : x.st.decNs (lpsL x.d.bw (Lv x i)) =
      some (x.blk[i]'hib2).toConstantVal.levelParams := by
    show x.st.decNs (lpsL x.d.bw (hi32 x.d.bw (memb x i + 1))) = _
    rw [hle]; exact hdl
  have p3 : memb x i + 4 ≤ x.d.bw.length := by
    have := (BlkMember.blockAt_reads h.blockAt h.tle (Nat.le_refl x.block.length)).2 i hib
    rwa [lt_memW_bridge] at this
  exact ⟨p1, ⟨_, p2⟩, p3⟩

/-- **Pin record `i` as `pin_link_ok` wants it**: its name slots are in the H area and decode. -/
theorem lt_pin_view {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    PinLinkOk.PinLpsAt x.hs (recBase (x.r0 + i)) (pinLps x.hs (recBase (x.r0 + i))) ∧
      (∃ l : List Name, x.st.decNs (pinLps x.hs (recBase (x.r0 + i))) = some l) ∧
      recBase (x.r0 + i) + 2 ≤ x.hs.length := by
  obtain ⟨-, -, hpl⟩ := lt_facts_len h
  have hip : i < x.pins.length := by lia
  have hrec : recG gH (recBase (x.r0 + i)) = some x.pins[i] :=
    recsG_get h.recs (List.getElem?_eq_getElem hip)
  have hpa := pinAt_get h.pins h.recs i hip
  have hcnt : (pinLps x.hs (recBase (x.r0 + i))).length = sl x.hs (recBase (x.r0 + i) + 3) := by
    simp only [pinLps, List.length_map, List.length_range]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨_, hpa.lps⟩, ?_⟩
  ·
    rw [hcnt]
    obtain ⟨-, -, h3, hl⟩ := recG_cv hrec
    have hlen : x.hs.length = cBIH := h.pins.1
    have h3' : sl x.hs (recBase (x.r0 + i) + 3) = x.pins[i].toConstantVal.levelParams.length :=
      h.pins.raw h3
    have hb3 : recBase (x.r0 + i) + 3 < cBIH := by
      rw [gR_eq, rdS_eq] at h3
      by_cases hlt : recBase (x.r0 + i) + 3 < cBIH
      · exact hlt
      · simp only [hlt, ↓reduceIte] at h3
        cases h3
    rw [h3', hlen]
    rcases hz : x.pins[i].toConstantVal.levelParams.length with _ | p
    · lia
    · have hx : x.pins[i].toConstantVal.levelParams[p]? =
          some (x.pins[i].toConstantVal.levelParams[p]'(by lia)) := List.getElem?_eq_getElem _
      have h4 := BasisHitAt.gN_lt (hl p _ hx)
      lia
  · rw [hcnt]; rfl
  · intro q hq
    rw [hcnt] at hq
    show (x.hs.getD (recBase (x.r0 + i) + 4 + q) 0#32).toNat = _
    simp only [pinLps, List.getElem_map, List.getElem_range]
    rfl
  ·
    obtain ⟨hn, -, -, -⟩ := recG_cv hrec
    have hlen : x.hs.length = cBIH := h.pins.1
    have := BasisHitAt.gN_lt hn
    lia

theorem lt_ruleLink_eq_linkM {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i c j : Nat}
    (hi : i < x.n) (hc : c < x.n)
    (hf : findT x.hs x.r0 x.n (sl x.hs (recBase (x.r0 + i) + 10 + 8 * j)) = some c) :
    ruleLinkM x j i = PinLinkOk.linkM (lpsL x.d.bw (Lv x c)) (lpsL x.d.bw (Lv x i))
      (pinLps x.hs (recBase (x.r0 + i))) (pinLps x.hs (recBase (x.r0 + c))) := by
  obtain ⟨-, ⟨R', hR⟩, -⟩ := lt_mem_view h hi
  obtain ⟨-, ⟨Rp', hRp⟩, -⟩ := lt_pin_view h hi
  obtain ⟨-, ⟨C', hC⟩, -⟩ := lt_mem_view h hc
  obtain ⟨-, ⟨Cp', hCp⟩, -⟩ := lt_pin_view h hc
  rw [PinLinkOk.linkM_eq_pinLinkOk h.wf hR hRp hC hCp]
  simp only [ruleLinkM, hf]
  exact pinLinkM_eq hR hRp hC hCp

omit [XHost] in
/-- No record has the rule's constructor name: the rule's check is false. -/
theorem lt_ruleLink_of_none {x : LArgs} {i j : Nat}
    (hf : findT x.hs x.r0 x.n (sl x.hs (recBase (x.r0 + i) + 10 + 8 * j)) = none) :
    ruleLinkM x j i = false := by
  simp only [ruleLinkM, hf]

/-- One rule of a REC member fails: the member's links fail. -/
theorem lt_linkOk_of_rule_false {x : LArgs} {i j : Nat} (hge : ntcv x ≤ i) (hj : j < nRv x i)
    (hr : ruleLinkM x j i = false) :
    linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = false := by
  rw [linkOkM_rec hge]
  cases hA : (List.range (nRv x i)).all (fun q => ruleLinkM x q i) with
  | false => rfl
  | true =>
    rw [all_range_iff] at hA
    rw [hA j hj] at hr
    cases hr

/-! ## Opening the frame's existential -/

/-! ## Address arithmetic of the two reads -/

omit [XHost] in
/-- The name slot of pin record `r0 + q`, from `rsi = P` and `rax = 128 q`. -/
theorem lt_addr_name (x : LArgs) (q : Nat) :
    Pb x + BitVec.ofNat 64 (128 * q) + 4#64 =
      x.S + 8192#64 + BitVec.ofNat 64 (4 * (recBase (x.r0 + q) + 1)) := by
  simp only [Pb]
  rw [BasisHitAt.recBase_add]
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The first slot of pin record `r0 + q`, from `rsi = P` and `rcx = 128 q`. -/
theorem lt_addr_rec (x : LArgs) (q : Nat) :
    BitVec.ofNat 64 (128 * q) + Pb x = x.S + 8192#64 + BitVec.ofNat 64 (4 * recBase (x.r0 + q)) := by
  simp only [Pb]
  rw [BasisHitAt.recBase_add, BitVec.add_assoc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem lt_addr_rec' (x : LArgs) (q : Nat) :
    Pb x + BitVec.ofNat 64 (128 * q) = x.S + 8192#64 + BitVec.ofNat 64 (4 * recBase (x.r0 + q)) := by
  rw [BitVec.add_comm]
  exact lt_addr_rec x q

/-- The header word of the block is inside BLOCK's word list (`BlockAt` puts the members above it, `Facts2.tle`
keeps `top` inside the list). -/
theorem lt_o_lt {x : LArgs} {t s : MachineData} (h : Facts2 x t s) : x.o < x.d.bw.length := by
  obtain ⟨nT, nC, nR, -, -, -, -, -, -, hle, -⟩ := h.blockAt
  have := h.tle
  lia

/-- **`Facts2` carries over a step that leaves `rsp`, `r14`, `r15` and `df` alone.** It reads the state only
through those four and the four fields of `Kept`, but it is a structure indexed by the whole state, so a state
with another memory or another flag word needs its fields rebuilt one by one. -/
theorem lt_facts_at {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {s' : MachineData}
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hkept : Kept t s') :
    Facts2 x t s' :=
  ⟨by rw [hrsp]; exact h.rsp, by rw [h14]; exact h.r14, by rw [h15]; exact h.r15,
    by rw [hdf]; exact h.df, hkept, h.cnt, h.pass1, h.blockAt, h.dec, h.recs, h.wf, h.pins, h.tle,
    h.blen, h.n16, h.stk, h.slack, h.area, h.al, h.t14, h.t15, h.accB, h.accBB, h.accBlk, h.accH,
    h.accLim⟩

/-! ## The region -/

set_option maxHeartbeats 2000000 in
theorem lt_retX {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {j lp0 tt : BitVec 64}
    (hlo : x.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if pinListOk x.blk x.pins then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ (LCells x (t.regs.rsp.toBitVec - 120#64) ∗ R)) :
    pinListX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [BitVec.sub_zero] at hm ⊢
  have hm' : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ LCells x (t.regs.rsp.toBitVec - 120#64)) ∗ R) := by
    rw [memRegion_zero, emp_sepConj]
    refine Satisfies.mono ?_ hm
    xent
  refine Satisfies.mono ?_ hm'
  exact sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (entails_refl _) (sepConj_mono_left (lcells_close j lp0 tt hlo)))

set_option maxRecDepth 4000 in
theorem lt_no {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.PinList.code k) {x : LArgs} {R : SepProp} {ra : Int64}
    {t st : MachineData} {T : MachineState → Prop} (hT : ∀ q, pinListX.Outcome 0 x R ra t q → T q)
    {P : SepProp} {j lp0 tt : BitVec 64} (hP : P ⊢ M2 x R ra t st.regs.rsp.toBitVec j lp0 tt)
    (hsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64) (hlo : x.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat)
    (hrd : RdOK (st.regs.rsp.toBitVec + 88#64) 40) (hdf : st.df = false) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hkept : Kept t st) (hans : pinListOk x.blk x.pins = false) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "pin_list_ok__no") st (SepProp.Satisfies P) := by
  have e : t.regs.rsp.toBitVec = st.regs.rsp.toBitVec + 120#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have r1 : RdOK (st.regs.rsp.toBitVec + 96#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r2 : RdOK (st.regs.rsp.toBitVec + 104#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r3 : RdOK (st.regs.rsp.toBitVec + 112#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r4 : RdOK (st.regs.rsp.toBitVec + 120#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r0 : RdOK (st.regs.rsp.toBitVec + 88#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨L, hL⟩ : ∃ L, LCells x st.regs.rsp.toBitVec = L := ⟨_, rfl⟩
  simp only [M2, Frame] at hP
  rw [hL, e] at hP
  refine fun m hm => ?_
  revert m
  suffices h : X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "pin_list_ok__no") st (SepProp.Satisfies _)
    from fun m hm => h m (Satisfies.mono hP hm)
  clear hP
  xrun hk
  refine exit_runs fun m hm => X86WP.Runs.done (hT _ ?_)
  refine lt_retX (j := j) (lp0 := lp0) (tt := tt) hlo ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ ?_
  · show st.regs.rsp.toBitVec + 128#64 = _
    rw [e, BitVec.add_assoc]; rfl
  · show (0#64 : BitVec 64) = _
    simp [hans]
  · rw [← hsp, hL, e]
    simp only [Frame]
    exact hm

end ConLecheX86.F2.Prove.F9.PinList
