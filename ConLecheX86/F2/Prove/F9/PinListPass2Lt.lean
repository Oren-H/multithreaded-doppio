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
    · have h1 : ¬ i < ntcv x := by omega
      simp only [h, h1, ↓reduceIte]
    · have h1 : i < ntcv x := by omega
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
  have hbl : x.block.length = x.n := by have := h.cnt; omega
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
  have hib : i < x.block.length := by omega
  obtain ⟨hmi, -⟩ := hM i hib
  have hntc : nT + nC = ntcv x := by omega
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
  have hip : i < x.pins.length := by omega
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
    · omega
    · have hx : x.pins[i].toConstantVal.levelParams[p]? =
          some (x.pins[i].toConstantVal.levelParams[p]'(by omega)) := List.getElem?_eq_getElem _
      have h4 := BasisHitAt.gN_lt (hl p _ hx)
      omega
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
    omega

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
  omega

omit [XHost] in
/-- The first slot of pin record `r0 + q`, from `rsi = P` and `rcx = 128 q`. -/
theorem lt_addr_rec (x : LArgs) (q : Nat) :
    BitVec.ofNat 64 (128 * q) + Pb x = x.S + 8192#64 + BitVec.ofNat 64 (4 * recBase (x.r0 + q)) := by
  simp only [Pb]
  rw [BasisHitAt.recBase_add, BitVec.add_assoc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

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
  omega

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
  apply sysv_ret_mem (by omega)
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
set_option maxHeartbeats 4000000 in
theorem r_lt {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k)
    (hL : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hE : (Exh.exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts2 x R ra t).Region (pinListX.Outcome 0 x R ra t) (.lt j) := by
  have hBM := BlkMember.blk_member_meets hk
  have hPL := PinLinkOk.pin_link_ok_meets hk
  rw [code_in_text] at hk
  replace hk := hk.append_left
  xenter hk
  obtain ⟨lp0, ⟨hF, hlp0, hbx, h12, hbpn, hdone⟩, hbplt, hbpge, hjlt, hrules, hdi, hsi, hcxle, hqs⟩ := hpre
  clear hmem
  refine ConLecheX86.Prove.F9.PinList.lt_wpS_openTop (fun tt => ?_)
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64 := hF.rsp
  obtain ⟨hrdS, hwrS⟩ := hF.area.guard hF.stk
  have hea : t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 := by
    rw [hsp]; bv_omega
  rw [hea] at hrdS hwrS
  have haccH := hF.accH
  have haccBlk := hF.accBlk
  have haccBB := hF.accBB
  have h14 := hF.r14
  simp only [M2, Frame, LCells]
  have hr14 : s.regs.r14 = t.regs.r14 := UInt64.toBitVec_inj.mp (by rw [hF.r14, hF.t14])
  have hr15 : s.regs.r15 = t.regs.r15 := UInt64.toBitVec_inj.mp (by rw [hF.r15, hF.t15])
  have hn64 : x.n < 2 ^ 64 := by have := hF.n16; omega
  xrun hk
  ·
    have hne : (s.regs.rcx.toBitVec == BitVec.ofNat 64 x.n) = false := by assumption
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    have hq : s.regs.rcx.toBitVec.toNat < x.n := by
      have := BlkMember.ne_ofNat hn64 hne; omega
    have hmul : s.regs.rcx.toBitVec * 128#64 =
        BitVec.ofNat 64 (128 * s.regs.rcx.toBitVec.toNat) :=
      ConLecheX86.Prove.F9.PinList.lt_mul128 _ (by have := hF.n16; omega)
    obtain ⟨-, -, hhb⟩ := lt_pin_view hF hq
    have rP : X86WP.MemRd
        (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j)
          (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt))
        (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 128#64 + 4#64) .W32
        (x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32) :=
      BasisHitAt.rd_slot (a := x.S + 8192#64) (vs := x.hs)
        (by simp only [M2, Frame, LCells, HCells]; xent)
        (by rw [hsi, hmul]; exact lt_addr_name x _) (by omega)
    have aP : X86WP.RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 128#64 + 4#64) 4 := by
      rw [hsi, hmul, lt_addr_name]
      exact haccH.sub _ 4 (by omega)
    xrun hk
    ·
      have hnm0 : (BitVec.setWidth 32 s.regs.rdi.toBitVec ==
          x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32) = false := by assumption
      rw [hdi, ConLecheX86.Prove.F9.PinList.lt_name_cmp _ _ (sl_lt _ _)] at hnm0
      have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      xcut (.lt j)
      · refine ⟨lp0, ⟨lt_facts_at hF rfl rfl rfl rfl hF.kept, hlp0, hbx, h12, hbpn, hdone⟩,
          hbplt, hbpge, hjlt, hrules, hdi, hsi, ?_, ?_⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat ≤ x.n
          omega
        · show ∀ q, q < (s.regs.rcx.toBitVec + 1#64).toNat → _
          rw [hcx1]
          intro q hqq
          rcases Nat.lt_or_ge q s.regs.rcx.toBitVec.toNat with h | h
          · exact hqs q h
          · have hqe : q = s.regs.rcx.toBitVec.toNat := by omega
            rw [hqe]
            exact hnm0
      · refine m2_intro1 (tt := tt) ?_
        simp only [M2, Frame, LCells]
        xsep hm
      · show meas2 x (.lt j) _ < meas2 x (.lt j) s
        simp only [meas2]
        show _ + (x.n - (s.regs.rcx.toBitVec + 1#64).toNat) < _ + (x.n - s.regs.rcx.toBitVec.toNat)
        rw [hcx1]
        omega
    ·
      have hhit0 : BitVec.setWidth 32 s.regs.rdi.toBitVec =
          x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32 := by assumption
      have hhit : (sl x.hs (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) ==
          sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) = true := by
        have hb : (BitVec.setWidth 32 s.regs.rdi.toBitVec ==
            x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32) = true :=
          beq_iff_eq.mpr hhit0
        rw [hdi, ConLecheX86.Prove.F9.PinList.lt_name_cmp _ _ (sl_lt _ _)] at hb
        exact hb
      have hfs : findT x.hs x.r0 x.n
          (sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) =
            some s.regs.rcx.toBitVec.toNat := ConLecheX86.Prove.F9.PinList.lt_findT_some hq hhit hqs
      have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by
        have h1 := hF.stk
        rw [hsp]
        bv_omega
      have hw8 : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwrS.within (by bv_omega)
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 hlo8]
      xcallHe hBM with (⟨x.d.bb, x.d.bw, x.o, s.regs.rcx.toBitVec.toNat⟩ : BlkMember.Args)
        (frame := FB)
      case hd => decide
      case hmem =>
        simp only [BlkMember.blkMemberC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          DeclCells, HCells]
        rw [memRegion_zero]
        xnormt
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        exact facts2_align hF
      case hdf => exact hF.df
      case hargs =>
        simp only [BlkMember.blkMemberC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨rfl, ConLecheX86.Prove.F9.PinList.lt_ofNat_toNat _, lt_o_lt hF, fun i hi => ?_, by have := hF.blen; omega⟩
        rw [lt_memW_bridge]
        exact (lt_mem_view hF (by omega)).2.2
      case hacc =>
        simp only [BlkMember.blkMemberC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact haccBlk
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
        · exact X86WP.RdOK.of_wr hw8
        · exact hw8
      case hend => intro _ _ _ h _; exact h.elim
      case hret =>
        intro s1 hres1
        simp only [BlkMember.blkMemberC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
          Reg64s.set64] at hres1 ⊢
        obtain ⟨hax, -⟩ := hres1
        rw [lt_memW_bridge] at hax
        rw [memRegion_zero, emp_sepConj]
        have hmbq := (lt_mem_view hF hq).2.2
        have hmbp := (lt_mem_view hF hbplt).2.2
        have hblen := hF.blen
        have aQ : X86WP.RdOK (s1.regs.rax.toBitVec + 12#64) 4 := by
          rw [hax, ConLecheX86.Prove.F9.PinList.lt_rd12]
          exact haccBlk.sub _ 4 (by omega)
        have aB : X86WP.RdOK (s.regs.rbx.toBitVec + 12#64) 4 := by
          rw [hbx, ConLecheX86.Prove.F9.PinList.lt_rd12]
          exact haccBlk.sub _ 4 (by omega)
        refine ConLecheX86.Prove.F9.PinList.lt_with_hi (a := x.d.bb) (ws := x.d.bw)
          (j := memb x s.regs.rcx.toBitVec.toNat + 1) (ea := s1.regs.rax.toBitVec + 12#64)
          (F := ?FQ) ?hQ (by rw [hax]; exact ConLecheX86.Prove.F9.PinList.lt_addr_lv _ _) (by omega) (fun rQ => ?_)
        case hQ => xent
        refine ConLecheX86.Prove.F9.PinList.lt_with_hi (a := x.d.bb) (ws := x.d.bw)
          (j := memb x s.regs.rbp.toBitVec.toNat + 1) (ea := s.regs.rbx.toBitVec + 12#64)
          (F := ?FB2) ?hB (by rw [hbx]; exact ConLecheX86.Prove.F9.PinList.lt_addr_lv _ _) (by omega) (fun rB => ?_)
        case hB => xent
        have aBB : X86WP.RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [h14]; exact haccBB
        refine ConLecheX86.Prove.F9.PinList.lt_with_cell (a := x.S + 1112#64) (v := x.d.bb)
          (ea := s.regs.r14.toBitVec + 1112#64) (F := ?FS) ?hS (by rw [h14]) (fun rS => ?_)
        case hS => xent
        xrun hk
        have hLq := lt_mem_view hF hq
        have hLp := lt_mem_view hF hbplt
        have hPq := lt_pin_view hF hq
        have hPp := lt_pin_view hF hbplt
        xcallHe hPL with (⟨x.d.bb, x.d.bw, Lv x s.regs.rcx.toBitVec.toNat,
            Lv x s.regs.rbp.toBitVec.toNat, x.S, x.hs,
            recBase (x.r0 + s.regs.rbp.toBitVec.toNat), recBase (x.r0 + s.regs.rcx.toBitVec.toNat),
            lpsL x.d.bw (Lv x s.regs.rcx.toBitVec.toNat),
            lpsL x.d.bw (Lv x s.regs.rbp.toBitVec.toNat),
            pinLps x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat)),
            pinLps x.hs (recBase (x.r0 + s.regs.rcx.toBitVec.toNat))⟩ : PinLinkOk.Args)
          (frame := FP)
        case hd => decide
        case hmem =>
          simp only [PinLinkOk.pinLinkOkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero]
          xnormt
          xent
        case hal =>
          show s.regs.rsp.toBitVec.toNat % 16 = 0
          exact facts2_align hF
        case hdf => rfl
        case hargs =>
          simp only [PinLinkOk.pinLinkOkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨?_, ?_, ?_, ?_, hLq.1, hLp.1, hPp.1, hPq.1⟩
          ·
            simp only [Lv]
            rw [ConLecheX86.Prove.F9.PinList.lt_sw_hi, ConLecheX86.Prove.F9.PinList.lt_scale8]
          ·
            simp only [Lv]
            rw [ConLecheX86.Prove.F9.PinList.lt_sw_hi, ConLecheX86.Prove.F9.PinList.lt_scale8]
          ·
            rw [h12]
            exact lt_addr_rec' x _
          ·
            rw [hmul]
            exact lt_addr_rec' x _
        case hacc =>
          simp only [PinLinkOk.pinLinkOkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨haccBlk, haccH⟩
        case hstk =>
          show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
          · exact X86WP.RdOK.of_wr hw8
          · exact hw8
        case hend => intro _ _ _ h _; exact h.elim
        case hret =>
          intro s2 hres2
          simp only [PinLinkOk.pinLinkOkC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres2 ⊢
          obtain ⟨hax2, -⟩ := hres2
          rw [memRegion_zero, emp_sepConj]
          have hlink : ruleLinkM x j s.regs.rbp.toBitVec.toNat =
              PinLinkOk.linkM (lpsL x.d.bw (Lv x s.regs.rcx.toBitVec.toNat))
                (lpsL x.d.bw (Lv x s.regs.rbp.toBitVec.toNat))
                (pinLps x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat)))
                (pinLps x.hs (recBase (x.r0 + s.regs.rcx.toBitVec.toNat))) :=
            lt_ruleLink_eq_linkM hF hbplt hq hfs
          rw [← hlink] at hax2
          xrun hk
          ·
            have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
            have hrt : ruleLinkM x j s.regs.rbp.toBitVec.toNat = true := by
              cases hr : ruleLinkM x j s.regs.rbp.toBitVec.toNat with
              | true => rfl
              | false =>
                rw [hr] at hax2
                rw [hax2] at hnz
                simp at hnz
            xrun hk
            xcut (.lr (j + 1))
            · refine ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
                ⟨lt_facts_at hF rfl rfl rfl (by first | rfl | exact hF.df.symm) hF.kept, rfl, hbx,
                  h12, hbpn, hdone⟩,
                hbplt, hbpge, (by omega), fun q hqq => ?_⟩
              rcases Nat.lt_or_ge q j with h | h
              · exact hrules q h
              · rw [show q = j by omega]; exact hrt
            · refine m2_intro1 (tt := s.regs.rcx.toBitVec) ?_
              simp only [M2, Frame, LCells, DeclCells, HCells]
              rw [← ConLecheX86.Prove.F9.PinList.lt_j1 j, stack_split x.lo s.regs.rsp.toBitVec 8 hlo8]
              xsep hm
            · simp only [meas2]
              omega
          ·
            have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
            have hrf : ruleLinkM x j s.regs.rbp.toBitVec.toNat = false := by
              cases hr : ruleLinkM x j s.regs.rbp.toBitVec.toNat with
              | false => rfl
              | true =>
                rw [hr] at hax2
                rw [hax2] at hz
                simp at hz
            have hp2 : pass2M x.st x.d.bw x.o x.hs x.r0 x.n = false :=
              pass2_false hbplt (lt_linkOk_of_rule_false hbpge hjlt hrf)
            rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hsp]; bv_omega]
            xrun hk
            xend
            rw [show s.regs.rsp.toBitVec + 120#64 = t.regs.rsp.toBitVec from by
              rw [hsp]; bv_omega] at hm
            rw [hsp] at hm
            refine lt_retX (x := x) (t := t) (j := BitVec.ofNat 64 j)
              (lp0 := x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) (tt := s.regs.rcx.toBitVec)
              (by have := hF.stk; omega) (by bv_omega) (by first | rfl | exact hF.df)
              ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hF.kept ?_ ?_
            · have hpl : pinListOk x.blk x.pins = false := by rw [pass2_answer hF, hp2]
              show (0#64 : BitVec 64) = _
              simp [hpl]
            · simp only [Frame, LCells, DeclCells, HCells]
              rw [stack_split x.lo (t.regs.rsp.toBitVec - 120#64) 8
                (by have := hF.stk; bv_omega)]
              xsep hm
  ·
    have heq : s.regs.rcx.toBitVec = BitVec.ofNat 64 x.n := by assumption
    have hcn : s.regs.rcx.toBitVec.toNat = x.n := BlkMember.eq_ofNat hn64 heq
    have hfn : findT x.hs x.r0 x.n
        (sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) = none :=
      ConLecheX86.Prove.F9.PinList.lt_findT_none (fun q hq => hqs q (by omega))
    have hp2 : pass2M x.st x.d.bw x.o x.hs x.r0 x.n = false :=
      pass2_false hbplt (lt_linkOk_of_rule_false hbpge hjlt (lt_ruleLink_of_none hfn))
    rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hsp]; bv_omega]
    xrun hk
    xend
    rw [show s.regs.rsp.toBitVec + 120#64 = t.regs.rsp.toBitVec from by rw [hsp]; bv_omega] at hm
    rw [hsp] at hm
    refine lt_retX (x := x) (t := t) (j := BitVec.ofNat 64 j)
      (lp0 := x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) (tt := tt)
      (by have := hF.stk; omega) (by bv_omega) hF.df
      ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hF.kept ?_ ?_
    · have hpl : pinListOk x.blk x.pins = false := by rw [pass2_answer hF, hp2]
      show (0#64 : BitVec 64) = _
      simp [hpl]
    · simp only [Frame, LCells]
      xsep hm

end ConLecheX86.F2.Prove.F9.PinList
