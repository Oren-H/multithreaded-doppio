import ConLecheX86.F2.Prove.F5.HasLooseBVarCuts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.Prove (Store.fld)

open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit rd_unit0 rd_pair rd_high16 acc_unit acc_unit0)
namespace ConLecheX86.F2.Prove.F5.HLB

variable [XHost]

omit [XHost] in
theorem split40 {lo T : BitVec 64} (h : lo.toNat + 40 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
      memRegion lo ((T - 40#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e32 : (T - 32#64).toNat = T.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : T - 24#64 - 8#64 = T - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : T - 32#64 - 8#64 = T - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split24 (by lia), split8 (r := T - 24#64) (by lia), e1, split8 (r := T - 32#64) (by lia), e2]

omit [XHost] in
/-- `words_slot` read backwards at the written slot: the second word is `lo + 2 ^ 32 * hi`. -/
theorem words_slot_set (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) (h : J + 1 < ws.length)
    (K : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₆₄* ws.take J) ∗ ((a + BitVec.ofNat 64 (8 * J)) ↦₆₄ K) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 8#64) ↦₃₂ lo) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 12#64) ↦₃₂ hi) ∗
      ((a + BitVec.ofNat 64 (8 * J) + 16#64) ↦₆₄* ws.drop (J + 1 + 1))) =
      (a ↦₆₄* ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)))) := by
  have hl : J + 1 < ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat))).length := by
    simp only [List.length_set]; lia
  rw [words_slot a _ J hl]
  have hlo : (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)).extractLsb' 0 32 = lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    have := lo.isLt; have := hi.isLt
    lia
  have hhi : (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)).extractLsb' 32 32 = hi := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := lo.isLt; have := hi.isLt
    lia
  have ht : ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat))).take J = ws.take J := by
    have h1 : (ws.take J).length ≤ J := by simp only [List.length_take]; lia
    rw [List.take_set, List.take_set, List.set_eq_of_length_le h1,
      List.set_eq_of_length_le (show (ws.take J).length ≤ J + 1 by lia)]
  have hd : ((ws.set J K).set (J + 1) (BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat))).drop (J + 1 + 1) =
      ws.drop (J + 1 + 1) := by
    rw [List.drop_set, ite_eq_left_of_eq_true _ _ (eq_true (by lia)), List.drop_set, ite_eq_left_of_eq_true _ _ (eq_true (by lia))]
  simp only [List.getElem_set_self, List.getElem_set_ne (show J + 1 ≠ J by lia), hlo, hhi, ht, hd]

omit [XHost] in
/-- The key word as a number: the handle in the low half, the window base in the high half. -/
theorem key_toNat (t : MachineData) (hdi32 : t.regs.rdi.toBitVec >>> 32 = 0#64)
    (hdx32 : t.regs.rdx.toBitVec.toNat < 2 ^ 32) :
    (lbvKeyOf t).toNat = t.regs.rdx.toBitVec.toNat + 2 ^ 32 * t.regs.rdi.toBitVec.toNat := by
  have hdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by
    have e := congrArg BitVec.toNat hdi32
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at e
    have := Nat.lt_of_div_eq_zero (by decide : 0 < 2 ^ 32) e
    lia
  simp only [lbvKeyOf, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have e1 : t.regs.rdi.toBitVec.toNat * 2 ^ 32 % 2 ^ 64 = t.regs.rdi.toBitVec.toNat * 2 ^ 32 := by
    apply Nat.mod_eq_of_lt; lia
  have e2 : t.regs.rdx.toBitVec.toNat % 2 ^ 32 % 2 ^ 64 = t.regs.rdx.toBitVec.toNat := by lia
  rw [e1, e2, X86WP.Heap.lor_eq_add' 32 (by rw [Nat.mul_mod_left]) hdx32]
  lia

/-- `m_ret` with the table handed back as `ws'`: the miss writes one slot, so the words it returns are the
written ones, and the witness of `post`'s existential is those. -/
theorem m_ret_new {n : Nat} {x : LbvArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool)
    (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hb : goModel x.st t = some b) (hres : st.regs.rax.toBitVec.toNat = b.toNat)
    (hlen : ws'.length = lbvWords) (hliok : LbvImg.OK ⟨x.li.base, ws'⟩ x.st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          LbvImg.cells ⟨x.li.base, ws'⟩ t.regs.r14.toBitVec) ∗ R)) :
    (goMBelow n).Outcome 0 x R ra t ⟨st, ra⟩ :=
  m_ret (n := n) (x := { x with li := ⟨x.li.base, ws'⟩ }) b hrsp hdf hsaved hkept hb hres hlen hliok hm

inductive OCut | out (ws : List (BitVec 64)) (b : Bool)

def OPre (x : LbvArgs) (t : MachineData) (ws : List (BitVec 64)) (b : Bool) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.r12 = t.regs.rsi ∧ s.regs.r13 = t.regs.r13 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rax.toBitVec.toNat = b.toNat ∧ goModel x.st t = some b ∧
  ws.length = lbvWords ∧ LbvImg.OK ⟨x.li.base, ws⟩ x.st ∧ RdOK s.regs.rsp.toBitVec 48

def ocuts (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts OCut where
  lab
    | .out _ _ => "has_loose_bvar_in_go_m__out"
  pre
    | .out ws b => fun s => OPre x t ws b s
  mem
    | .out ws _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ lbvKeyOf t) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄
          (x.li.base + BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat)))) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          ((s.regs.r14.toBitVec + 1488#64) ↦₆₄ x.li.base) ∗ (x.li.base ↦₆₄* ws)) ∗ R)
  meas
    | _ => fun _ => 0

theorem m_out {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LbvArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hdi32 : t.regs.rdi.toBitVec >>> 32 = 0#64) (hdx32 : t.regs.rdx.toBitVec.toNat < 2 ^ 32)
    (hsi32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32) (hlive : (x.st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) (hlw : WrOK x.li.base (8 * lbvWords))
    (ws : List (BitVec 64)) (b : Bool) :
    (ocuts x R ra t).Region ((goMBelow (n + 1)).Outcome 0 x R ra t) (.out ws b) := by
  xenter hk
  obtain ⟨hT, h12, h13, h14, h15, hdf, hkept, hrax, hb, hlen, hok, hrd⟩ := hpre
  have hslot : 2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat < ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt ((lbvKeyOf t).toNat * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    lia
  have hslot1 : 2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat + 1 < ws.length := by
    rw [hlen]
    simp only [ConLecheX86.Model.hcTop, lbvWords, lbvSlots, Nat.shiftRight_eq_div_pow]
    have hlt := Nat.mod_lt ((lbvKeyOf t).toNat * ConLecheX86.Model.hcBin) (show 0 < 2 ^ 64 by decide)
    lia
  generalize hJ : ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat = J at hslot hslot1 ⊢
  clear hJ
  have hJ22 : J < 2 ^ 22 := by
    rw [hlen] at hslot1; simp only [lbvWords, lbvSlots] at hslot1; lia
  have hwA : WrOK (x.li.base + BitVec.ofNat 64 (8 * (2 * J))) 16 := by
    apply hlw.within
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    simp only [lbvWords, lbvSlots]
    lia
  rw [words_slot x.li.base ws (2 * J) hslot1]
  generalize hA : x.li.base + BitVec.ofNat 64 (8 * (2 * J)) = A at hwA ⊢
  clear hlw
  xrun hk
  subst hA
  refine exit_end (fun m hm => ?_)
  have hK := key_toNat t hdi32 hdx32
  have hdi : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by
    have e := congrArg BitVec.toNat hdi32
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at e
    have := Nat.lt_of_div_eq_zero (by decide : 0 < 2 ^ 32) e
    lia
  have hbl : b.toNat ≤ 1 := by cases b <;> decide
  have hlo32 : (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat = t.regs.rsi.toBitVec.toNat := by
    rw [h12, BitVec.toNat_setWidth]; lia
  have hhi32 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, hrax]; lia
  refine m_ret_new (n := n + 1) b ((ws.set (2 * J) (lbvKeyOf t)).set (2 * J + 1)
    (BitVec.ofNat 64 ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
      2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat))) ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept hb
    hrax (lbv_length_setSlot (li := ⟨x.li.base, ws⟩) hlen) (lbvOK_setSlot (li := ⟨x.li.base, ws⟩) hok ?_) ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · intro e c w a hcl _ _
    have e0 : ((ws.set (2 * J) (lbvKeyOf t)).set (2 * J + 1) (BitVec.ofNat 64
        ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
          2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat)))[2 * J]? = some (lbvKeyOf t) := by
      rw [List.getElem?_set_ne (by lia), List.getElem?_set_self hslot]
    have e1 : ((ws.set (2 * J) (lbvKeyOf t)).set (2 * J + 1) (BitVec.ofNat 64
        ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
          2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat)))[2 * J + 1]? = some (BitVec.ofNat 64
        ((BitVec.setWidth 32 s.regs.r12.toBitVec).toNat +
          2 ^ 32 * (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat)) := by
      rw [List.getElem?_set_self (by rw [List.length_set]; exact hslot1)]
    simp only [LbvImg.claim, e0, e1, Option.some.injEq, Prod.mk.injEq] at hcl
    obtain ⟨he, hc, hw, ha⟩ := hcl
    rw [BitVec.toNat_ofNat, hlo32, hhi32] at hw ha
    rw [hK] at he hc
    have he' : e = t.regs.rdx.toBitVec.toNat := by lia
    have hc' : c = t.regs.rdi.toBitVec.toNat := by lia
    have hw' : w = t.regs.rsi.toBitVec.toNat := by lia
    have ha' : a = b.toNat := by lia
    subst he' hc' hw' ha'
    obtain ⟨v, hv⟩ := view_of_decodeE hlive
    obtain ⟨ent, hent, _⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
    refine ⟨by rw [hent]; rfl, hbl, ?_⟩
    have hb' : looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat
        t.regs.rdi.toBitVec.toNat = some b := hb
    rw [hb']
    cases b <;> rfl
  · show m ⊨ _
    simp only [LbvImg.cells, sLbvBase]
    rw [hT, ← h14, ← h15, split40 (lo := x.lo) (T := s.regs.rsp.toBitVec + 40#64) (by rw [← hT]; lia)]
    have a8 : s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a16 : s.regs.rsp.toBitVec + 40#64 - 16#64 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a24 : s.regs.rsp.toBitVec + 40#64 - 24#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a32 : s.regs.rsp.toBitVec + 40#64 - 32#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [a8, a16, a24, a32, BitVec.add_sub_cancel,
      ← words_slot_set x.li.base ws (2 * J) hslot1 (lbvKeyOf t) (BitVec.setWidth 32 s.regs.r12.toBitVec)
        (BitVec.setWidth 32 s.regs.rax.toBitVec)]
    xsep hm

theorem m_to_out {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LbvArgs) (R : SepProp) (ra : Int64)
    (t s st : MachineData) (ws : List (BitVec 64)) (b : Bool)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hsi : s.regs.rsi = t.regs.rsi)
    (hdi32 : t.regs.rdi.toBitVec >>> 32 = 0#64) (hdx32 : t.regs.rdx.toBitVec.toNat < 2 ^ 32)
    (hsi32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32) (hlive : (x.st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) (hlw : WrOK x.li.base (8 * lbvWords))
    (hrcx : s.regs.rcx.toBitVec = lbvKeyOf t) (hr9 : s.regs.r9.toBitVec = lbvSlotAddr x t)
    (hr48 : RdOK (s.regs.rsp.toBitVec - 48#64) (48 + 8))
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64) (h12 : st.regs.r12 = s.regs.rsi)
    (h13 : st.regs.r13 = s.regs.r13) (h14 : st.regs.r14 = s.regs.r14) (h15 : st.regs.r15 = s.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec.toNat = b.toNat)
    (hb : goModel x.st t = some b) (hlen : ws.length = lbvWords) (hok : LbvImg.OK ⟨x.li.base, ws⟩ x.st)
    (hm : st.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat) ∗
        ((s.regs.r14.toBitVec + 1488#64) ↦₆₄ x.li.base) ∗ (x.li.base ↦₆₄* ws) ∗
        ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r9.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    Runs (Kraken.Labels.label! "has_loose_bvar_in_go_m__out") st
      ((mcuts (n + 1) x R ra t).Tgt ((goMBelow (n + 1)).Outcome 0 x R ra t) 1) := by
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  refine Runs.mono (Cuts.runs_label (ocuts x R ra t)
    (fun i => by cases i with | out ws b => exact m_out hk n x R ra t hdi32 hdx32 hsi32 hlive hlo hlw ws b)
    (.out ws b) rfl ?_ ?_) (fun st h => Or.inl h)
  · refine ⟨?_, by rw [h12, hsi], by rw [h13, hsaved.2.2.2.1], by rw [h14, hsaved.2.2.2.2.1],
      by rw [h15, hsaved.2.2.2.2.2], hdf, hkept, hrax, hb, hlen, hok, ?_⟩
    · rw [hrsp, hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [hrsp]
      refine hr48.within ?_
      rw [show s.regs.rsp.toBitVec - 40#64 - (s.regs.rsp.toBitVec - 48#64) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      decide
  · show st.dmem ⊨ _
    have hlo' : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
      rw [← hT]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have a40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a48 : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hrsp, h14, h15, a40, a32, a24, a16, a8, split8 hlo', a48,
      show x.li.base + BitVec.ofNat 64 (8 * (2 * ConLecheX86.Model.hcTop 22 (lbvKeyOf t).toNat)) =
        s.regs.r9.toBitVec from hr9.symm, ← hrcx, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1]
    xsep hm

/-- A callee's `post` opened in a continuation: the words it hands back, with the two facts on them. -/
theorem wpS_post_open {β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : β → Prop} {P : β → SepProp}
    (h : ∀ w, φ w → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (P w ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ w, ⌜φ w⌝ ∗ P w) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists] at hm
  obtain ⟨hh, ⟨w, hx⟩, hk⟩ := hm
  have hx : (A ∗ B ∗ ((⌜φ w⌝ ∗ P w) ∗ F)).holds hh := hx
  have e : (A ∗ B ∗ ((⌜φ w⌝ ∗ P w) ∗ F)) = ⌜φ w⌝ ∗ (A ∗ B ∗ (P w ∗ F)) := by
    rw [sepConj_assoc, sepConj_left_comm B, sepConj_left_comm A]
  rw [e, pure_sepConj] at hx
  exact h w hx.1 m ⟨hh, hx.2, hk⟩

set_option maxHeartbeats 4000000 in
theorem m_miss {k : Nat} (hk : XInfixAt codeM k) (n : Nat)
    (hrec : (goMBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (mcuts (n + 1) x R ra t).Region ((goMBelow (n + 1)).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx,
    ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨hlive, hbd⟩, hsipos, hsi32⟩⟩, hn⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk, hdi32, hrcx, hr9, hg, hcut, htagM⟩ := hpre
  have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hg
  simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, MachineData.noMem]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2, ← hsp, split40 (by lia)]
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hsa (by lia)
  obtain ⟨v, hv⟩ := view_of_decodeE hlive
  obtain ⟨htag, hfl, h1, h2, h32⟩ := live_facts2 hok hv
  have hj : s.regs.rdx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e v); lia
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = s.regs.rdx.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  rw [← hdx, ← hdi] at hcut
  rw [← hdx] at htagM
  have hkid := kids_of_decodeE hlive hv
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [split8 (r := s.regs.rsp.toBitVec - 40#64) (lo := x.lo)
    (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)]
  have hdx32t : t.regs.rdx.toBitVec.toNat < 2 ^ 32 := by rw [← hdx]; exact h32
  have hsi32t : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [← hsi]; exact hsi32
  have hlivet : (x.st.decodeE t.regs.rdx.toBitVec.toNat).isSome := by rw [← hdx]; exact hlive
  have hlo48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hdi1 : (s.regs.rdi.toBitVec + 1#64).toNat = s.regs.rdi.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have htag' : Store.fld (hdrAt x.img.us s.regs.rdx.toBitVec.toNat) 0 8 = tagOf (.e v) := htag
  have e48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hul : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hjx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat < x.img.us.length := by rw [hbx]; exact hj
  xstep 9
  have a0 := acc_unit0 (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) 1 hrB (by lia) (by lia)
  refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) (us := x.img.us) (by xent) hjx) (fun g0 => ?_)
  xstep 1
  cases v with
  | app f a =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 5#32 := by
      rw [hbx]; exact tagXu htag

    obtain ⟨hcf, hca, hdf', hda⟩ := hkid
    have hcf : @LT.lt Nat instLTNat f s.regs.rdx.toBitVec.toNat := hcf
    have hca : @LT.lt Nat instLTNat a s.regs.rdx.toBitVec.toNat := hca
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := hfl
    have hf32 := lt32 hok hdf'
    have ha32 := lt32 hok hda
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1) 0#32)).toNat = f := by
      rw [hbx]; exact unit_val hw1 hf32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = a := by
      rw [hbx]; exact unit_val hw2 ha32
    obtain ⟨bf0, hbf0⟩ := Option.isSome_iff_exists.mp
      (lbi_some (st := x.st) (w := s.regs.rsi.toBitVec.toNat) f s.regs.rdi.toBitVec.toNat hdf')
    have g1a := acc_unit (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) 8 4 hrB (by lia) (by lia)
    refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) (us := x.img.us) 8 2 (by xent) rfl (by rw [hbx]; lia)) (fun g1 => ?_)
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hhi]; exact hda
      · rw [hhi]; lia
      · rw [hhi]; lia
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by lia)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hhi] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_app_or hcut hv hcf hca hbf0 hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hlo]; exact hdf'
          · rw [hlo]; lia
          · rw [hlo]; lia
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by lia)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hlo] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          refine exit_runs (fun m hm => ?_)
          refine m_to_out hk n x R ra t s _ ws2 b2 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
            hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
          iterate 6 (· rfl)
          · exact hkept
          · exact hrax2
          · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
              some b2
            rw [← hsi, ← hdx, ← hdi, lbi_app_or hcut hv hcf hca hb2 hb1, hbf1]
            all_goals rfl
          · xsep hm
  | lam ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 6#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨hc1, hc2, hd1, hd2⟩ := hkid
    have hc1 : @LT.lt Nat instLTNat ty s.regs.rdx.toBitVec.toNat := hc1
    have hc2 : @LT.lt Nat instLTNat b s.regs.rdx.toBitVec.toNat := hc2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1) 0#32)).toNat = ty := by
      rw [hbx]; exact unit_val hw1 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = b := by
      rw [hbx]; exact unit_val hw2 hb32
    have g1a := acc_unit (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) 4 4 hrB (by lia) (by lia)
    refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) (us := x.img.us) 4 1 (by xent) rfl (by rw [hbx]; lia)) (fun g1 => ?_)
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; lia
      · rw [hlo]; lia
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by lia)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hlo] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_lam hcut hv hc1 hc2, hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi, hdi1]; lia
          · rw [hhi]; lia
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by lia)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hhi, hdi1] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          refine exit_runs (fun m hm => ?_)
          refine m_to_out hk n x R ra t s _ ws2 b2 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
            hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
          iterate 6 (· rfl)
          · exact hkept
          · exact hrax2
          · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
              some b2
            rw [← hsi, ← hdx, ← hdi, lbi_lam hcut hv hc1 hc2, hb1, hbf1, hb2]
            all_goals rfl
          · xsep hm
  | forallE ty b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 7#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5; have n8 := tagNe hX 8; have n11 := tagNe hX 11
    obtain ⟨hc1, hc2, hd1, hd2⟩ := hkid
    have hc1 : @LT.lt Nat instLTNat ty s.regs.rdx.toBitVec.toNat := hc1
    have hc2 : @LT.lt Nat instLTNat b s.regs.rdx.toBitVec.toNat := hc2
    obtain ⟨hw1, hw2⟩ : x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty ∧
        x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := hfl
    have ht32 := lt32 hok hd1
    have hb32 := lt32 hok hd2
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 1) 0#32)).toNat = ty := by
      rw [hbx]; exact unit_val hw1 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = b := by
      rw [hbx]; exact unit_val hw2 hb32
    have g1a := acc_unit (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) 4 4 hrB (by lia) (by lia)
    refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) (us := x.img.us) 4 1 (by xent) rfl (by rw [hbx]; lia)) (fun g1 => ?_)
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; lia
      · rw [hlo]; lia
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by lia)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hlo] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_forallE hcut hv hc1 hc2, hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi, hdi1]; lia
          · rw [hhi]; lia
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by lia)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hhi, hdi1] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          refine exit_runs (fun m hm => ?_)
          refine m_to_out hk n x R ra t s _ ws2 b2 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
            hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
          iterate 6 (· rfl)
          · exact hkept
          · exact hrax2
          · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
              some b2
            rw [← hsi, ← hdx, ← hdi, lbi_forallE hcut hv hc1 hc2, hb1, hbf1, hb2]
            all_goals rfl
          · xsep hm
  | letE ty vv b =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 8#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5
    obtain ⟨hc1, hc2, hc3, hd1, hd2, hd3⟩ := hkid
    have hc1 : @LT.lt Nat instLTNat ty s.regs.rdx.toBitVec.toNat := hc1
    have hc2 : @LT.lt Nat instLTNat vv s.regs.rdx.toBitVec.toNat := hc2
    have hc3 : @LT.lt Nat instLTNat b s.regs.rdx.toBitVec.toNat := hc3
    obtain ⟨hw1, hw3⟩ : u64At x.img.us (s.regs.rdx.toBitVec.toNat + 2) = pack ty vv ∧
        u64At x.img.us (s.regs.rdx.toBitVec.toNat + 6) = pack b 0 := hfl
    have ht32 := lt32 hok hd1
    have hv32 := lt32 hok hd2
    have hb32 := lt32 hok hd3
    obtain ⟨hu2, hu3⟩ := u64At_pack hw1 ht32 hv32
    obtain ⟨hu6, -⟩ := u64At_pack hw3 hb32 (by lia)
    have hlo : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2) 0#32)).toNat = ty := by
      rw [hbx]; exact unit_val hu2 ht32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3) 0#32)).toNat = vv := by
      rw [hbx]; exact unit_val hu3 hv32
    have hlo3 : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 6) 0#32)).toNat = b := by
      rw [hbx]; exact unit_val hu6 hb32
    have g1a := acc_unit (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) 8 4 hrB (by lia) (by lia)
    refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) (us := x.img.us) 8 2 (by xent) rfl (by rw [hbx]; lia)) (fun g1 => ?_)
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hlo]; exact hd1
      · rw [hlo]; lia
      · rw [hlo]; lia
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by lia)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hlo] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      · have hbt1 := b_of_nz hrax1 ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        refine exit_runs (fun m hm => ?_)
        refine m_to_out hk n x R ra t s _ ws1 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
          hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
        iterate 6 (· rfl)
        · exact hkept
        · rw [hrax1, hbt1]
        · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
            some true
          rw [← hsi, ← hdx, ← hdi, lbi_letE hcut hv hc1 hc2 hc3, hb1, hbt1]
          all_goals rfl
        · xsep hm
      · have hbf1 := b_of_z hrax1 ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        xcallHe hrec with ({ x with li := ⟨x.li.base, ws1⟩ } : LbvArgs) (frame := F')
        case hd => decide
        case hmem =>
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
            MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e48, memRegion_zero]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        case hdf => rfl
        case hargs =>
          simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨⟨hok, hlim, hl1, hbase, hok1, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
          · rw [hhi]; exact hd2
          · rw [hhi]; lia
          · rw [hhi]; lia
        case hacc =>
          simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hrB, hrS, ?_, hlacc⟩
          have h48 := StackArea.below (n := 48) hsa (by lia)
          rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [e48]
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
        case hend =>
          intro ra' a' se hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s'' hres
          simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres
          obtain ⟨b2, hb2, hrax2⟩ := hres
          simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
          refine wpS_post_open (fun ws2 hw2 => ?_)
          obtain ⟨hl2, hok2⟩ := hw2
          rw [hhi] at hb2
          xrun hk stops ["has_loose_bvar_in_go_m__out"]
          · have hbt2 := b_of_nz hrax2 ‹(BitVec.setWidth 32 s''.regs.rax.toBitVec == 0#32) = false›
            refine exit_runs (fun m hm => ?_)
            refine m_to_out hk n x R ra t s _ ws2 true hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
              hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl2 hok2 ?_
            iterate 6 (· rfl)
            · exact hkept
            · rw [hrax2, hbt2]
            · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
                some true
              rw [← hsi, ← hdx, ← hdi, lbi_letE hcut hv hc1 hc2 hc3, hb1, hbf1, hb2, hbt2]
              all_goals rfl
            · xsep hm
          · have hbf2 := b_of_z hrax2 ‹BitVec.setWidth 32 s''.regs.rax.toBitVec = 0#32›
            xcallHe hrec with ({ x with li := ⟨x.li.base, ws2⟩ } : LbvArgs) (frame := F'')
            case hd => decide
            case hmem =>
              simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
                MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [e48, memRegion_zero]
              xent
            case hal =>
              show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
            case hdf => rfl
            case hargs =>
              simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64]
              refine ⟨⟨hok, hlim, hl2, hbase, hok2, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
              · rw [hlo3]; exact hd3
              · rw [hlo3, hdi1]; lia
              · rw [hlo3]; lia
            case hacc =>
              simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              refine ⟨hrB, hrS, ?_, hlacc⟩
              have h48 := StackArea.below (n := 48) hsa (by lia)
              rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
              exact h48
            case hstk =>
              show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
              rw [e48]
              refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
            case hend =>
              intro ra' a' se hends hm'
              exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                any_of (by xent) hm'⟩))
            case hret =>
              intro s''' hres
              simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64] at hres
              obtain ⟨b3, hb3, hrax3⟩ := hres
              simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
              refine wpS_post_open (fun ws3 hw3 => ?_)
              obtain ⟨hl3, hok3⟩ := hw3
              rw [hlo3, hdi1] at hb3
              xrun hk stops ["has_loose_bvar_in_go_m__out"]
              refine exit_runs (fun m hm => ?_)
              refine m_to_out hk n x R ra t s _ ws3 b3 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
                hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl3 hok3 ?_
              iterate 6 (· rfl)
              · exact hkept
              · exact hrax3
              · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
                  some b3
                rw [← hsi, ← hdx, ← hdi, lbi_letE hcut hv hc1 hc2 hc3, hb1, hbf1, hb2, hbf2, hb3]
                all_goals rfl
              · xsep hm
  | proj sn i e =>
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at h2
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32)) = 11#32 := by
      rw [hbx]; exact tagXu htag
    have n5 := tagNe hX 5; have n8 := tagNe hX 8
    obtain ⟨hcs, hce, hde⟩ := hkid
    have hcs : @LT.lt Nat instLTNat sn s.regs.rdx.toBitVec.toNat := hcs
    have hce : @LT.lt Nat instLTNat e s.regs.rdx.toBitVec.toNat := hce
    obtain ⟨hw1, -⟩ : u64At x.img.us (s.regs.rdx.toBitVec.toNat + 2) = pack sn e ∧ _ := hfl
    have he32 := lt32 hok hde
    have hhi : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3) 0#32)).toNat = e := by
      rw [hbx]; exact unit_val (u64At_pack hw1 (by lia) he32).2 he32
    have g1a := acc_unit (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) 12 4 hrB (by lia) (by lia)
    refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) (us := x.img.us) 12 3 (by xent) rfl (by rw [hbx]; lia)) (fun g1 => ?_)
    xrun hk stops ["has_loose_bvar_in_go_m__out"]
    xcallHe hrec with x (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, memRegion_zero]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goMBelow, goMC, lbvReadC, goMNeed, goNeed, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨⟨hok, hlim, hlen, hbase, hliok, ⟨⟨?_, ?_⟩, hsipos, hsi32⟩⟩, ?_⟩
      · rw [hhi]; exact hde
      · rw [hhi]; lia
      · rw [hhi]; lia
    case hacc =>
      simp only [goMBelow, goMC, lbvReadC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hrB, hrS, ?_, hlacc⟩
      have h48 := StackArea.below (n := 48) hsa (by lia)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [e48]
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' se hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [goMBelow, goMC, lbvReadC, goModel, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨b1, hb1, hrax1⟩ := hres
      simp only [goMBelow, goMC, lbvReadC, LbvCells, RdCells, LbvImg.cells, sLbvBase]
      refine wpS_post_open (fun ws1 hw1 => ?_)
      obtain ⟨hl1, hok1⟩ := hw1
      rw [hhi] at hb1
      xrun hk stops ["has_loose_bvar_in_go_m__out"]
      refine exit_runs (fun m hm => ?_)
      refine m_to_out hk n x R ra t s _ ws1 b1 hsp hsaved hsi hdi32 hdx32t hsi32t hlivet hlo48 hlacc.2.2 hrcx
        hr9 hr48 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl1 hok1 ?_
      iterate 6 (· rfl)
      · exact hkept
      · exact hrax1
      · show looseBVarInS x.st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat =
          some b1
        rw [← hsi, ← hdx, ← hdi, lbi_proj hcut hv hce, hb1]
        all_goals rfl
      ·
        simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm
        rw [e48, memRegion_zero] at hm
        xsep hm
  | bvar _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals lia
  | fvar _ _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals lia
  | sort _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals lia
  | const _ _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals lia
  | natLit _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals lia
  | strLit _ =>
    exfalso
    rw [htag'] at htagM
    simp only [tagOf] at htagM
    all_goals lia

end ConLecheX86.F2.Prove.F5.HLB
