import ConLecheX86.Prove.F11.StreamRulesShapeCode
import ConLecheX86.Prove.F11.StreamRec
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F11.StreamRulesShape

open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.StreamRulesShapeCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model's side -/

/-- The ghost values of a call. -/
structure Args where
  /-- the stored recursor -/
  rc : RecShape
  /-- the generated class -/
  M : TargetMajor
  /-- rdi: the RS entry -/
  a : BitVec 64
  /-- its 6 words -/
  e : List (BitVec 64)
  /-- rsi: the TMAJ record -/
  m : BitVec 64
  /-- its 8 words -/
  tw : List (BitVec 64)
  /-- the rules' words at `rsRules e` (2 per rule) -/
  rw : List (BitVec 64)
  /-- the CS entries' words at `tmCtorsS tw` (3 per constructor) -/
  cw : List (BitVec 64)

/-- The model's answer when the text returns: the shapes agree, at every state. -/
def ShapeOK (rs : List RecRuleH) (cs : List (CValH × Nat)) : Prop :=
  ∀ {σ : Type} [IndCtx σ] (s0 : σ), (streamRulesShape rs cs).run s0 = .ok ((), s0)

theorem streamRulesShape_cons_cons {σ : Type} [IndCtx σ] (r : RecRuleH) (rs : List RecRuleH) (c : CValH × Nat)
    (cs : List (CValH × Nat)) :
    (streamRulesShape (r :: rs) (c :: cs) : AM σ Unit) = (do
      unless r.ctor == c.1.name && r.nfields == c.2 do
        fail (.invalid "")
      streamRulesShape rs cs) := rfl

/-- **The model accepts** two lists of the same length whose pairs all match. -/
theorem shapeOK_of {rs : List RecRuleH} {cs : List (CValH × Nat)} (hlen : rs.length = cs.length)
    (hpair : ∀ j (hj : j < rs.length) (hj' : j < cs.length),
      (rs[j]).ctor = (cs[j]).1.name ∧ (rs[j]).nfields = (cs[j]).2) :
    ShapeOK rs cs := by
  intro σ _ s0
  induction rs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp at hlen
  | cons r rs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      obtain ⟨h1, h2⟩ := hpair 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h1 h2
      have ih' := ih (cs := cs) (by simpa using hlen) (fun j hj hj' => by
        have h := hpair (j + 1) (by simpa using hj) (by simpa using hj')
        simp only [List.getElem_cons_succ] at h
        exact h)
      simp only [streamRulesShape_cons_cons, h1, h2, beq_self_eq_true, Bool.and_self]
      simpa using ih'

/-! ## The contract -/

variable [XHost]

def rsC : Contract Args where
  pre x _ := (x.a ↦₆₄ᵣ* x.e) ∗ (x.m ↦₆₄ᵣ* x.tw) ∗ (rsRules x.e ↦₆₄ᵣ* x.rw) ∗ (tmCtorsS x.tw ↦₆₄ᵣ* x.cw)
  args x t := t.regs.rdi.toBitVec = x.a ∧ t.regs.rsi.toBitVec = x.m ∧ x.e.length = rsWords ∧
    x.tw.length = tmWordsS ∧ RsNRules x.rc x.e ∧ RulesAt x.rc.rules x.rw ∧ TmNCtorsS x.M x.tw ∧
    CsAt x.M.ctors x.cw
  post x _ _ := (x.a ↦₆₄ᵣ* x.e) ∗ (x.m ↦₆₄ᵣ* x.tw) ∗ (rsRules x.e ↦₆₄ᵣ* x.rw) ∗ (tmCtorsS x.tw ↦₆₄ᵣ* x.cw)
  res x _ _ := ShapeOK x.rc.rules x.M.ctors
  ends _ t a s := GiveUpAt t a s
  acc x _ := RdOK x.a (8 * x.e.length) ∧ RdOK x.m (8 * x.tw.length) ∧ RdOK (rsRules x.e) (8 * x.rw.length) ∧
    RdOK (tmCtorsS x.tw) (8 * x.cw.length)

/-! ## Word-list helpers (the rules: 16 bytes each; the CS entries: 24 bytes each) -/

omit [XHost] in
theorem rules_join (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 2 * j ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* ws.drop (2 * j))) = (b ↦₆₄ᵣ* ws) := by
  rw [wordsRO_split b ws (2 * j), List.length_take, Nat.min_eq_left h, show 8 * (2 * j) = 16 * j by omega]

omit [XHost] in
theorem rules_step (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 2 * j + 2 ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* ws.drop (2 * j))) =
      ((b ↦₆₄ᵣ* ws.take (2 * (j + 1))) ∗
        ((b + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄ᵣ* ws.drop (2 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (16 * j) + 16#64 = b + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, rules_join b ws j (by omega), rules_join b ws (j + 1) (by omega)]

omit [XHost] in
theorem cs_join (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 3 * j ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (3 * j)) ∗ ((b + BitVec.ofNat 64 (24 * j)) ↦₆₄ᵣ* ws.drop (3 * j))) = (b ↦₆₄ᵣ* ws) := by
  rw [wordsRO_split b ws (3 * j), List.length_take, Nat.min_eq_left h, show 8 * (3 * j) = 24 * j by omega]

omit [XHost] in
theorem cs_step (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 3 * j + 3 ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (3 * j)) ∗ ((b + BitVec.ofNat 64 (24 * j)) ↦₆₄ᵣ* ws.drop (3 * j))) =
      ((b ↦₆₄ᵣ* ws.take (3 * (j + 1))) ∗
        ((b + BitVec.ofNat 64 (24 * j) + 24#64) ↦₆₄ᵣ* ws.drop (3 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (24 * j) + 24#64 = b + BitVec.ofNat 64 (24 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, cs_join b ws j (by omega), cs_join b ws (j + 1) (by omega)]

omit [XHost] in
/-- At a give-up: the handed memory is any heap, the caller's frame `R` unchanged. -/
theorem end_mem {m : DataMem} {A B R : SepProp} (hm : m ⊨ A ∗ B ∗ R) : m ⊨ SepProp.anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-! ## The cuts -/

inductive Cut | entry | loop

abbrev jOf (x : Args) (s : MachineData) : Nat := x.rc.rules.length - s.regs.rcx.toBitVec.toNat

def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    0 < s.regs.rcx.toBitVec.toNat ∧ s.regs.rcx.toBitVec.toNat ≤ x.rc.rules.length ∧
    x.rc.rules.length = x.M.ctors.length ∧
    s.regs.rdx.toBitVec = rsRules x.e + BitVec.ofNat 64 (16 * jOf x s) ∧
    s.regs.r8.toBitVec = tmCtorsS x.tw + BitVec.ofNat 64 (24 * jOf x s) ∧
    RulesAt x.rc.rules x.rw ∧ CsAt x.M.ctors x.cw ∧
    (∀ i (hi : i < x.rc.rules.length) (hi' : i < x.M.ctors.length), i < jOf x s →
      (x.rc.rules[i]).ctor = (x.M.ctors[i]).1.name ∧ (x.rc.rules[i]).nfields = (x.M.ctors[i]).2) ∧
    RdOK (rsRules x.e) (8 * x.rw.length) ∧ RdOK (tmCtorsS x.tw) (8 * x.cw.length) ∧
    RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_stream_rules_shape" | .loop => "ib_stream_rules_shape__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        rsC.args x s ∧ rsC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (rsC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.a ↦₆₄ᵣ* x.e) ∗ (x.m ↦₆₄ᵣ* x.tw) ∗
          ((rsRules x.e ↦₆₄ᵣ* x.rw.take (2 * jOf x s)) ∗
            (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.rw.drop (2 * jOf x s))) ∗
          ((tmCtorsS x.tw ↦₆₄ᵣ* x.cw.take (3 * jOf x s)) ∗
            (s.regs.r8.toBitVec ↦₆₄ᵣ* x.cw.drop (3 * jOf x s)))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.rcx.toBitVec.toNat

/-- A return of `ib_stream_rules_shape`: what the contract's outcome asks. -/
theorem sr_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ShapeOK x.rc.rules x.M.ctors)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((x.a ↦₆₄ᵣ* x.e) ∗ (x.m ↦₆₄ᵣ* x.tw) ∗ (rsRules x.e ↦₆₄ᵣ* x.rw) ∗ (tmCtorsS x.tw ↦₆₄ᵣ* x.cw)) ∗ R)) :
    rsC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [rsC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

set_option maxHeartbeats 2000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (rsC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hcx0, hcxle, hlen, hdx, hr8, ⟨hrwl, hrw⟩, ⟨hcwl, hcw⟩, hdone, hrr, hrc,
    hrS⟩ := hpre
  have hjlt : jOf x s < x.rc.rules.length := by simp only [jOf]; omega
  have hjlt' : jOf x s < x.M.ctors.length := by omega
  have hrdx : RdOK s.regs.rdx.toBitVec (8 * (x.rw.drop (2 * jOf x s)).length) := by
    rw [hdx, List.length_drop]; exact hrr.sub _ _ (by omega)
  have hr8' : RdOK s.regs.r8.toBitVec (8 * (x.cw.drop (3 * jOf x s)).length) := by
    rw [hr8, List.length_drop]; exact hrc.sub _ _ (by omega)
  have hlr : 2 ≤ (x.rw.drop (2 * jOf x s)).length := by simp only [List.length_drop]; omega
  have hlc : 3 ≤ (x.cw.drop (3 * jOf x s)).length := by simp only [List.length_drop]; omega
  have hv1 : (BitVec.setWidth 32 ((x.rw.drop (2 * jOf x s)).getD 0 0#64 >>> 0)).toNat =
      (x.rc.rules[jOf x s]).ctor := by
    rw [BitVec.ushiftRight_zero, getD_drop', Nat.add_zero]; exact (hrw _ hjlt).1
  have hv2 : (BitVec.setWidth 32 ((x.rw.drop (2 * jOf x s)).getD 0 0#64 >>> 32)).toNat =
      (x.rc.rules[jOf x s]).nfields := by
    rw [getD_drop', Nat.add_zero]; exact (hrw _ hjlt).2.1
  have hv3 : (BitVec.setWidth 32 ((x.cw.drop (3 * jOf x s)).getD 0 0#64 >>> 0)).toNat =
      (x.M.ctors[jOf x s]).1.name := by
    rw [BitVec.ushiftRight_zero, getD_drop', Nat.add_zero]; exact (hcw _ hjlt').1
  have hv4 : (BitVec.setWidth 32 ((x.cw.drop (3 * jOf x s)).getD 1 0#64 >>> 0)).toNat =
      (x.M.ctors[jOf x s]).2 := by
    rw [BitVec.ushiftRight_zero, getD_drop']; exact (hcw _ hjlt').2
  have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := by
    have := s.regs.rcx.toBitVec.isLt
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hjs : x.rc.rules.length - (s.regs.rcx.toBitVec.toNat - 1) = jOf x s + 1 := by simp only [jOf]; omega
  have h2 : 2 * jOf x s + 2 ≤ x.rw.length := by omega
  have h3 : 3 * jOf x s + 3 ≤ x.cw.length := by omega
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    have e1 : BitVec.setWidth 32 ((List.drop (2 * jOf x s) x.rw).getD 0 0#64 >>> 0) =
        BitVec.setWidth 32 ((List.drop (3 * jOf x s) x.cw).getD 0 0#64 >>> 0) := by assumption
    have e2 : BitVec.setWidth 32 ((List.drop (2 * jOf x s) x.rw).getD 0 0#64 >>> 32) =
        BitVec.setWidth 32 ((List.drop (3 * jOf x s) x.cw).getD 1 0#64 >>> 0) := by assumption
    have hne : (s.regs.rcx.toBitVec - 1#64 == 0#64) = false := by assumption
    have hpos : 0 < (s.regs.rcx.toBitVec - 1#64).toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos (s.regs.rcx.toBitVec - 1#64).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hpj : (x.rc.rules[jOf x s]).ctor = (x.M.ctors[jOf x s]).1.name ∧
        (x.rc.rules[jOf x s]).nfields = (x.M.ctors[jOf x s]).2 := by
      constructor
      · have := congrArg BitVec.toNat e1; rw [hv1, hv3] at this; exact this
      · have := congrArg BitVec.toNat e2; rw [hv2, hv4] at this; exact this
    xcut .loop
    · simp only [LoopRegs, jOf, hcx1, hjs]
      refine ⟨hsp, hsaved, hdf, hkept, by rw [hcx1] at hpos; exact hpos, by omega, hlen, ?_, ?_, ⟨hrwl, hrw⟩,
        ⟨hcwl, hcw⟩, ?_, hrr, hrc, hrS⟩
      · rw [hdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · intro i hi hi' hij
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | h
        · exact hdone i hi hi' h
        · subst h; exact hpj
    · simp only [jOf, hcx1, hjs]
      rw [hdx, hr8, ← rules_step _ _ _ h2, ← cs_step _ _ _ h3]
      rw [hdx, hr8] at hm
      exact hm
    · rw [hcx1]; omega
  ·
    have e1 : BitVec.setWidth 32 ((List.drop (2 * jOf x s) x.rw).getD 0 0#64 >>> 0) =
        BitVec.setWidth 32 ((List.drop (3 * jOf x s) x.cw).getD 0 0#64 >>> 0) := by assumption
    have e2 : BitVec.setWidth 32 ((List.drop (2 * jOf x s) x.rw).getD 0 0#64 >>> 32) =
        BitVec.setWidth 32 ((List.drop (3 * jOf x s) x.cw).getD 1 0#64 >>> 0) := by assumption
    have hz : s.regs.rcx.toBitVec - 1#64 = 0#64 := by assumption
    have hj1 : jOf x s + 1 = x.rc.rules.length := by
      have h0 : (s.regs.rcx.toBitVec - 1#64).toNat = 0 := by rw [hz]; rfl
      rw [hcx1] at h0; simp only [jOf]; omega
    have hpj : (x.rc.rules[jOf x s]).ctor = (x.M.ctors[jOf x s]).1.name ∧
        (x.rc.rules[jOf x s]).nfields = (x.M.ctors[jOf x s]).2 := by
      constructor
      · have := congrArg BitVec.toNat e1; rw [hv1, hv3] at this; exact this
      · have := congrArg BitVec.toNat e2; rw [hv2, hv4] at this; exact this
    xend
    rw [hdx, rules_join _ _ _ (by omega), hr8, cs_join _ _ _ (by omega)] at hm
    rw [hsp] at hm
    refine sr_ret (by rw [hsp]) hdf hsaved hkept ?_ hm
    refine shapeOK_of hlen (fun i hi hi' => ?_)
    rcases Nat.lt_or_ge i (jOf x s) with h | h
    · exact hdone i hi hi' h
    · have e : i = jOf x s := by omega
      subst e; exact hpj

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (rsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hel, htl, hNR, hRA, hNC, hCA⟩, ⟨hra, hrm, hrr, hrc⟩, hrS⟩ := hpre
  simp only [rsC] at hmem ⊢
  rw [← hdi, ← hsi] at hmem ⊢
  rw [← hdi] at hra
  rw [← hsi] at hrm
  have hel6 : x.e.length = 6 := hel
  have htl8 : x.tw.length = 8 := htl
  have hn32 : x.rc.rules.length < 2 ^ 32 := by rw [← hNR]; exact BitVec.isLt _
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.getD 2 0#64 >>> 32))).toNat = x.rc.rules.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hNR
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    have heq : BitVec.setWidth 32 (x.e.getD 2 0#64 >>> 32) = BitVec.setWidth 32 (x.tw.getD 7 0#64 >>> 0) := by
      assumption
    have hne : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.getD 2 0#64 >>> 32)) == 0#64) = false := by
      assumption
    have hlen : x.rc.rules.length = x.M.ctors.length := by
      have e := congrArg BitVec.toNat heq
      rw [BitVec.ushiftRight_zero] at e
      exact hNR.symm.trans (e.trans hNC)
    have hpos : 0 < (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.getD 2 0#64 >>> 32))).toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.getD 2 0#64 >>> 32))).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    xcut .loop
    · unfold LoopRegs
      refine ⟨hsp, hsaved, hdf, hkept, hpos, by rw [hcx]; exact Nat.le_refl _, hlen, ?_, ?_, hRA, hCA, ?_, hrr, hrc, hrS⟩
      · simp only [jOf, hcx, Nat.sub_self, Nat.mul_zero]; simp
      · simp only [jOf, hcx, Nat.sub_self, Nat.mul_zero]; simp
      · intro i _ _ h; simp only [jOf, hcx, Nat.sub_self] at h; exact absurd h (Nat.not_lt_zero _)
    · simp only [jOf, hcx, Nat.sub_self, Nat.mul_zero, List.take_zero, List.drop_zero, pointsToWords64RO_nil,
        SepProp.emp_sepConj]
      rw [hdi, hsi] at hm
      exact hm
    · exact BitVec.isLt _
  ·
    have heq : BitVec.setWidth 32 (x.e.getD 2 0#64 >>> 32) = BitVec.setWidth 32 (x.tw.getD 7 0#64 >>> 0) := by
      assumption
    have hz : BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.getD 2 0#64 >>> 32)) = 0#64 := by assumption
    have hlen : x.rc.rules.length = x.M.ctors.length := by
      have e := congrArg BitVec.toNat heq
      rw [BitVec.ushiftRight_zero] at e
      exact hNR.symm.trans (e.trans hNC)
    have h0 : x.rc.rules.length = 0 := by rw [← hcx, hz]; rfl
    xend
    rw [hdi, hsi, hsp] at hm
    refine sr_ret (by rw [hsp]) hdf hsaved hkept ?_ hm
    exact shapeOK_of hlen (fun i hi _ => absurd hi (by omega))

/-- **`ib_stream_rules_shape` meets its contract** on every host that holds the file's code, at every placement
`k`. -/
theorem rules_shape_meets_code {k : Nat} (hk : XInfixAt code k) :
    rsC.Meets 0 (Kraken.Labels.label! "ib_stream_rules_shape") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`ib_stream_rules_shape`, the pinned text**, placed anywhere in any host program, meets
`rsC`. -/
theorem ib_stream_rules_shape_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_shape k) :
    rsC.Meets 0 (Kraken.Labels.label! "ib_stream_rules_shape") :=
  rules_shape_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.StreamRulesShape
