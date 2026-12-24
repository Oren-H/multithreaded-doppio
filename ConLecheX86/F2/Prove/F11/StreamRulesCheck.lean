import ConLecheX86.Prove.F11.StreamRulesCheckCode
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRulesCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.StreamRulesCheckCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model, one pair at a time -/

section Model

variable (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (rP : Nat)

theorem src_cons (r : RecRuleH) (rs : List RecRuleH) (g : Handle) (gs : List Handle) :
    @streamRulesCheckF2 RState I mode fe lps rP (r :: rs) (g :: gs) = (do
      @ruleBinds RState I rP r
      unless r.rhs == g do
        @ruleAgreeF2 RState I mode fe lps r.rhs g
      @streamRulesCheckF2 RState I mode fe lps rP rs gs) := rfl

theorem src_nil : @streamRulesCheckF2 RState I mode fe lps rP [] [] = pure () := rfl

/-- What the loop has done after `i` pairs: every run of the model on the rest from `σi` is a run of the whole
model from the entry state `σ0`. -/
def Done (rules : List RecRuleH) (gs : List Handle) (σ0 : RState) (i : Nat) (σi : RState) : Prop :=
  ∀ σ', @streamRulesCheckF2 RState I mode fe lps rP (rules.drop i) (gs.drop i) σi = .ok ((), σ') →
    @streamRulesCheckF2 RState I mode fe lps rP rules gs σ0 = .ok ((), σ')

variable {I mode fe lps rP}

theorem Done.zero (rules : List RecRuleH) (gs : List Handle) (σ0 : RState) : Done I mode fe lps rP rules gs σ0 0 σ0 := by
  intro σ' h; simpa using h

theorem Done.step_eq {rules : List RecRuleH} {gs : List Handle} {σ0 σi σa : RState} {i : Nat}
    (hi : i < rules.length) (hg : i < gs.length) (hd : Done I mode fe lps rP rules gs σ0 i σi)
    (hb : @ruleBinds RState I rP rules[i] σi = .ok ((), σa)) (he : rules[i].rhs = gs[i]) :
    Done I mode fe lps rP rules gs σ0 (i + 1) σa := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hg, src_cons, RM.bind_ok hb]
  simp only [he, beq_self_eq_true]
  exact h

theorem Done.step_ne {rules : List RecRuleH} {gs : List Handle} {σ0 σi σa σb : RState} {i : Nat}
    (hi : i < rules.length) (hg : i < gs.length) (hd : Done I mode fe lps rP rules gs σ0 i σi)
    (hb : @ruleBinds RState I rP rules[i] σi = .ok ((), σa)) (hne : rules[i].rhs ≠ gs[i])
    (ha : @ruleAgreeF2 RState I mode fe lps rules[i].rhs gs[i] σa = .ok ((), σb)) :
    Done I mode fe lps rP rules gs σ0 (i + 1) σb := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hg, src_cons, RM.bind_ok hb]
  have hf : (rules[i].rhs == gs[i]) = false := by simpa using hne
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok ha]
  exact h

theorem Done.last {rules : List RecRuleH} {gs : List Handle} {σ0 σn : RState} {n : Nat}
    (h1 : rules.length = n) (h2 : gs.length = n) (hd : Done I mode fe lps rP rules gs σ0 n σn) :
    @streamRulesCheckF2 RState I mode fe lps rP rules gs σ0 = .ok ((), σn) := by
  apply hd
  rw [List.drop_of_length_le (by lia), List.drop_of_length_le (by lia), src_nil]
  rfl

end Model

/-! ## The records the text reads -/

/-- The words of the records the text reads: the OE entry, its TMAJ record, its right-hand sides (u32), the RS entry,
its rules (the witnesses of `OeIn`, `TmIn`, `RsIn`). -/
structure W where
  eO : List (BitVec 64)
  tw : List (BitVec 64)
  hw : List (BitVec 64)
  eR : List (BitVec 64)
  rw : List (BitVec 64)

/-- The words are runs of the chunks with the fields the text reads. -/
def WOK (x : RulesArgs) (w : W) : Prop :=
  InRO x.R x.oe w.eO ∧ w.eO.length = oeWordsS ∧ LpsIn x.R (oeLps w.eO) x.g.1.levelParams ∧
    InRO x.R (oeTmaj w.eO) w.tw ∧ w.tw.length = tmWordsS ∧ TmNCtorsS x.g.2.1 w.tw ∧
    InRO x.R (oeRhss w.eO) w.hw ∧ U32sAt x.g.2.2 w.hw ∧ x.g.2.2.length = x.g.2.1.ctors.length ∧
    InRO x.R x.rs w.eR ∧ w.eR.length = rsWords ∧ RsRP x.rc w.eR ∧ RsNRules x.rc w.eR ∧
    InRO x.R (rsRules w.eR) w.rw ∧ RulesAt x.rc.rules w.rw

theorem wok_of {x : RulesArgs} (ho : OeIn x.R x.oe x.g) (hr : RsIn x.R x.rs x.rc) : ∃ w, WOK x w := by
  obtain ⟨eO, hw, hOE, hOEl, -, hLps, ⟨tw, -, hTM, hTMl, -, hNC, -, -⟩, hHW, hU32, hglen⟩ := ho
  obtain ⟨eR, rw, hRS, hRSl, -, -, hRP, hNR, -, hRW, hRules⟩ := hr
  exact ⟨⟨eO, tw, hw, eR, rw⟩, hOE, hOEl, hLps, hTM, hTMl, hNC, hHW, hU32, hglen, hRS, hRSl, hRP, hNR, hRW, hRules⟩

theorem roacc_mem [XHost] {R : RO} (h : ROAcc R) {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact ih h2 hc

/-- A record of the chunks is readable. -/
theorem inro_rdok [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (roacc_mem hacc hc).sub _ _ (by lia)

/-- The number of pairs the loop runs: `min(nrules, nctors)`. -/
abbrev nOf (x : RulesArgs) : Nat := min x.rc.rules.length x.g.2.2.length

/-! ## The frame: four pushed words and 24 bytes of locals -/

theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

theorem rules_join (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 2 * j ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* ws.drop (2 * j))) = (b ↦₆₄ᵣ* ws) := by
  rw [wordsRO_split b ws (2 * j), List.length_take, Nat.min_eq_left h, show 8 * (2 * j) = 16 * j by lia]

/-- One rule moves from the rest to the done part. -/
theorem rules_step (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 2 * j + 2 ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* ws.drop (2 * j))) =
      ((b ↦₆₄ᵣ* ws.take (2 * (j + 1))) ∗
        ((b + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄ᵣ* ws.drop (2 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (16 * j) + 16#64 = b + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [e, rules_join b ws j (by lia), rules_join b ws (j + 1) (by lia)]

/-- The frame at the loop's `rsp` `r` (the entry's `r + 56`). -/
theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-! ## The cuts -/

variable (T : TierI)

/-- The ghost of the loop after `i` pairs: the model state, the image, the fuel word, the room's top. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

inductive Cut (T : TierI) | entry | min (g : G T) | loop (g : G T) | len (g : G T)

variable [XHost]

/-- The facts of the loop's cuts (registers and ghost) after `g.i` pairs. -/
def LoopRegs (nd : Nat) (a : IArgs T RulesArgs) (w : W) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = oeLps w.eO ∧
    s.regs.rbp.toBitVec = rsRules w.eR + BitVec.ofNat 64 (16 * g.i) ∧
    (s.regs.r12.toBitVec - oeRhss w.eO).toNat = 4 * g.i ∧
    s.regs.r13.toBitVec.toNat = nOf a.a - g.i ∧ g.i ≤ nOf a.a ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (rulesCheckIC T nd).args a s0 ∧ (rulesCheckIC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ WOK a.a w ∧
    Done T.I a.a.mode a.fe a.a.g.1.levelParams a.a.rc.rP a.a.rc.rules a.a.g.2.2 a.σ g.i g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The memory of the loop's cuts: the return cell, the four saved words, the three locals (`rP`, the stored and
the generated counts), the reduction state, the room, the chunks, the copies of the rules (split at `rbp`) and of
the generated right-hand sides, the room's used part, the stack area below, the caller's frame. -/
def LMem (a : IArgs T RulesArgs) (w : W) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (w.tw.getD 7 0#64 >>> 0))) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 2 0#64 >>> 32))) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 1 0#64 >>> 32))) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
    (a.a.oe ↦₆₄ᵣ* w.eO) ∗ (oeTmaj w.eO ↦₆₄ᵣ* w.tw) ∗ (a.a.rs ↦₆₄ᵣ* w.eR) ∗
    ((rsRules w.eR ↦₆₄ᵣ* w.rw.take (2 * g.i)) ∗ (s.regs.rbp.toBitVec ↦₆₄ᵣ* w.rw.drop (2 * g.i))) ∗
    (oeRhss w.eO ↦₆₄ᵣ* w.hw) ∗
    memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T RulesArgs) (w : W) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_stream_rules_check" | .min _ => "ib_stream_rules_check__min"
    | .loop _ => "ib_stream_rules_check__loop" | .len _ => "ib_stream_rules_check__len"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rulesCheckIC T nd).args a s ∧ (rulesCheckIC T nd).acc a s
    | .min g => fun s => LoopRegs T nd a w t s g
    | .loop g => fun s => LoopRegs T nd a w t s g ∧ g.i < nOf a.a
    | .len g => fun s => LoopRegs T nd a w t s g ∧ g.i = nOf a.a
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((rulesCheckIC T nd).pre a t.noMem ∗ R))
    | .min g => fun s => SepProp.Satisfies (LMem T a w R ra t s g)
    | .loop g => fun s => SepProp.Satisfies (LMem T a w R ra t s g)
    | .len g => fun s => SepProp.Satisfies (LMem T a w R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .min g => fun _ => 2 * (nOf a.a - g.i) + 2
    | .loop g => fun _ => 2 * (nOf a.a - g.i) + 1
    | .len _ => fun _ => 0

omit [XHost] in
theorem ro_take_more {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    (hP : P ⊢ ROCells R ∗ Q) : P ⊢ ROCells R ∗ (a ↦₆₄ᵣ* rec) ∗ Q := by
  refine SepProp.entails_trans hP (SepProp.entails_trans (sepConj_mono_left (ro_take h)) ?_)
  rw [sepConj_assoc]; exact SepProp.entails_refl _

omit [XHost] in
/-- The five copies the text reads, taken out of the chunks. -/
theorem take5 {x : RulesArgs} {w : W} (hw : WOK x w) :
    ROCells x.R ⊢ ROCells x.R ∗ (x.oe ↦₆₄ᵣ* w.eO) ∗ (oeTmaj w.eO ↦₆₄ᵣ* w.tw) ∗ (x.rs ↦₆₄ᵣ* w.eR) ∗
      (rsRules w.eR ↦₆₄ᵣ* w.rw) ∗ (oeRhss w.eO ↦₆₄ᵣ* w.hw) ∗ emp := by
  obtain ⟨hOE, -, -, hTM, -, -, hHW, -, -, hRS, -, -, -, hRW, -⟩ := hw
  refine ro_take_more hOE (ro_take_more hTM (ro_take_more hRS (ro_take_more hRW (ro_take_more hHW ?_))))
  rw [sepConj_emp]; exact SepProp.entails_refl _

omit [XHost] in
/-- The five copies given back to the chunks. -/
theorem give5 {x : RulesArgs} {w : W} (hw : WOK x w) :
    ROCells x.R ∗ (x.oe ↦₆₄ᵣ* w.eO) ∗ (oeTmaj w.eO ↦₆₄ᵣ* w.tw) ∗ (x.rs ↦₆₄ᵣ* w.eR) ∗
      (rsRules w.eR ↦₆₄ᵣ* w.rw) ∗ (oeRhss w.eO ↦₆₄ᵣ* w.hw) ⊢ ROCells x.R := by
  obtain ⟨hOE, -, -, hTM, -, -, hHW, -, -, hRS, -, -, -, hRW, -⟩ := hw
  rw [← sepConj_assoc]; refine SepProp.entails_trans (sepConj_mono_left (ro_give hOE)) ?_
  rw [← sepConj_assoc]; refine SepProp.entails_trans (sepConj_mono_left (ro_give hTM)) ?_
  rw [← sepConj_assoc]; refine SepProp.entails_trans (sepConj_mono_left (ro_give hRS)) ?_
  rw [← sepConj_assoc]; refine SepProp.entails_trans (sepConj_mono_left (ro_give hRW)) ?_
  exact ro_give hHW

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 64 ≤ nd) (a : IArgs T RulesArgs) (w : W)
    (hw : WOK a.a w) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a w R ra t).Region ((rulesCheckIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, -, -, hrcl, hgl, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hroa, harea⟩ := id hacc
  obtain ⟨hOE, hOEl, hLps, hTM, hTMl, hNC, hHW, hU32, hglen, hRS, hRSl, hRP, hNR, hRW, hRules⟩ := id hw
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have rOE := inro_rdok hroa hOE
  have rTM := inro_rdok hroa hTM
  have rHW := inro_rdok hroa hHW
  have rRS := inro_rdok hroa hRS
  have rRW := inro_rdok hroa hRW
  rw [← hdi] at rOE
  rw [← hsi] at rRS
  have hOE4 : w.eO.length = 4 := hOEl
  have hTM8 : w.tw.length = 8 := hTMl
  have hRS6 : w.eR.length = 6 := hRSl
  refine wpS_conseq (M' := SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) ∗
      KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗
      (s.regs.rdi.toBitVec ↦₆₄ᵣ* w.eO) ∗ (oeTmaj w.eO ↦₆₄ᵣ* w.tw) ∗ (s.regs.rsi.toBitVec ↦₆₄ᵣ* w.eR) ∗
      (rsRules w.eR ↦₆₄ᵣ* w.rw) ∗ (oeRhss w.eO ↦₆₄ᵣ* w.hw) ∗ R)) (fun mm hmm => Satisfies.mono ?_ hmm) ?_
  · delta rulesCheckIC ibC
    dsimp only
    rw [show (MachineData.noMem t).regs.rsp = s.regs.rsp from hsp.symm, frame7 h56, hdi, hsi]
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (take5 hw))))))) ?_
    xent
  have hNRv : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 2 0#64 >>> 32))).toNat = a.a.rc.rules.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hNR
  have hNCv : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.tw.getD 7 0#64 >>> 0))).toNat = a.a.g.2.2.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), BitVec.ushiftRight_zero,
      hglen]; exact hNC
  have hnr32 : a.a.rc.rules.length < 2 ^ 32 := by rw [← hNR]; exact BitVec.isLt _
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  ·
    have hle : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.tw.getD 7 0#64 >>> 0))).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 2 0#64 >>> 32))) = false := by assumption
    have hle' : a.a.rc.rules.length ≤ a.a.g.2.2.length := by
      simp only [BitVec.ult, hNCv, hNRv, decide_eq_false_iff_not] at hle; lia
    xcut (.min ⟨0, a.σ, a.x, a.φ, a.rt⟩)
    · unfold LoopRegs; dsimp only
      refine ⟨?_, rfl, ?_, ?_, ?_, Nat.zero_le _, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, hw, Done.zero _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · simp
      · simp
      · rw [hNRv]; simp only [nOf]; lia
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
    · simp only [LMem]; try dsimp only
      xnormt
      rw [hbx, hbp, h12, h13, hdi, hsi] at hm
      simp only [List.take_zero, pointsToWords64RO_nil, emp_sepConj, Nat.sub_self, memRegion_zero]
      xsep hm
    · show 2 * (nOf a.a - 0) + 2 < 2 ^ 64
      simp only [nOf]; lia
  ·
    have hlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.tw.getD 7 0#64 >>> 0))).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 2 0#64 >>> 32))) = true := by assumption
    have hlt' : a.a.g.2.2.length < a.a.rc.rules.length := by
      simp only [BitVec.ult, hNCv, hNRv, decide_eq_true_eq] at hlt; lia
    xcut (.min ⟨0, a.σ, a.x, a.φ, a.rt⟩)
    · unfold LoopRegs; dsimp only
      refine ⟨?_, rfl, ?_, ?_, ?_, Nat.zero_le _, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, hw, Done.zero _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · simp
      · simp
      · rw [hNCv]; simp only [nOf]; lia
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
    · simp only [LMem]; try dsimp only
      xnormt
      rw [hbx, hbp, h12, h13, hdi, hsi] at hm
      simp only [List.take_zero, pointsToWords64RO_nil, emp_sepConj, Nat.sub_self, memRegion_zero]
      xsep hm
    · show 2 * (nOf a.a - 0) + 2 < 2 ^ 64
      simp only [nOf]; lia

set_option maxHeartbeats 4000000 in
theorem r_min {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T RulesArgs) (w : W)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a w R ra t).Region ((rulesCheckIC T nd).Outcome 0 a R ra t) (.min g) := by
  xenter hk
  have hL := hpre
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, hi, h14, h15, hdf, hkept, hS, hB, hs0, hal, hw', hdone, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom⟩ := hpre
  xrun hk
  ·
    have hz : s.regs.r13.toBitVec = 0#64 := by assumption
    have hz' : nOf a.a - g.i = 0 := by rw [← hr13, hz]; rfl
    xcut (.len g)
    · exact ⟨hL, by lia⟩
    · exact hm
    · show 0 < 2 * (nOf a.a - g.i) + 2; lia
  ·
    have hne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.r13.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.r13.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    xcut (.loop g)
    · exact ⟨hL, by lia⟩
    · exact hm
    · show 2 * (nOf a.a - g.i) + 1 < 2 * (nOf a.a - g.i) + 2; lia

set_option maxHeartbeats 4000000 in
theorem r_len {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 64 ≤ nd) (a : IArgs T RulesArgs) (w : W)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a w R ra t).Region ((rulesCheckIC T nd).Outcome 0 a R ra t) (.len g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, hi, h14, h15, hdf, hkept, hS, hB, hs0, hal, hw', hdone, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom⟩, hin⟩ := hpre
  obtain ⟨s0, hs0, hargs, hacc⟩ := hs0
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  obtain ⟨-, -, -, -, -, hNC, -, -, hglen, -, -, -, hNR, -, ⟨hrwl, -⟩⟩ := id hw'
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have hNRv : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 2 0#64 >>> 32))).toNat = a.a.rc.rules.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hNR
  have hNCv : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.tw.getD 7 0#64 >>> 0))).toNat = a.a.g.2.2.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), BitVec.ushiftRight_zero,
      hglen]; exact hNC
  simp only [LMem]
  xrun hk
  ·
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 hdf hkept ?_
    iterate 18 apply any_absorb
    exact any_frame hm
  ·
    have heq : BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 2 0#64 >>> 32)) =
        BitVec.setWidth 64 (BitVec.setWidth 32 (w.tw.getD 7 0#64 >>> 0)) := by assumption
    have hnn : a.a.rc.rules.length = a.a.g.2.2.length := by
      rw [← hNRv, ← hNCv, heq]
    have hi1 : a.a.rc.rules.length = g.i := by rw [hin]; simp only [nOf]; lia
    have hi2 : a.a.g.2.2.length = g.i := by rw [hin]; simp only [nOf]; lia
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨Done.last hi1 hi2 hdone, trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hrbp, rules_join _ _ _ (by simp only [nOf] at hin; lia)] at hm
    have h56' : a.lo.toNat + 56 ≤ (s.regs.rsp.toBitVec + 56#64).toNat := by rw [← htsp]; lia
    rw [htsp, frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) h56']
    dsimp only
    refine Satisfies.mono (SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (give5 hw')))))))) hm
    xent

omit [XHost] in
/-- The u32 at byte `4 i` of a word list, as the load at that offset reads it. -/
theorem u32_load (ws : List (BitVec 64)) (i : Nat) :
    BitVec.setWidth 32 (ws.getD (4 * i / 8) 0#64 >>> (8 * (4 * i % 8))) = u32At ws i := by
  unfold u32At
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp only [h, ↓reduceIte]
    rw [show 4 * i / 8 = i / 2 by lia, show 8 * (4 * i % 8) = 0 by lia, BitVec.ushiftRight_zero]
  · simp only [h, Nat.one_ne_zero, ↓reduceIte]
    rw [show 4 * i / 8 = i / 2 by lia, show 8 * (4 * i % 8) = 32 by lia]

/-- **The registers after a pair**: `rbp`, `r12` one entry on, `r13` one less, the ghost at the next pair. -/
theorem regs_next {nd : Nat} {a : IArgs T RulesArgs} {w : W} {t s s' : MachineData} {g : G T}
    {σ' : RState} {x' : KImg T.V} {φ' : Nat} {rt' : BitVec 64}
    (hL : LoopRegs T nd a w t s g) (hlt : g.i < nOf a.a)
    (hsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hbp : s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec + 16#64)
    (h12 : s'.regs.r12.toBitVec = s.regs.r12.toBitVec + 4#64)
    (h13 : s'.regs.r13.toBitVec = s.regs.r13.toBitVec - 1#64) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept t s')
    (hd : Done T.I a.a.mode a.fe a.a.g.1.levelParams a.a.rc.rP a.a.rc.rules a.a.g.2.2 a.σ (g.i + 1) σ')
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hka : KAcc T.V a.S a.B x') (hext : a.σ.store.Ext σ'.store)
    (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (hrt : a.rt.toNat ≤ rt'.toNat) (hroom : IbRoomOK a.rb rt' a.rl) :
    LoopRegs T nd a w t s' ⟨g.i + 1, σ', x', φ', rt'⟩ := by
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, hi, h14', h15', -, -, hS, hB, hs0, hal, hw, -, -, -, -, -, -, -, -⟩ := hL
  have hn32 : nOf a.a < 2 ^ 32 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hNR, -, -⟩ := hw
    have := BitVec.isLt (hi32 w.eR 2)
    simp only [nOf]; rw [RsNRules] at hNR; lia
  refine ⟨?_, ?_, ?_, ?_, ?_, show g.i + 1 ≤ nOf a.a by lia, h14.trans h14', h15.trans h15', hdf, hk, hS, hB, hs0, hal, hw, hd, hrep,
    hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩
  · rw [hsp]; exact htsp
  · rw [hbx]; exact hrbx
  · show s'.regs.rbp.toBitVec = rsRules w.eR + BitVec.ofNat 64 (16 * (g.i + 1))
    rw [hbp, hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  · show (s'.regs.r12.toBitVec - oeRhss w.eO).toNat = 4 * (g.i + 1)
    rw [h12, show s.regs.r12.toBitVec + 4#64 - oeRhss w.eO = (s.regs.r12.toBitVec - oeRhss w.eO) + 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_add, hr12]
    simp only [BitVec.toNat_ofNat]; lia
  · show (s'.regs.r13.toBitVec).toNat = nOf a.a - (g.i + 1)
    rw [h13, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    have := s.regs.r13.toBitVec.isLt
    lia

omit [XHost] in
/-- **The memory after a pair**: the rules' split one rule on, at the next `rbp`. -/
theorem mem_next {a : IArgs T RulesArgs} {w : W} {R : SepProp} {ra : Int64} {t s s' : MachineData} {g : G T}
    (hsp : s'.regs.rsp = s.regs.rsp) (hbp : s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec + 16#64)
    (hrbp : s.regs.rbp.toBitVec = rsRules w.eR + BitVec.ofNat 64 (16 * g.i)) (h2 : 2 * g.i + 2 ≤ w.rw.length)
    {m : DataMem} (hm : m ⊨ LMem T a w R ra t s g) :
    m ⊨ LMem T a w R ra t s' ⟨g.i + 1, g.σ, g.x, g.φ, g.rt⟩ := by
  simp only [LMem] at hm ⊢
  rw [hsp, hbp, hrbp, ← rules_step _ _ _ h2]
  rw [hrbp] at hm
  exact hm

set_option maxHeartbeats 3000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nb na nd : Nat) (hnb : nb + 64 ≤ nd) (hna : na + 64 ≤ nd)
    (hB : (ruleBindsIC T nb).Meets 0 (Kraken.Labels.label! "ib_rule_binds"))
    (hA : (ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree"))
    (a : IArgs T RulesArgs) (w : W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a w R ra t).Region ((rulesCheckIC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, hi, h14, h15, hdf, hkept, hS, hB', hs0, hal, hw', hdone, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom⟩, hin⟩ := hpre
  have hs0' := hs0
  obtain ⟨s0, hs0, hargs, hacc⟩ := hs0
  obtain ⟨-, -, ⟨-, -, -, -, hrcl, hgl, hdn⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hroa, harea⟩ := id hacc
  obtain ⟨hOE, hOEl, hLps, hTM, hTMl, hNC, hHW, ⟨hhwl, hhw⟩, hglen, hRS, hRSl, hRP, hNR, hRW, ⟨hrwl, hrw⟩⟩ := id hw'
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have hir : g.i < a.a.rc.rules.length := by simp only [nOf] at hin; lia
  have hig : g.i < a.a.g.2.2.length := by simp only [nOf] at hin; lia
  have rRW := inro_rdok hroa hRW
  have rHW := inro_rdok hroa hHW
  have hlr : 2 ≤ (w.rw.drop (2 * g.i)).length := by simp only [List.length_drop]; lia
  have hrbpr : RdOK s.regs.rbp.toBitVec (8 * (w.rw.drop (2 * g.i)).length) := by
    rw [hrbp, List.length_drop]; exact rRW.sub _ _ (by lia)
  have hr12x : (2 ^ 64 - (oeRhss w.eO).toNat + s.regs.r12.toBitVec.toNat) % 2 ^ 64 = 4 * g.i := by
    rw [← hr12, BitVec.toNat_sub]
  have hr12r : RdOK s.regs.r12.toBitVec 4 := RdOK.within rHW (by rw [hr12]; lia)
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨hctor, hnf, hrhs⟩ := hrw g.i hir
  have hv1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.eR.getD 1 0#64 >>> 32))).toNat = a.a.rc.rP := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hRP
  have hv2 : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (2 * g.i) w.rw).getD 0 0#64 >>> 32))).toNat =
      (a.a.rc.rules[g.i]).nfields := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), getD_drop', Nat.add_zero]
    exact hnf
  have hv3 : (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (2 * g.i) w.rw).getD 1 0#64 >>> 0))).toNat =
      (a.a.rc.rules[g.i]).rhs := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), getD_drop',
      BitVec.ushiftRight_zero]
    exact hrhs
  have hlive1 : LiveE g.σ.store (a.a.rc.rules[g.i]).rhs := (hrcl.2 _ (List.getElem_mem hir)).ext hext
  have hv3' : (BitVec.setWidth 32 ((List.drop (2 * g.i) w.rw).getD 1 0#64 >>> 0)).toNat = (a.a.rc.rules[g.i]).rhs := by
    rw [getD_drop', BitVec.ushiftRight_zero]; exact hrhs
  have hv4' : (BitVec.setWidth 32 (w.hw.getD ((s.regs.r12.toBitVec - oeRhss w.eO).toNat / 8) 0#64 >>>
      (8 * ((s.regs.r12.toBitVec - oeRhss w.eO).toNat % 8)))).toNat = a.a.g.2.2[g.i] := by
    rw [hr12, u32_load]; exact hhw g.i hig
  have hv4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (w.hw.getD ((s.regs.r12.toBitVec - oeRhss w.eO).toNat / 8) 0#64 >>>
      (8 * ((s.regs.r12.toBitVec - oeRhss w.eO).toNat % 8))))).toNat = a.a.g.2.2[g.i] := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hv4'
  have hL : LoopRegs T nd a w t s g :=
    ⟨htsp, hrbx, hrbp, hr12, hr13, hi, h14, h15, hdf, hkept, hS, hB', hs0', hal, hw', hdone, hrep, hgeo, hka,
      hext, hφ, hext_pk, hrt, hroom⟩
  simp only [LMem]
  xrun hk
  xcallI hB with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨a.a.rc.rP, a.a.rc.rules[g.i]⟩⟩ :
      IArgs T RB) (frame := F1)
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB'
  case hregs => exact ⟨hv1, hv2, hv3, hlive1, hRP ▸ BitVec.isLt _, hnf ▸ BitVec.isLt _⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 15 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    cases v
    delta IAt
    dsimp only
    xrun hk
    ·
      have hne : (BitVec.setWidth 32 ((List.drop (2 * g.i) w.rw).getD 1 0#64 >>> 0) ==
          BitVec.setWidth 32 (w.hw.getD ((s.regs.r12.toBitVec - oeRhss w.eO).toNat / 8) 0#64 >>>
            (8 * ((s.regs.r12.toBitVec - oeRhss w.eO).toNat % 8)))) = false := by assumption
      have hne' : (a.a.rc.rules[g.i]).rhs ≠ a.a.g.2.2[g.i] := by
        intro he
        have : BitVec.setWidth 32 ((List.drop (2 * g.i) w.rw).getD 1 0#64 >>> 0) =
            BitVec.setWidth 32 (w.hw.getD ((s.regs.r12.toBitVec - oeRhss w.eO).toNat / 8) 0#64 >>>
              (8 * ((s.regs.r12.toBitVec - oeRhss w.eO).toNat % 8))) := by
          apply BitVec.eq_of_toNat_eq; rw [hv3', hv4', he]
        rw [this, beq_self_eq_true] at hne
        exact Bool.noConfusion hne
      xcallI hA with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
          ⟨a.a.R, a.a.mode, "", oeLps w.eO, a.a.g.1.levelParams, (a.a.rc.rules[g.i]).rhs, a.a.g.2.2[g.i]⟩⟩ :
          IArgs T PreArgs) (frame := F2)
      case hmem =>
        delta IAt
        dsimp only
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB'
      case hregs =>
        exact ⟨hrbx, hv3, hv4, hlive1.ext hext1, (hgl.2 _ (List.getElem_mem hig)).ext (ConLecheX86.Model.Store.Ext.trans hext hext1), hLps,
          decNs_isSome_ext (ConLecheX86.Model.Store.Ext.trans hext hext1) hdn⟩
      case hrep => exact hrep1
      case htop => exact Nat.le_trans (Nat.le_trans hφ1 hφ) hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom1
      case hacc => exact hka1
      case hracc => exact hra.mono (Nat.le_trans hrt hrt1) hroom1.le2
      case hxacc => exact hroa
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · iterate 15 apply any_absorb
          exact hm'
      case hret =>
        intro s2 v σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        cases v
        delta IAt
        dsimp only
        have hrt12 : a.rt.toNat ≤ rt1.toNat := Nat.le_trans hrt hrt1
        xrun hk
        ·
          have hne2 : (s.regs.r13.toBitVec - 1#64 == 0#64) = false := by assumption
          have hpos : 0 < (s.regs.r13.toBitVec - 1#64).toNat := by
            have := beq_eq_false_iff_ne.1 hne2
            rcases Nat.eq_zero_or_pos (s.regs.r13.toBitVec - 1#64).toNat with h | h
            · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
            · exact h
          have h13' : (s.regs.r13.toBitVec - 1#64).toNat = nOf a.a - (g.i + 1) := by
            rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.r13.toBitVec.isLt; lia
          xcut (.loop ⟨g.i + 1, σ2, x2, φ2, rt2⟩)
          · refine ⟨regs_next T hL hin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hkept
              (Done.step_ne hir hig hdone hM1 hne' hM2) hrep2 (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2) hka2
              (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)) (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk)
              (Nat.le_trans hrt12 hrt2) hroom2, ?_⟩
            all_goals first | rfl | exact hdf | lia
          · refine mem_next T (s := s) (g := ⟨g.i, σ2, x2, φ2, rt2⟩) ?_ ?_ hrbp ?_ ?_
            · rfl
            · rfl
            · show 2 * g.i + 2 ≤ w.rw.length; lia
            · simp only [LMem]; rw [← junk_join hrt12 hrt2, ← junk_join hrt hrt1]; xsep hm
          · show 2 * (nOf a.a - (g.i + 1)) + 1 < 2 * (nOf a.a - g.i) + 1; lia
        ·
          have hz : s.regs.r13.toBitVec - 1#64 = 0#64 := by assumption
          have h13' : (s.regs.r13.toBitVec - 1#64).toNat = nOf a.a - (g.i + 1) := by
            rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.r13.toBitVec.isLt; lia
          have hlast : g.i + 1 = nOf a.a := by rw [hz] at h13'; simp at h13'; lia
          xcut (.len ⟨g.i + 1, σ2, x2, φ2, rt2⟩)
          · refine ⟨regs_next T hL hin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hkept
              (Done.step_ne hir hig hdone hM1 hne' hM2) hrep2 (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2) hka2
              (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)) (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk)
              (Nat.le_trans hrt12 hrt2) hroom2, ?_⟩
            all_goals first | rfl | exact hdf | lia
          · refine mem_next T (s := s) (g := ⟨g.i, σ2, x2, φ2, rt2⟩) ?_ ?_ hrbp ?_ ?_
            · rfl
            · rfl
            · show 2 * g.i + 2 ≤ w.rw.length; lia
            · simp only [LMem]; rw [← junk_join hrt12 hrt2, ← junk_join hrt hrt1]; xsep hm
          · show 0 < 2 * (nOf a.a - g.i) + 1; lia
    ·
      have he : BitVec.setWidth 32 ((List.drop (2 * g.i) w.rw).getD 1 0#64 >>> 0) =
          BitVec.setWidth 32 (w.hw.getD ((s.regs.r12.toBitVec - oeRhss w.eO).toNat / 8) 0#64 >>>
            (8 * ((s.regs.r12.toBitVec - oeRhss w.eO).toNat % 8))) := by assumption
      have he' : (a.a.rc.rules[g.i]).rhs = a.a.g.2.2[g.i] := by
        have := congrArg BitVec.toNat he; rw [hv3', hv4'] at this; exact this
      have hne : (s.regs.r13.toBitVec - 1#64 == 0#64) = false := by assumption
      have hpos : 0 < (s.regs.r13.toBitVec - 1#64).toNat := by
        have := beq_eq_false_iff_ne.1 hne
        rcases Nat.eq_zero_or_pos (s.regs.r13.toBitVec - 1#64).toNat with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
        · exact h
      have h13' : (s.regs.r13.toBitVec - 1#64).toNat = nOf a.a - (g.i + 1) := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.r13.toBitVec.isLt; lia
      xcut (.loop ⟨g.i + 1, σ1, x1, φ1, rt1⟩)
      · refine ⟨regs_next T hL hin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hkept
          (Done.step_eq hir hig hdone hM1 he') hrep1 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hka1 (ConLecheX86.Model.Store.Ext.trans hext hext1)
          (Nat.le_trans hφ1 hφ) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) (Nat.le_trans hrt hrt1) hroom1, ?_⟩
        all_goals first | rfl | exact hdf | lia
      · refine mem_next T (s := s) (g := ⟨g.i, σ1, x1, φ1, rt1⟩) ?_ ?_ hrbp ?_ ?_
        · rfl
        · rfl
        · show 2 * g.i + 2 ≤ w.rw.length; lia
        · simp only [LMem]; rw [← junk_join hrt hrt1]; xsep hm
      · show 2 * (nOf a.a - (g.i + 1)) + 1 < 2 * (nOf a.a - g.i) + 1; lia
    ·
      have he : BitVec.setWidth 32 ((List.drop (2 * g.i) w.rw).getD 1 0#64 >>> 0) =
          BitVec.setWidth 32 (w.hw.getD ((s.regs.r12.toBitVec - oeRhss w.eO).toNat / 8) 0#64 >>>
            (8 * ((s.regs.r12.toBitVec - oeRhss w.eO).toNat % 8))) := by assumption
      have he' : (a.a.rc.rules[g.i]).rhs = a.a.g.2.2[g.i] := by
        have := congrArg BitVec.toNat he; rw [hv3', hv4'] at this; exact this
      have hz : s.regs.r13.toBitVec - 1#64 = 0#64 := by assumption
      have h13' : (s.regs.r13.toBitVec - 1#64).toNat = nOf a.a - (g.i + 1) := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.r13.toBitVec.isLt; lia
      have hlast : g.i + 1 = nOf a.a := by rw [hz] at h13'; simp at h13'; lia
      xcut (.len ⟨g.i + 1, σ1, x1, φ1, rt1⟩)
      · refine ⟨regs_next T hL hin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hkept
          (Done.step_eq hir hig hdone hM1 he') hrep1 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hka1 (ConLecheX86.Model.Store.Ext.trans hext hext1)
          (Nat.le_trans hφ1 hφ) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) (Nat.le_trans hrt hrt1) hroom1, ?_⟩
        all_goals first | rfl | exact hdf | lia
      · refine mem_next T (s := s) (g := ⟨g.i, σ1, x1, φ1, rt1⟩) ?_ ?_ hrbp ?_ ?_
        · rfl
        · rfl
        · show 2 * g.i + 2 ≤ w.rw.length; lia
        · simp only [LMem]; rw [← junk_join hrt hrt1]; xsep hm
      · show 0 < 2 * (nOf a.a - g.i) + 1; lia

/-! ## The result -/

/-- **`ib_stream_rules_check` meets `rulesCheckIC T nd`** on every host that holds the file's code, at every
placement `k`, whenever the code at `ib_rule_binds` meets `ruleBindsIC T nb`, the code at `ib_rule_agree` meets
`ruleAgreeIC T na`, and `nd` covers the frame (56 bytes), a call's return slot (8) and each callee's need. -/
theorem rules_check_meets_code {k : Nat} (hk : XInfixAt code k) (nb na nd : Nat)
    (hB : (ruleBindsIC T nb).Meets 0 (Kraken.Labels.label! "ib_rule_binds"))
    (hA : (ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree"))
    (hnd : nb + 64 ≤ nd ∧ na + 64 ≤ nd) :
    (rulesCheckIC T nd).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨-, -, ⟨-, -, hoe, hrs, -, -⟩, -⟩ := id hargs
  obtain ⟨w, hw⟩ := wok_of hoe hrs
  have h64 : 64 ≤ nd := by lia
  exact (cuts T nd x w R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd h64 x w hw R ra t
      | .min g => r_min T hk nd x w R ra t g
      | .loop g => r_loop T hk nb na nd hnd.1 hnd.2 hB hA x w R ra t g
      | .len g => r_len T hk nd h64 x w R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.StreamRulesCheck
