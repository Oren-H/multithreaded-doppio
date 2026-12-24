import ConLecheX86.F2.Prove.F11.Iota.PartsRelForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecOK KindAt RuleAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## The u32 halves of a word as `fld` -/

private theorem bv32_eq_zero (v : BitVec 32) : v = 0#32 ↔ v.toNat = 0 := by
  constructor
  · rintro rfl; simp
  · intro h; exact BitVec.eq_of_toNat_eq (by simp [h])

/-- A `movl`'s zero extension changes no value. -/
private theorem setWidth64_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]
  have := v.isLt
  lia

/-- The high u32 of a word, as the load gives it. -/
private theorem u32hi_toNat (w : BitVec 64) : ((w >>> 32).setWidth 32).toNat = fld w 32 32 := by
  have h : (w >>> 32).toNat = w.toNat / 2 ^ 32 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, h]

/-- The low u32 of a word, as the load gives it. -/
private theorem u32lo_toNat (w : BitVec 64) : ((w >>> 0).setWidth 32).toNat = fld w 0 32 := by
  have h : (w >>> 0) = w := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [h]
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]

private theorem sub_base (a x c : BitVec 64) : a + x + c - a = x + c := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The side facts of the image's two CREC areas -/

def AreaOK (e : EnvImg) : Prop :=
  (e.et ≤ e.ews.length ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64) ∧
    (e.rt ≤ e.rws.length ∧ e.rb.toNat + 8 * e.rws.length ≤ 2 ^ 64)

/-- `EnvRep` gives `AreaOK` (`et_le`, `rt_le`, `eb_geom`, `rb_geom`). -/
theorem AreaOK.of_envRep {st V img} {e : EnvImg} (h : EnvRep st V img e) : AreaOK e :=
  ⟨⟨h.et_le, h.eb_geom.2⟩, ⟨h.rt_le, Nat.le_of_lt h.rb_geom.2⟩⟩

/-- The two facts at whichever area `Area` names. -/
theorem AreaOK.at_area {e : EnvImg} {cb : BitVec 64} {ws : List (BitVec 64)} {lim : Nat} (h : AreaOK e)
    (ha : Area e cb ws lim) : lim ≤ ws.length ∧ 8 * ws.length ≤ 2 ^ 64 := by
  rcases ha with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> subst h2 <;> subst h3
  · exact ⟨h.1.1, Nat.le_trans (Nat.le_add_left _ _) h.1.2⟩
  · exact ⟨h.2.1, Nat.le_trans (Nat.le_add_left _ _) h.2.2⟩

/-! ## The area's words inside `EnvCells` -/

private theorem cells_ews (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = ((e.eb ↦₆₄* e.ews) ∗
      (((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
        ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
        ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
        ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
        (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws))) := by
  unfold EnvCells
  ac_rfl

private theorem cells_rws (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = ((e.rb ↦₆₄* e.rws) ∗
      (((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
        ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
        ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
        ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
        (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws))) := by
  unfold EnvCells
  ac_rfl

/-- **The area's word list is one conjunct of `EnvCells`** (either area). -/
theorem split_area {S cb : BitVec 64} {e : EnvImg} {ws : List (BitVec 64)} {lim : Nat}
    (ha : Area e cb ws lim) (F : SepProp) : ∃ F', (EnvCells S e ∗ F) = ((cb ↦₆₄* ws) ∗ F') := by
  rcases ha with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> subst h1 <;> subst h2
  · exact ⟨_, by rw [cells_ews S e, sepConj_assoc]⟩
  · exact ⟨_, by rw [cells_rws S e, sepConj_assoc]⟩

/-! ## What `RuleSlot` says about the rule's and the CREC's words -/

/-- **The two records `RuleSlot` names, at word offsets of one area**: the CREC at word `o` (`r = rb + 8 o`,
`CRecOK`) and the rule at word `rr` (`rla = rb + 8 rr`, `RuleAt`). -/
theorem ruleSlot_at {e : EnvImg} {r rb rla : BitVec 64} {ci : CInfoH} {i : Nat} {rl : RecRuleH}
    (h : RuleSlot e r rb ci i rl rla) :
    ∃ ws lim o rr, Area e rb ws lim ∧ CRecOK ws lim o ci ∧ r = rb + BitVec.ofNat 64 (8 * o) ∧
      rla = rb + BitVec.ofNat 64 (8 * rr) ∧ RuleAt ws lim rr rl := by
  obtain ⟨ws, lim, o, harea, hr, hcrec, hex, hget, hrla⟩ := h
  obtain ⟨cvF2, mI, rP, k, rulesF2, hci⟩ := hex
  subst hci
  refine ⟨ws, lim, o, fld (ws.getD (o + 4) 0) 32 32 + 2 * i, harea, hcrec, hr, hrla, ?_⟩
  simp only [recRules] at hget
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.1 hget
  have hk := hcrec.2.2.2.2
  simp only [KindAt] at hk
  exact hv ▸ hk.2.2.2.2.2 i hi

theorem fireAt_zero {ws : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH}
    (h : ConLecheX86.Prove.Env.FireAt ws lim f fi) : f = 0 ↔ fi = RecRuleFireH.plain := by
  cases fi with
  | plain => simp only [ConLecheX86.Prove.Env.FireAt] at h; simp [h]
  | levels lvls =>
    simp only [ConLecheX86.Prove.Env.FireAt] at h
    have hne : f ≠ 0 := by lia
    simp [hne]
  | nested lvls pins =>
    simp only [ConLecheX86.Prove.Env.FireAt] at h
    have hne : f ≠ 0 := by lia
    simp [hne]

/-! ## Obligation A: `cmpl $0, 12(%r13)`, the rule's fire kind -/

/-- **The 32-bit load at byte 12 of a rule's address** (`%r13 = rla`): it reads the rule's FIRE OFFSET, and that u32 is `0` exactly when the rule fires `.plain`.

`ea` is the load's address; the caller's side-goal search produces it as `rla + 12#64` (`fire_off`). -/
theorem fire_off_at {P F : SepProp} {S : BitVec 64} {e : EnvImg} {r rb rla ea : BitVec 64} {ci : CInfoH}
    {i : Nat} {rl : RecRuleH} (h : RuleSlot e r rb ci i rl rla) (hP : P ⊢ EnvCells S e ∗ F)
    (hok : AreaOK e) (hea : ea = rla + 12#64) :
    ∃ v : BitVec 32, X86WP.MemRd (Satisfies P) ea .W32 v ∧
      (v = 0#32 ↔ rl.fire = RecRuleFireH.plain) := by
  obtain ⟨ws, lim, o, rr, harea, hcrec, hr, hrla, hrule⟩ := ruleSlot_at h
  obtain ⟨hlim, hwrap⟩ := hok.at_area harea
  obtain ⟨F', heq⟩ := split_area (S := S) harea F
  have hP' : P ⊢ (rb ↦₆₄* ws) ∗ F' := heq ▸ hP
  have hrr : rr + 2 ≤ lim := hrule.1
  have hk : (ea - rb).toNat = 8 * rr + 12 := by
    subst hea
    rw [hrla, sub_base]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hrd := MemRd.u32_of_words (off := 8 * rr + 12) hP' hk (by lia) (by lia)
  have e1 : (8 * rr + 12) / 8 = rr + 1 := by lia
  have e2 : 8 * ((8 * rr + 12) % 8) = 32 := by lia
  rw [e1, e2] at hrd
  refine ⟨_, hrd, ?_⟩
  rw [bv32_eq_zero, u32hi_toNat]
  exact fireAt_zero hrule.2.2.2.2

/-- **Obligation A** at the address the code forms, `rla + 12`. -/
theorem fire_off {P F : SepProp} {S : BitVec 64} {e : EnvImg} {r rb rla : BitVec 64} {ci : CInfoH}
    {i : Nat} {rl : RecRuleH} (h : RuleSlot e r rb ci i rl rla) (hP : P ⊢ EnvCells S e ∗ F)
    (hok : AreaOK e) :
    ∃ v : BitVec 32, X86WP.MemRd (Satisfies P) (rla + 12#64) .W32 v ∧
      (v = 0#32 ↔ rl.fire = RecRuleFireH.plain) :=
  fire_off_at h hP hok rfl

/-! ## Obligation B: `movl 16(%r12), %esi`, the REC constant's type -/

theorem type_off_at {P F : SepProp} {S : BitVec 64} {e : EnvImg} {r rb rla ea : BitVec 64} {ci : CInfoH}
    {i : Nat} {rl : RecRuleH} (h : RuleSlot e r rb ci i rl rla) (hP : P ⊢ EnvCells S e ∗ F)
    (hok : AreaOK e) (hea : ea = r + 16#64) :
    ∃ v : BitVec 32, X86WP.MemRd (Satisfies P) ea .W32 v ∧ v.toNat = ci.cv.type ∧
      (BitVec.setWidth 64 v).toNat = ci.cv.type := by
  obtain ⟨ws, lim, o, rr, harea, hcrec, hr, hrla, hrule⟩ := ruleSlot_at h
  obtain ⟨hlim, hwrap⟩ := hok.at_area harea
  obtain ⟨F', heq⟩ := split_area (S := S) harea F
  have hP' : P ⊢ (rb ↦₆₄* ws) ∗ F' := heq ▸ hP
  have ho : o + 6 ≤ lim := hcrec.1
  have hk : (ea - rb).toNat = 8 * o + 16 := by
    subst hea
    rw [hr, sub_base]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hrd := MemRd.u32_of_words (off := 8 * o + 16) hP' hk (by lia) (by lia)
  have e1 : (8 * o + 16) / 8 = o + 2 := by lia
  have e2 : 8 * ((8 * o + 16) % 8) = 0 := by lia
  rw [e1, e2] at hrd
  refine ⟨_, hrd, ?_, ?_⟩
  · rw [u32lo_toNat]; exact hcrec.2.2.2.1
  · rw [setWidth64_toNat, u32lo_toNat]; exact hcrec.2.2.2.1

/-- **Obligation B** at the address the code forms, `r + 16`. -/
theorem type_off {P F : SepProp} {S : BitVec 64} {e : EnvImg} {r rb rla : BitVec 64} {ci : CInfoH}
    {i : Nat} {rl : RecRuleH} (h : RuleSlot e r rb ci i rl rla) (hP : P ⊢ EnvCells S e ∗ F)
    (hok : AreaOK e) :
    ∃ v : BitVec 32, X86WP.MemRd (Satisfies P) (r + 16#64) .W32 v ∧ v.toNat = ci.cv.type ∧
      (BitVec.setWidth 64 v).toNat = ci.cv.type :=
  type_off_at h hP hok rfl

end ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot
