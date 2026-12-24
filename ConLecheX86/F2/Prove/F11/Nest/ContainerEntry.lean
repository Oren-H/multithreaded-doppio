import ConLecheX86.F2.Prove.F11.Nest.ContainerCuts
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.CEntry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Ctn

/-- One 8-byte cell split off the bottom of a region. -/
theorem msplit (b : BitVec 64) (n k : Nat) (hn : n = 8 + k) (h : n ≤ 2 ^ 64) :
    memRegion b n = memRegion b 8 ∗ memRegion (b + 8#64) k := by
  subst hn; exact memRegion_split b 8 k h

theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  have e0 : r - BitVec.ofNat 64 72 = r - 72#64 := rfl
  have e1 : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 64#64 + 8#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 32#64 + 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e9, msplit _ 72 64 rfl (by decide), e1, msplit _ 64 56 rfl (by decide), e2,
    msplit _ 56 48 rfl (by decide), e3, msplit _ 48 40 rfl (by decide), e4, msplit _ 40 32 rfl (by decide), e5,
    msplit _ 32 24 rfl (by decide), e6, msplit _ 24 16 rfl (by decide), e7, msplit _ 16 8 rfl (by decide), e8]
  simp only [sepConj_assoc]

/-- A give-up's memory: the frame `R` beside anything (after `F7.Whnf.end_any`). -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- **The memory at a return of `none`**: the return cell, the four saved words, C's slot (and the four untouched
slots) given back to the stack area; the post's parts `A B C`, the caller's frame. -/
theorem hR_lim {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hR : F2.Prove.Env.EnvRep st V img e) (pre : Bool) : aL e pre ≤ (aW e pre).length := by
  cases pre
  · exact hR.rt_le
  · exact hR.et_le

theorem ret_mem9 {m : DataMem} {r lo v0 v4 v5 v6 v7 ra : BitVec 64} {A B C R : SepProp}
    (h72 : lo.toNat + 72 ≤ r.toNat)
    (hm : m ⊨ A ∗ B ∗ C ∗ memRegion lo ((r - 72#64).toNat - lo.toNat) ∗ ((r - 72#64) ↦₆₄ v0) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v5) ∗ ((r - 16#64) ↦₆₄ v6) ∗ ((r - 8#64) ↦₆₄ v7) ∗ (r ↦₆₄ ra) ∗
      (memRegion (r - 64#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8) ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ emp ∗ emp ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame9 h72]
  refine Satisfies.mono ?_ hm
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))) ?_
  xent

open ConLecheX86.Prove.Env ConLecheX86.F2.Prove.Env in
theorem crec_in [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : EnvRep st V img e) (hA : EnvAcc e) :
    ∃ (pre : Bool) (o : Nat), CRecIn e c rax rdx pre o ∧ aL e pre ≤ (aW e pre).length ∧
      (aB e pre).toNat + 8 * (aW e pre).length ≤ 2 ^ 64 ∧ 0 < (aB e pre).toNat ∧
      WrOK (aB e pre) (8 * (aW e pre).length) ∧ ∃ Oth : SepProp, EnvCells S e = (aB e pre ↦₆₄* aW e pre) ∗ Oth := by
  obtain ⟨o, ⟨hax, hdx, hcr⟩ | ⟨hax, hdx, hcr⟩⟩ := hc
  · refine ⟨true, o, ⟨hax, hdx, hcr⟩, hR.et_le, hR.eb_geom.2, hR.eb_geom.1, hA.1, ?_⟩
    exact ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), by simp only [EnvCells, aB, aW]; ac_rfl⟩
  · refine ⟨false, o, ⟨hax, hdx, hcr⟩, hR.rt_le, (Nat.le_of_lt hR.rb_geom.2), hR.rb_geom.1, hA.2.2.2, ?_⟩
    exact ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), by simp only [EnvCells, aB, aW]; ac_rfl⟩

open ConLecheX86.Prove.Env ConLecheX86.F2.Prove.Env in
/-- The kind byte 4 is an inductive's. -/
theorem kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 4) : ∃ cvF2 capsF2, c = .indInfo cvF2 capsF2 := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | indInfo cvF2 capsF2 => exact ⟨cvF2, capsF2, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

open ConLecheX86.Prove.Env ConLecheX86.F2.Prove.Env in
/-- A kind byte other than 4 is not an inductive's. -/
theorem kind_ne4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 ≠ 4) : ∀ cvF2 capsF2, c ≠ .indInfo cvF2 capsF2 := by
  rintro cvF2 capsF2 rfl
  exact hk hc.2.2.2.2.1

theorem lo_val {w : BitVec 64} {v : Nat} (h : fld w 0 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
  simp only [BitVec.toNat_setWidth]; lia

theorem hi_val {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : fld w 32 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k))).toNat = v := by
  subst hk
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

theorem tag_byte (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = ConLecheX86.Prove.Store.fld w 0 8 := by
  simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]

theorem fld32_lt (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-! ## Stack slots and the CTS room as words -/

theorem cells_words : ∀ (k : Nat) (a : BitVec 64),
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws)
  | 0, a => by
    rw [cells_zero]
    exact entails_trans (pure_intro (φ := ([] : List (BitVec 64)).length = 0) rfl)
      (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = 0⌝ ∗ (a ↦₆₄* ws)) [])
  | k + 1, a => by
    rw [cells_succ]
    refine sepExists_elim fun v => ?_
    refine entails_trans (sepConj_mono (entails_refl _) (cells_words k (a + 8#64))) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = k + 1⌝ ∗ (a ↦₆₄* ws))
      (v :: ws))
    exact entails_trans (entails_refl _) (pure_intro (by simp [hl]))

/-- A region of `8 k` bytes is `k` words (some words). -/
theorem region_words (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  rw [memRegion_cells a k h]; exact cells_words k a

/-- The room after an allocation of `n` bytes (`n ≤ lim - top`, a multiple of 8). -/
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

section
variable [XHost]

/-- A pure fact of the memory assertion, taken out (the assertion first brought to `⌜φ⌝ ∗ P'`). -/
theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- An 8-byte region of the assertion opened as a cell of some value. -/
theorem wpS_open_cell {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P B : SepProp} {a : BitVec 64} (he : P ⊢ memRegion a 8 ∗ B)
    (h : ∀ w : BitVec 64, wpS p Q E s (SepProp.Satisfies ((a ↦₆₄ w) ∗ B))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have he' : P ⊢ ∃∗ w : BitVec 64, (a ↦₆₄ w) ∗ B := by
    refine entails_trans he ?_
    rw [memRegion_eight, sepExists_sepConj]
    exact entails_refl _
  obtain ⟨hh, ⟨w, hw⟩, hk⟩ := SepProp.Satisfies.mono he' hm
  exact h w m ⟨hh, hw, hk⟩

/-- A region of `8 k` bytes of the assertion opened as `k` words. -/
theorem wpS_open_words {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P B : SepProp} {a : BitVec 64} {k : Nat} (hk : 8 * k ≤ 2 ^ 64)
    (he : P ⊢ memRegion a (8 * k) ∗ B)
    (h : ∀ ws : List (BitVec 64), ws.length = k → wpS p Q E s (SepProp.Satisfies ((a ↦₆₄* ws) ∗ B))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have he' : P ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ ((a ↦₆₄* ws) ∗ B) := by
    refine entails_trans he ?_
    refine entails_trans (sepConj_mono_left (region_words a k hk)) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_
      (sepExists_intro (P := fun ws : List (BitVec 64) => ⌜ws.length = k⌝ ∗ ((a ↦₆₄* ws) ∗ B)) ws)
    rw [sepConj_assoc]
    exact entails_refl _
  obtain ⟨hh, ⟨ws, hw⟩, hk'⟩ := SepProp.Satisfies.mono he' hm
  dsimp only at hw
  rw [SepProp.pure_sepConj] at hw
  exact h ws hw.1 m ⟨hh, hw.2, hk'⟩

/-- The CTS room of `8 + 24 n` bytes opened as its `1 + 3 n` words (the count word and the entries' words). -/
theorem wpS_open_cts {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P B : SepProp} {a : BitVec 64} {n : Nat} (hk : 8 + 24 * n ≤ 2 ^ 64)
    (he : P ⊢ memRegion a (8 + 24 * n) ∗ B)
    (h : ∀ (w0 : BitVec 64) (cw : List (BitVec 64)), cw.length = 3 * n →
      wpS p Q E s (SepProp.Satisfies ((a ↦₆₄* (w0 :: cw)) ∗ B))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  refine wpS_open_words (k := 3 * n + 1) (by lia)
    (by rw [show 8 * (3 * n + 1) = 8 + 24 * n by lia]; exact he) ?_
  intro ws hl
  cases ws with
  | nil => simp at hl
  | cons w0 cw => exact h w0 cw (by simp at hl; lia)

end

/-- `rdi` of the allocation: `8 + 24 n` (`leaq (%rbp,%rbp,2)`, `shlq $3`, `addq $8`). -/
theorem rdi_val {n : Nat} (_hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n * 2#64) <<< 3 + 8#64 = BitVec.ofNat 64 (8 + 24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  lia

end ConLecheX86.F2.Prove.F11.Nest.CEntry

namespace ConLecheX86.F2.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Ctn

open ConLecheX86.F2.Prove.F11.Nest.CEntry
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer (code)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 80 ≤ nd)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T L nd a R ra t).Region ((nestContainerC T L nd).Outcome 0 a R ra t) .entry := by
  have hk' : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer.code_ib_nest_container k := hk
  xenter hk'
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hnm⟩, hrep, hφ, hlim, hneed, hroom⟩, hE⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  rw [show (nestContainerC T L nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ emp ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl,
    emp_sepConj, ← hsp, frame9 h72]
  xrun hk'
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨vC, hvC⟩ := hnm
  have hC32 : (a.a.C : Nat) < 2 ^ 32 := by
    have := (handle_bounds hrep.1.wf hvC).2; simp only [Handle] at this; exact this
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = a.a.C := by
    have h32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hC32
    simp only [BitVec.toNat_setWidth]
    lia
  have hφ64 : a.φ < 2 ^ 64 := by unfold fuelTop at hφ; lia
  refine wpS_callEnvFindI T L (F := ?fr1) (by xtgt) hef a a.x a.σ a.φ a.rt emp a.a.C ?mem1 h14 h15 hrdi ⟨vC, hvC⟩
    hrep hφ64 hka harea' (by rw [hr72]; lia) (by rw [hr72]; lia) hdf ?ret1 ?end1
  case mem1 =>
    simp only [IAt]
    xent
  case end1 =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case ret1 =>
  intro s2 φ2 hφ2 hfa2 hdi2 _ _ _
  simp only [IAt, ConLecheX86.F2.Prove.F7.KCells, L.cells]
  unfold FindAns at hfa2
  cases hfv : a.fe.findV a.σ.store a.a.C with
  | none =>
    simp only [hfv] at hfa2
    obtain ⟨hax2, hdx2⟩ := hfa2
    xrun hk'
    xend
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (sig := ctnSig nd) none a.σ a.x φ2 a.rt ?_ rfl ?_ ?_
      ⟨CModel.container_none T (fun cvF2 capsF2 h => by rw [hfv] at h; cases h), ?_, hrep,
        ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka, Store.Ext.refl _, hφ2, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ rfl ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · exact hsaved
    · exact hkept
    · show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64; decide
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim φ2 false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ emp ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
      rw [← hsp, Nat.sub_self, memRegion_zero]
      simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells]
      exact ret_mem9 h72 hm
  | some ciF2 =>
    simp only [hfv] at hfa2
    obtain ⟨pre, o, ⟨hax, hdx, hcr⟩, hlimw, hbg, hb0, hwb, Oth, hEC⟩ :=
      crec_in (S := a.S) hfa2 (L.ok _ _ _ _ hrep.2.2.1) (L.acc _ _ _ hka.2.2.1)
    have ho6 := hcr.1
    have hax' : s2.regs.rax.toBitVec = aB (L.img a.x.env) pre + BitVec.ofNat 64 (8 * o) := hax
    have hdx' : s2.regs.rdx.toBitVec = aB (L.img a.x.env) pre := hdx
    have hraxN : s2.regs.rax.toBitVec.toNat = (aB (L.img a.x.env) pre).toNat + 8 * o := by
      rw [hax', BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hEnvR := L.ok _ _ _ _ hrep.2.2.1
    have hlw := hR_lim hEnvR
    rw [hEC]
    have i0d : (s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat / 8 = o := by
      rw [BitVec.toNat_sub, hraxN]; lia
    have i24d : (s2.regs.rax.toBitVec + 24#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 3 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
    have i36d : (s2.regs.rax.toBitVec + 36#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
    have i36m : (s2.regs.rax.toBitVec + 36#64 - aB (L.img a.x.env) pre).toNat % 8 = 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
    xstep 8
    ·
      exfalso
      have h0 : s2.regs.rax.toBitVec = 0#64 := by assumption
      have := congrArg BitVec.toNat h0
      rw [hraxN, BitVec.toNat_ofNat] at this
      lia
    ·
      have hb : (BitVec.setWidth 8 ((aW (L.img a.x.env) pre).getD
          ((s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat / 8) 0#64) == 4#8) = false := by assumption
      rw [i0d] at hb
      have hk4 : fld ((aW (L.img a.x.env) pre).getD o 0) 0 8 ≠ 4 := by
        intro h4
        have e : BitVec.setWidth 8 ((aW (L.img a.x.env) pre).getD o 0#64) = 4#8 :=
          BitVec.eq_of_toNat_eq (by rw [tag_byte]; exact h4)
        rw [e] at hb; exact absurd hb (by decide)
      have hni := kind_ne4 hcr hk4
      xrun hk'
      xend
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (sig := ctnSig nd) none a.σ a.x φ2 a.rt ?_ rfl ?_ ?_
        ⟨CModel.container_none T (fun cvF2 capsF2 h => hni cvF2 capsF2 (Option.some.inj (hfv.symm.trans h))), ?_, hrep,
          ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka, Store.Ext.refl _, hφ2, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ rfl ?_
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · exact hsaved
      · exact hkept
      · show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64; decide
      · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim φ2 false ∗
          IbRoom a.S a.rb a.rt a.rl ∗ emp ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
        rw [← hsp, Nat.sub_self, memRegion_zero]
        simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells]
        rw [hEC]
        exact ret_mem9 h72 hm
    ·
      have hb4 : BitVec.setWidth 8 ((aW (L.img a.x.env) pre).getD
          ((s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat / 8) 0#64) = 4#8 := by assumption
      rw [i0d] at hb4
      have hk4 : fld ((aW (L.img a.x.env) pre).getD o 0) 0 8 = 4 := by
        have := congrArg BitVec.toNat hb4; rw [tag_byte] at this; exact this
      obtain ⟨cvF2, capsF2, rfl⟩ := kind4 hcr hk4
      obtain ⟨-, -, -, -, hnp, -, -, hls⟩ := hcr.2.2.2.2
      obtain ⟨hpl, hcnt, -⟩ := hls
      simp only [ConLecheX86.Prove.Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at hcnt
      have hp32 := fld32_lt ((aW (L.img a.x.env) pre).getD (o + 4) 0) 32
      have hn32 : capsF2.ctors.length < 2 ^ 32 := by
        have := fld32_lt ((aW (L.img a.x.env) pre).getD
          (ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 4) 0) 32 32) 0) 0
        lia
      have hnp32 : capsF2.nparams < 2 ^ 32 := by
        have := fld32_lt ((aW (L.img a.x.env) pre).getD (o + 3) 0) 0; lia
      have hlwp : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 4) 0) 32 32 + 1 ≤
          (aW (L.img a.x.env) pre).length := by
        unfold ConLecheX86.Prove.Env.listWords at hpl; lia
      have hnpc : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD (o + 3) 0#64)) =
          BitVec.ofNat 64 capsF2.nparams :=
        BitVec.eq_of_toNat_eq (by
          rw [lo_val (w := (aW (L.img a.x.env) pre).getD (o + 3) 0#64) hnp, BitVec.toNat_ofNat]; lia)
      have hrcx : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD (o + 4) 0#64 >>> (8 * 4))) =
          BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 4) 0) 32 32) :=
        BitVec.eq_of_toNat_eq (by
          rw [hi_val (w := (aW (L.img a.x.env) pre).getD (o + 4) 0#64)
            (v := ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 4) 0) 32 32) rfl rfl,
            BitVec.toNat_ofNat]; lia)
      rw [i24d, i36d, i36m, hnpc, hrcx, hdx']
      generalize hpdef : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 4) 0) 32 32 = p at *
      xstep 1
      have hpN : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; lia
      have hrbp : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD p 0#64)) =
          BitVec.ofNat 64 capsF2.ctors.length :=
        BitVec.eq_of_toNat_eq (by
          rw [lo_val (w := (aW (L.img a.x.env) pre).getD p 0#64) (v := capsF2.ctors.length) hcnt,
            BitVec.toNat_ofNat]; lia)
      rw [hpN, hrbp]
      xrun hk'
      rw [rdi_val hn32]
      have hlo' : s.regs.rsp.toBitVec - 72#64 -
          BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) = a.lo := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr72]; lia
      have hr8 : round8 (8 + 24 * capsF2.ctors.length) = 8 + 24 * capsF2.ctors.length := by unfold round8; lia
      have hrdiN : (BitVec.ofNat 64 (8 + 24 * capsF2.ctors.length)).toNat = 8 + 24 * capsF2.ctors.length := by
        rw [BitVec.toNat_ofNat]; lia
      xcallRe hal with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
      case room => exact (s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat
      case hroom => rw [hr72]; lia
      case hD => lia
      case hmem =>
        simp only [Reg64s.get64, ibAllocC, callEntry_r14']
        rw [hlo', h14]
        xent
      case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hr72]; lia
      case hdf => rfl
      case hargs => exact hroom
      case hacc => show IbRoomAcc s.regs.r14.toBitVec a.rt a.rl; rw [h14]; exact hra
      case hstk =>
        simp only [Reg64s.get64]
        exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
        · exact end_any' hm' (by xent)
      case hret =>
        intro s3 hres
        obtain ⟨hrax3, -⟩ := hres
        have hrax3' : s3.regs.rax.toBitVec = a.rt := hrax3
        refine wpS_sat_pure (by
          conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hal1 => ?_)
        simp only [Reg64s.get64, callEntry_r14', callEntry_rdi'] at hal1 ⊢
        rw [hrdiN] at hal1
        rw [hrdiN, hr8, hlo', h14]
        obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hal1.1 (by lia)
        refine wpS_open_cts (a := a.rt) (n := capsF2.ctors.length) (B := ?fb1) (by lia) (by xent)
          (fun w0 cw hcw => ?_)
        refine wpS_open_cell (a := s.regs.rsp.toBitVec - 64#64) (B := ?fb2) (by xent) (fun w8 => ?_)
        refine wpS_open_cell (a := s.regs.rsp.toBitVec - 56#64) (B := ?fb3) (by xent) (fun w16 => ?_)
        xrun hk'
        have hrbx : aB (L.img a.x.env) pre + BitVec.ofNat 64 p * 8#64 = lcA T L a ⟨pre, o, cvF2, capsF2⟩ := by
          simp only [lcA, eI]
          rw [hpdef]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          lia
        have hCv : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 a.a.C :=
          BitVec.eq_of_toNat_eq (by rw [hrdi, BitVec.toNat_ofNat]; lia)
        obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
        xcut (.loop ⟨pre, o, cvF2, capsF2⟩ ⟨0, φ2, [], w0, cw, w8, w16⟩)
        · unfold LoopRegs
          refine ⟨?_, hrbx, ?_, rfl, rfl, Nat.zero_le _, Nat.le_refl 0, h14', h15', rfl, hkept,
            by rw [← h14']; exact h14, by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩,
            by rw [← hsp]; exact hal16, hfv, hcr, rfl, hcw, ?_, hφ2, ?_, ?_, hroom8⟩
          · show t.regs.rsp.toBitVec = (s.regs.rsp.toBitVec - 72#64) + 72#64
            rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · show (BitVec.ofNat 64 capsF2.ctors.length).toNat = capsF2.ctors.length
            rw [BitVec.toNat_ofNat]; lia
          · exact ⟨⟨by simp, fun j hj => by simp at hj⟩, fun j hj => by simp at hj, fun c hc => by simp at hc⟩
          · show (a.rt + BitVec.ofNat 64 (8 + 24 * capsF2.ctors.length)).toNat ≤ a.rl.toNat
            rw [ht8]; lia
          · show a.rt.toNat + 8 + 24 * capsF2.ctors.length ≤ a.rl.toNat
            lia
        · have e72 : s.regs.rsp.toBitVec - 72#64 + 72#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e64 : s.regs.rsp.toBitVec - 72#64 + 64#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e56 : s.regs.rsp.toBitVec - 72#64 + 56#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e48 : s.regs.rsp.toBitVec - 72#64 + 48#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e40 : s.regs.rsp.toBitVec - 72#64 + 40#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e32 : s.regs.rsp.toBitVec - 72#64 + 32#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e24 : s.regs.rsp.toBitVec - 72#64 + 24#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e16 : s.regs.rsp.toBitVec - 72#64 + 16#64 = s.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e8 : s.regs.rsp.toBitVec - 72#64 + 8#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, L.cells, nPcOf, topC]
          rw [hEC]
          rw [hrax3', hCv, hbx, hbp, h12, h13] at hm
          show m ⊨ ((s.regs.rsp.toBitVec - 72#64 + 72#64) ↦₆₄ ra.toBitVec) ∗ _
          rw [e72, e64, e56, e48, e40, e32, e24, e16, e8]
          xsep hm
        · show capsF2.ctors.length - 0 < 2 ^ 64
          lia

end ConLecheX86.F2.Prove.F11.Nest.Ctn
