import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvCode
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F11.Rfv.TopM

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc numW numCells_ents setEnts setEnts_ok)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW Again wpS_callDoor leafCode numCells_two setMark setMark_ok)
open ConLecheX86.F2.Prove.Walk (TwoSt TwoOK TwoWalk TwoCells TwoAcc OldCells)
open ConLecheX86.F2.Prove.F11.Replace (Left)

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

variable [XHost]

/-! ## The induction on the reservation -/

/-- **The three functions of the cycle at every reservation**, from the step at each reservation `dd` given all
smaller ones. -/
theorem rfv_induct {V : Tables2} {dm : Nat}
    (h : ∀ dd, RBelow V dm dd → ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goC V dm dd) (RBack goRun dd) dd (Kraken.Labels.label! "ib_replace_fvars_go") ∧
      ConLecheX86.F2.Prove.Walk.Whole.MeetsW (fvAtC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_fv_map_at") ∧
      ConLecheX86.F2.Prove.Walk.Whole.MeetsW (holeC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_nest_hole_img")) :
    ∀ dd, ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goC V dm dd) (RBack goRun dd) dd (Kraken.Labels.label! "ib_replace_fvars_go") ∧
      ConLecheX86.F2.Prove.Walk.Whole.MeetsW (fvAtC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_fv_map_at") ∧
      ConLecheX86.F2.Prove.Walk.Whole.MeetsW (holeC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_nest_hole_img") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact h dd (fun dd' h' => ih dd' h')

/-! ## The statement -/

theorem pre_eq (V : Tables2) (dm dd : Nat) (x : TA V) (t : MachineData) :
    (rfvTopC V dm dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (NumCells t.regs.r14.toBitVec x.nst.n ∗ OldCells t.regs.r14.toBitVec x.nst ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8)) ∗
      FvRO t.regs.rdi.toBitVec x.F) := rfl

omit [XHost] in
theorem numW_step (N : Nat) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [numW, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem numW_turn {N : Nat} (hN : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : numW N + 65536#32 = numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat hN, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat (by decide), show N = 65535 by lia]
  rfl

/-! ## The FVMAP record, opened -/

/-- The kind word of a map's record (`FM_KIND`). -/
def kindW : FvMap → BitVec 64
  | .holeImg .. => 0#64
  | .keyMap .. => 1#64
  | .erase => 2#64
  | .canon .. => 3#64

def ExtraW : FvMap → List (BitVec 64) → Prop
  | .holeImg _ _ n, mw => (mw.getD 3 0#64).toNat = n
  | .keyMap ds holes, mw => (mw.getD 2 0#64).toNat = ds.length ∧ (mw.getD 4 0#64).toNat = holes.length
  | .erase, _ => True
  | .canon pfvs, mw => (mw.getD 2 0#64).toNat = pfvs.length

def FvRest : FvMap → List (BitVec 64) → SepProp
  | .holeImg ctx prog _, mw => NctxRO (mw.getD 1 0#64) ctx ∗ HolesRO (mw.getD 2 0#64 + 8#64) prog
  | .keyMap ds holes, mw => HsRO (mw.getD 1 0#64) ds ∗ HsRO (mw.getD 3 0#64) holes
  | .erase, _ => emp
  | .canon pfvs, mw => HsRO (mw.getD 1 0#64) pfvs

/-- The facts of an opened record `mw` at `M`. -/
def OpenF (M : BitVec 64) (F : FvMap) (mw : List (BitVec 64)) : Prop :=
  mw.length = 5 ∧ mw.getD 0 0#64 = kindW F ∧ RdOK M 40 ∧ ExtraW F mw

theorem fvRO_open_holds {M : BitVec 64} {F : FvMap} {h : Heap} (hh : (FvRO M F).holds h) :
    ∃ mw, OpenF M F mw ∧ ((M ↦₆₄ᵣ* mw) ∗ FvRest F mw).holds h := by
  cases F with
  | holeImg ctx prog n =>
    obtain ⟨mw, hmw⟩ := hh
    dsimp only at hmw
    rw [pure_sepConj] at hmw
    obtain ⟨⟨h1, h2, h3, h4⟩, hmw⟩ := hmw
    exact ⟨mw, ⟨h1, h2, h4, h3⟩, hmw⟩
  | keyMap ds holes =>
    obtain ⟨mw, hmw⟩ := hh
    dsimp only at hmw
    rw [pure_sepConj] at hmw
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hmw⟩ := hmw
    exact ⟨mw, ⟨h1, h2, h5, h3, h4⟩, hmw⟩
  | erase =>
    obtain ⟨mw, hmw⟩ := hh
    dsimp only at hmw
    rw [pure_sepConj] at hmw
    obtain ⟨⟨h1, h2, h3⟩, hmw⟩ := hmw
    refine ⟨mw, ⟨h1, h2, h3, trivial⟩, ?_⟩
    show ((M ↦₆₄ᵣ* mw) ∗ emp).holds h
    rw [sepConj_emp]; exact hmw
  | canon pfvs =>
    obtain ⟨mw, hmw⟩ := hh
    dsimp only at hmw
    rw [pure_sepConj] at hmw
    obtain ⟨⟨h1, h2, h3, h4⟩, hmw⟩ := hmw
    exact ⟨mw, ⟨h1, h2, h4, h3⟩, hmw⟩

/-- The record closed again from its opened form. -/
theorem fvRO_close {M : BitVec 64} {F : FvMap} {mw : List (BitVec 64)} (hf : OpenF M F mw) :
    (M ↦₆₄ᵣ* mw) ∗ FvRest F mw ⊢ FvRO M F := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  intro h hh
  cases F with
  | holeImg ctx prog n =>
    refine ⟨mw, ?_⟩
    dsimp only
    rw [pure_sepConj]; exact ⟨⟨h1, h2, h4, h3⟩, hh⟩
  | keyMap ds holes =>
    refine ⟨mw, ?_⟩
    dsimp only
    rw [pure_sepConj]; exact ⟨⟨h1, h2, h4.1, h4.2, h3⟩, hh⟩
  | erase =>
    refine ⟨mw, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    have hh' : ((M ↦₆₄ᵣ* mw) ∗ emp).holds h := hh
    rw [sepConj_emp] at hh'; exact hh'
  | canon pfvs =>
    refine ⟨mw, ?_⟩
    dsimp only
    rw [pure_sepConj]; exact ⟨⟨h1, h2, h4, h3⟩, hh⟩

theorem fvRO_open (M : BitVec 64) (F : FvMap) :
    FvRO M F ⊢ ∃∗ mw, ⌜OpenF M F mw⌝ ∗ ((M ↦₆₄ᵣ* mw) ∗ FvRest F mw) := by
  intro h hh
  obtain ⟨mw, hof, hf⟩ := fvRO_open_holds hh
  refine ⟨mw, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨hof, hf⟩

theorem wpS_fvRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : BitVec 64} {F : FvMap} {Z : SepProp}
    (h : ∀ mw, OpenF M F mw → wpS p Q E s (Satisfies ((M ↦₆₄ᵣ* mw) ∗ (FvRest F mw ∗ Z)))) :
    wpS p Q E s (Satisfies (FvRO M F ∗ Z)) := by
  intro m hm
  have hm' := Satisfies.mono (sepConj_mono_left (fvRO_open M F)) hm
  obtain ⟨hh, hP, hk⟩ := hm'
  rw [sepExists_sepConj] at hP
  obtain ⟨mw, hP⟩ := hP
  dsimp only at hP
  rw [sepConj_assoc, pure_sepConj] at hP
  obtain ⟨hof, hP⟩ := hP
  rw [sepConj_assoc] at hP
  exact h mw hof m ⟨hh, hP, hk⟩

omit [XHost] in
/-- A record of kind word 0 is a hole map. -/
theorem kind_zero {F : FvMap} (h : kindW F = 0#64) : ∃ ctx prog n, F = .holeImg ctx prog n := by
  cases F with
  | holeImg ctx prog n => exact ⟨ctx, prog, n, rfl⟩
  | keyMap => exact absurd h (by simp only [kindW]; decide)
  | erase => exact absurd h (by simp only [kindW]; decide)
  | canon => exact absurd h (by simp only [kindW]; decide)

omit [XHost] in
/-- A record of another kind walks at level 0. -/
theorem kind_ne {F : FvMap} (h : kindW F ≠ 0#64) : LevelOK F 0 ∧ ConLecheX86.Prove.F11.Replace.FvMap.atLevel F 0 = F := by
  cases F with
  | holeImg => exact absurd rfl h
  | keyMap => exact ⟨rfl, rfl⟩
  | erase => exact ⟨rfl, rfl⟩
  | canon => exact ⟨rfl, rfl⟩

/-! ## The stack -/

omit [XHost] in
theorem sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub16_8 (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub24_8 (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The grant of the top: the two pushed words, the pad word, the walk's return slot, the walk's grant `dd`.
(`bv_omega` only on the closed address facts above: in this context it does not terminate.) -/
theorem grant5 (r : BitVec 64) {dd : Nat} (hd : dd + 32 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 32)) (dd + 32) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 dd) dd))) := by
  rw [region_top_split (n := 8) (by lia) hd, show dd + 32 - 8 = dd + 24 by lia,
    region_top_split (r := r - 8#64) (d := dd + 24) (n := 8) (by lia) (by lia),
    show dd + 24 - 8 = dd + 16 by lia, sub8_8,
    region_top_split (r := r - 16#64) (d := dd + 16) (n := 8) (by lia) (by lia),
    show dd + 16 - 8 = dd + 8 by lia, sub16_8,
    region_top_split (r := r - 24#64) (d := dd + 8) (n := 8) (by lia) (by lia),
    show dd + 8 - 8 = dd by lia, sub24_8]

theorem grantC (r : BitVec 64) {dd : Nat} (h80 : 80 ≤ dd + 32) (hd : dd + 32 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 32)) (dd + 32) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 80#64) 64 ∗ memRegion (r - 80#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48))) := by
  rw [region_top_split (n := 8) (by lia) hd, show dd + 32 - 8 = dd + 24 by lia,
    region_top_split (r := r - 8#64) (d := dd + 24) (n := 8) (by lia) (by lia),
    show dd + 24 - 8 = dd + 16 by lia, sub8_8,
    region_top_split (r := r - 16#64) (d := dd + 16) (n := 64) (by lia) (by lia),
    show dd + 16 - 64 = dd - 48 by lia, show r - 16#64 - BitVec.ofNat 64 64 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- A callee's stack `f` bytes below the entry's. -/
theorem stk_below {D d f : Nat} {r : BitVec 64} (h : StackAt D r) (hf : f + d ≤ D) (hD : D < 2 ^ 64) :
    StackAt d (r - BitVec.ofNat 64 f) := by
  have hr := r.isLt
  have e : ((r - BitVec.ofNat 64 f - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 D)).toNat = D - f - d := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

omit [XHost] in
theorem sub8_8' (r : BitVec 64) : r - 8#64 - 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem lt32_of_shr {w : BitVec 64} (h : w >>> 32 = 0#64) : w.toNat < 2 ^ 32 := by
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at e
  have := w.isLt
  lia

omit [XHost] in
theorem al16 {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - 16#64).toNat % 16 = 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem add16 (r : BitVec 64) : r - 16#64 + 16#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub_call32 (r : BitVec 64) : r - 16#64 - 8#64 - 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem toNat_sub32 {r : BitVec 64} (h : 32 ≤ r.toNat) : (r - 32#64).toNat = r.toNat - 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
theorem sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := sat_openE hm; h a m hm'

omit [XHost] in
theorem sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

omit [XHost] in
theorem p16_8 (r : BitVec 64) : r + 16#64 - 8#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem p16_16 (r : BitVec 64) : r + 16#64 - 16#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem p16_24 (r : BitVec 64) : r + 16#64 - 24#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem p16_32 (r : BitVec 64) : r + 16#64 - 32#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub16_add8 (r : BitVec 64) : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem p24 (r : BitVec 64) : r + 24#64 = r + 16#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem al8 {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - 8#64).toNat % 16 = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The ends -/

omit [XHost] in
theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
local macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

def Later {V : Tables2} (x : TA V) (t : MachineData) (y : TA V) (s : MachineData) : Prop :=
  y.F = x.F ∧ y.lim = x.lim ∧ y.nst.wb = x.nst.wb ∧ Grow2 x.img y.img ∧
    ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat y.st = ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat x.st ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi

abbrev DoorB (V : Tables2) (dm dd : Nat) : TA V → SepProp → Int64 → MachineData → MachineState → Prop := Again (rfvTopC V dm dd) (dd + 32) Later (Kraken.Labels.label! "ib_replace_fvars_b")

abbrev TopOut (V : Tables2) (dm dd : Nat) (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (rfvTopC V dm dd) (DoorB V dm dd) (dd + 32) x R ra t st

theorem top_end {V : Tables2} {dm dd : Nat} {x : TA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) : TopOut V dm dd x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩)

theorem top_ret {V : Tables2} {dm dd : Nat} {x : TA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c' : TwoSt) (hd : dd + 32 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ TwoOK c' ∧ c'.wb = x.nst.wb)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 32)) (dd + 32) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ TwoWalk t.regs.r14.toBitVec x.lim c' ∗ FvRO t.regs.rdi.toBitVec x.F) ∗ R)) :
    TopOut V dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩)
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right c' (SepProp.pure_intro hres))))

theorem grant_step (r : BitVec 64) (a b d : Nat) (hb : b = a + 8) (hd : 8 + d < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 a - BitVec.ofNat 64 (8 + d)) (8 + d) = memRegion (r - BitVec.ofNat 64 b) 8 ∗ memRegion (r - BitVec.ofNat 64 b - BitVec.ofNat 64 d) d := by
  rw [region_top_split (r := r - BitVec.ofNat 64 a) (n := 8) (by lia) hd, show 8 + d - 8 = d by lia,
    show r - BitVec.ofNat 64 a - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 b by
      subst hb; apply BitVec.eq_of_toNat_eq; have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia]

theorem grant7 (r : BitVec 64) {dd : Nat} (h80 : 80 ≤ dd + 32) (hd : dd + 32 < 2 ^ 64) : memRegion (r - BitVec.ofNat 64 (dd + 32)) (dd + 32) =
    memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
      memRegion (r - 56#64 - BitVec.ofNat 64 (8 + (dd - 32))) (8 + (dd - 32)))))))) := by
  have e0 : r - BitVec.ofNat 64 (dd + 32) = r - BitVec.ofNat 64 0 - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (dd - 32))))))))) := by
    rw [show 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (dd - 32)))))))) = dd + 32 by lia]; congr 1; exact (BitVec.sub_zero r).symm
  rw [e0, show dd + 32 = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (dd - 32)))))))) by lia, grant_step r 0 8 _ rfl (by lia), grant_step r 8 16 _ rfl (by lia), grant_step r 16 24 _ rfl (by lia),
    grant_step r 24 32 _ rfl (by lia), grant_step r 32 40 _ rfl (by lia), grant_step r 40 48 _ rfl (by lia), grant_step r 48 56 _ rfl (by lia)]

theorem grant7p (p : BitVec 64) {dd : Nat} (h80 : 80 ≤ dd + 32) (hd : dd + 32 < 2 ^ 64) : memRegion (p + 48#64 - BitVec.ofNat 64 (dd + 32)) (dd + 32) =
    memRegion (p + 40#64) 8 ∗ (memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗ (memRegion (p + 16#64) 8 ∗ (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗ (memRegion (p - 8#64) 8 ∗
      memRegion (p - 8#64 - BitVec.ofNat 64 (8 + (dd - 32))) (8 + (dd - 32)))))))) := by
  rw [grant7 _ h80 hd, show p + 48#64 - 8#64 = p + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p + 48#64 - 16#64 = p + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show p + 48#64 - 24#64 = p + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p + 48#64 - 32#64 = p + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show p + 48#64 - 40#64 = p + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p + 48#64 - 48#64 = p by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show p + 48#64 - 56#64 = p - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem grant7q (q : BitVec 64) {dd : Nat} (h80 : 80 ≤ dd + 32) (hd : dd + 32 < 2 ^ 64) : memRegion (q + 56#64 - BitVec.ofNat 64 (dd + 32)) (dd + 32) =
    memRegion (q + 48#64) 8 ∗ (memRegion (q + 40#64) 8 ∗ (memRegion (q + 32#64) 8 ∗ (memRegion (q + 24#64) 8 ∗ (memRegion (q + 16#64) 8 ∗ (memRegion (q + 8#64) 8 ∗ (memRegion q 8 ∗
      memRegion (q - BitVec.ofNat 64 (8 + (dd - 32))) (8 + (dd - 32)))))))) := by
  rw [grant7 _ h80 hd, show q + 56#64 - 8#64 = q + 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q + 56#64 - 16#64 = q + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show q + 56#64 - 24#64 = q + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q + 56#64 - 32#64 = q + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show q + 56#64 - 40#64 = q + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q + 56#64 - 48#64 = q + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show q + 56#64 - 56#64 = q by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem wpS_openE1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ (P a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨g, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact h a m ⟨g, hh, hk⟩

theorem wpS_pure1 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ (C ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨g, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact h hh.1 m ⟨g, hh.2, hk⟩

/-! ## The cut table -/

inductive Cut (V : Tables2)
  | entry
  | run (c : NumSt)
  | go (c : NumSt) (mw : List (BitVec 64))
  | full (e : BitVec 32) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c' : NumSt)

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (dm dd : Nat) (x : TA V) (t : MachineData) : Prop :=
  t.df = false ∧ (rfvTopC V dm dd).args x t ∧ (rfvTopC V dm dd).acc x t ∧ StackOK (dd + 32) t ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd + 32 < 2 ^ 64

def Begun {V : Tables2} (x : TA V) (c : NumSt) : Prop := RfvM x.F x.st c.num c

abbrev goArg {V : Tables2} (x : TA V) (c : NumSt) : RA V := ⟨x.st, x.img, x.vi, x.F, setEnts c 0#32, x.lim⟩

structure LeftOK {V : Tables2} (x : TA V) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c' : NumSt) : Prop where
  left : Left (ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat) x.st st'
  img : StoreImgOK2 st' img'
  vok : V.ok st' img' vi'
  vacc : V.acc t.regs.r14.toBitVec vi'
  grow : Grow2 x.img img'
  num : NumOK c'

def cuts (V : Tables2) (dm dd : Nat) (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "ib_replace_fvars__door"
    | .run .. => "ib_replace_fvars__run"
    | .go .. => "ib_replace_fvars__go"
    | .full .. => "ib_replace_fvars__full"
  pre
    | .entry => fun s => s = t ∧ TFacts V dm dd x t
    | .run c => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ TFacts V dm dd x t ∧ Begun x c
    | .go c mw => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 48#64 ∧ s.regs.rbx = t.regs.rdi ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ TFacts V dm dd x t ∧ Begun x c ∧
        OpenF s.regs.rbx.toBitVec x.F mw ∧ LevelOK x.F s.regs.r12.toBitVec.toNat ∧
        s.regs.r12.toBitVec.toNat ≤ 65534 ∧ ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F s.regs.r12.toBitVec.toNat = x.F
    | .full _ st' img' vi' c' => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        TFacts V dm dd x t ∧ LeftOK x t st' img' vi' c'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 32)) (dd + 32) ∗ ((rfvTopC V dm dd).pre x t.noMem ∗ R))
    | .run c => fun s => SepProp.Satisfies (FvRO s.regs.rdi.toBitVec x.F ∗
        ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 32)) (dd + 32) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        NWalk s.regs.r14.toBitVec x.lim c ∗ OldCells s.regs.r14.toBitVec x.nst ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R))
    | .go c mw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 48#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (8 + (dd - 32))) (8 + (dd - 32)) ∗
        (s.regs.rbx.toBitVec ↦₆₄ᵣ* mw) ∗ FvRest x.F mw ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        NWalk s.regs.r14.toBitVec x.lim c ∗ OldCells s.regs.r14.toBitVec x.nst ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R)
    | .full e _ img' vi' c' => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.setWidth 64 e) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + (dd - 32))) (8 + (dd - 32)) ∗ FvRO t.regs.rdi.toBitVec x.F ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗
        NWalk s.regs.r14.toBitVec x.lim c' ∗ OldCells s.regs.r14.toBitVec x.nst ∗ ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ R)
  meas
    | .entry => fun _ => 3
    | .run .. => fun _ => 2
    | .go .. => fun _ => 1
    | .full .. => fun _ => 0

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RfvCode.code k)
    (hcl : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm dd x R ra t).Region (TopOut V dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hfok, hsi, hdec, hno2, hlim, hfam, h64, h80⟩, ⟨hacc, hvacc, ⟨hwN, hwG, hwK⟩, -⟩, hstk, hal, hdd⟩ := id hF
  have hno := hno2.num
  have hS := hacc.state
  rw [pre_eq]
  simp only [NWalk, NumCells]
  xrun hk
  ·
    have hnc : x.nst.n.num + 1 < 2 ^ 16 := raise_lt hno.num (by assumption)
    rw [numW_step] at *
    xcut (.run { x.nst.n with num := x.nst.n.num + 1 })
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF,
        Memo.start hno hnc fun k r h => Says.oldP (Nat.le_add_left _ _) hnc (Nat.lt_succ_self _) k r h⟩
    · simp only [NWalk, NumCells]
      xsep hm
  ·
    have hc : ¬ x.nst.n.num + 1 < 2 ^ 16 := raise_ge hno.num (by assumption)
    rw [numW_turn hno.num hc, grantC _ h80 hdd]
    xcallHe hcl with (⟨0, x.nst.n.old, x.nst.n.wn, x.nst.n.wk⟩ : NumSt) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ FvRO s.regs.rdi.toBitVec x.F ∗ OldCells s.regs.r14.toBitVec x.nst ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R
    case hd => decide
    case hmem =>
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NumCells]
      rw [sub8_8', show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => exact al8 hal
    case hdf => exact hdf
    case hargs => exact ⟨hno.len, hwG⟩
    case hacc => exact ⟨hS, hwN⟩
    case hstk =>
      show StackAt 64 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [sub8_8']
      exact stk_below hstk (by lia) hdd
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
      exact Runs.done (Or.inl (top_end ⟨GiveUp.exhausted, h14', h15', hdf', Kept.intro⟩ hm' (by xaf)))
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_pure fun hφ => ?_
      obtain ⟨-, -, -, hdi', hsi', -, -, htn⟩ := hφ
      simp only [afterCall] at hdi' hsi'
      rw [show (⟨0, x.nst.n.old, x.nst.n.wn, x.nst.n.wk⟩ : NumSt).cleared = x.nst.n.cleared from rfl]
      xrun hk
      xcut (.run x.nst.n.cleared)
      · exact ⟨rfl, hdi', hsi', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hF,
          Memo.cleared hno.wk htn fun k r h => Says.oldP (Nat.le_refl _) (by decide) (Nat.lt_succ_self _) k r h⟩
      · rw [hdi', grantC _ h80 hdd]
        simp only [NWalk]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_run {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RfvCode.code k)
    (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) :
    (cuts V dm dd x R ra t).Region (TopOut V dm dd x R ra t) (.run c) := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hsaved, hdf, hkept, hF, hB⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hfok, hsit, hdec, hno, hlim, hfam, h64, h80⟩, ⟨hacc, hvacc, hnacc⟩, hstk, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hW : WrOK (s.regs.rsp.toBitVec - 48#64) 48 := by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := 48) (n := 48) (by lia) (by lia)
  rw [grant7 _ h80 hdd]
  refine wpS_fvRO fun mw hof => ?_
  have hof' := hof
  obtain ⟨hml, hkw, hrd, hex⟩ := hof'
  xrun hk
  ·
    have ha : (mw.getD 0 0#64 == 0#64) = false := by assumption
    have hk0 : kindW x.F ≠ 0#64 := by
      intro h; rw [hkw, h] at ha; exact absurd ha (by decide)
    obtain ⟨hlv, hat⟩ := kind_ne hk0
    xcut (.go c mw)
    · exact ⟨by rw [hsp], hdi, hsi, h14, h15, hdf, hkept, hF, hB, hof, hlv, by decide, hat⟩
    · rw [hbx, hbp, h12, h13, hsi] at hm
      try rw [hdi] at hm
      try rw [hdi]
      xsep hm
  ·
    xend
    exact top_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
  ·
    have ha : mw.getD 0 0#64 = 0#64 := by assumption
    have hb : (mw.getD 3 0#64).toNat ≤ 65534 := by
      have h1 : (65534#64).ult (mw.getD 3 0#64) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1
      exact h1
    obtain ⟨ctx, prog, n, hFe⟩ := kind_zero (hkw ▸ ha)
    have hn : (mw.getD 3 0#64).toNat = n := by rw [hFe] at hex; exact hex
    have hlv : LevelOK x.F (mw.getD 3 0#64).toNat := by rw [hFe, hn]; exact Nat.le_refl n
    have hat : ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F (mw.getD 3 0#64).toNat = x.F := by rw [hFe, hn]; rfl
    xcut (.go c mw)
    · exact ⟨by rw [hsp], hdi, hsi, h14, h15, hdf, hkept, hF, hB, hof, hlv, hb, hat⟩
    · rw [hbx, hbp, h12, h13, hsi] at hm
      try rw [hdi] at hm
      try rw [hdi]
      xsep hm

theorem toNat_sub64 {r : BitVec 64} (h : 64 ≤ r.toNat) : (r - 48#64 - 16#64).toNat = r.toNat - 64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 8000000 in
theorem r_go {V : Tables2} {dm dd k kl : Nat} (hk : XInfixAt RfvCode.code k) (hleaf : XInfixAt leafCode kl)
    (hgo : MeetsW (goC V dm (dd - 32)) (RBack goRun (dd - 32)) (dd - 32) (Kraken.Labels.label! "ib_replace_fvars_go"))
    (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (mw : List (BitVec 64)) :
    (cuts V dm dd x R ra t).Region (TopOut V dm dd x R ra t) (.go c mw) := by
  xenter hk
  obtain ⟨hsp, hbx, hsi, h14, h15, hdf, hkept, hF, hmemo, hof, hlv, h12le, hat⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hfok, hsit, hdec, hno, hlim, hfam, h64, h80⟩, ⟨hacc, hvacc, hnacc, h532, h928, hwb⟩, hstk, hal, hdd⟩ := id hF
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 48#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = t.regs.rsi.toBitVec.toNat := by
    rw [hsi]; exact zext32 hsit
  obtain ⟨Z, eZ, eW⟩ := numCells_ents s.regs.r14.toBitVec c
  have hS := hacc.state
  rw [← h14] at hS
  have hwE : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS.sub 3908 4 (by lia)
  have hwD : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hS.sub 3920 8 (by lia)
  have hrD : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr hwD
  have hwP : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp, show t.regs.rsp.toBitVec - 48#64 - 8#64 = t.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackOK.wr hstk hdd (j := 56) (n := 8) (by lia) (by lia)
  have hR : RdOK (s.regs.rsp.toBitVec - 8#64) 64 := by
    rw [hsp, show t.regs.rsp.toBitVec - 48#64 - 8#64 = t.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackOK.rd hstk hdd (j := 56) (n := 64) (by lia) (by lia)
  simp only [NWalk]
  rw [eZ]
  xrun hk
  refine wpS_callDoor (D := 8 + (dd - 32)) ?htgt hgo (x := goArg x c)
    (W := LeftCells (ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat) s.regs.r14.toBitVec s.regs.r15.toBitVec s.regs.rbx.toBitVec (goArg x c))
    (F := ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ BitVec.setWidth 64 c.wk.ents) ∗
      OldCells s.regs.r14.toBitVec x.nst ∗ R)
    (Nat.le_refl _) (by lia) hleaf ?hX hwD ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case htgt => xtgt
  case hX =>
    rintro R' ra' t' st ⟨m', ra2, rfl⟩ ⟨g1, g2, g3, g4, -, g6⟩
    have e : ∀ u : MachineData, u.regs.r12 = s.regs.r12 → u.regs.rdi.toBitVec.toNat = t.regs.rsi.toBitVec.toNat →
        goRun (goArg x c) u = ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat := fun u h1 h2 => funext fun st0 => by
      show ConLecheX86.F2.Prove.F11.Replace.rfv (ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F u.regs.r12.toBitVec.toNat) u.regs.rdi.toBitVec.toNat st0 = _
      rw [h1, h2, hat]
    refine ⟨g1, g2, g3, g4, ?_⟩
    rw [e] at g6
    · exact g6
    · rfl
    · exact hrdi
  case hmem =>
    simp only [goC, RCells, NWalk, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [sub8_8, eW]
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (fvRO_close hof))))))
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok, hfok, hlv, h12le, ⟨setEnts_ok hmemo.ok _, hmemo.num, hmemo.pos, hmemo.first, hmemo.second⟩, hlim, ?_⟩, ?_, ?_⟩
    · intro hl
      have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 64 := by
        rw [sub8_8', hsp, toNat_sub64 h64]
      dsimp only at hl ⊢
      rw [e] at hl ⊢
      have := hfam (by lia)
      lia
    · rw [hrdi]; exact hsit
    · rw [hrdi]; exact hdec
  case hacc =>
    simp only [goC, RAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, hnacc⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [sub8_8', hsp, show t.regs.rsp.toBitVec - 48#64 - 16#64 = t.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact stk_below hstk (by lia) hdd
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (top_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
  case hret =>
    intro s' _
    simp only [goC]
    refine wpS_openE1 fun st' => wpS_openE1 fun img' => wpS_openE1 fun vi' => wpS_openE1 fun c' => wpS_pure1 fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo', hmk'⟩ := hφ
    obtain ⟨Z', eZ', eW'⟩ := numCells_ents s.regs.r14.toBitVec c'
    simp only [RCells, NWalk, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [eZ']
    have h16n : (s.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 64 := by
      rw [hsp, toNat_sub64 h64]
    xstep 2
    ·
      exfalso
      rename_i hz
      have h0 : s.regs.rsp.toBitVec - 16#64 = 0#64 := by simpa using hz
      rw [h0, BitVec.toNat_zero] at h16n
      have : t.regs.rsp.toBitVec.toNat = 64 := by lia
      lia
    xrun hk
    xend
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr'
    rw [hat, hrdi] at hrun
    refine top_ret st' img' vi' ⟨setEnts c' c.wk.ents, x.nst.gen, x.nst.wb, x.nst.ws⟩ hdd ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr', ⟨setEnts_ok hmemo'.ok _, hno.len, hno.fit, hno.stamps⟩, rfl⟩ ?_
    · show s.regs.rsp.toBitVec + 56#64 = _
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [ht, grant7p _ h80 hdd, ← h14, ← h15, ← hbx]
      simp only [TwoWalk, TwoCells]
      rw [eW']
      refine Satisfies.mono (?_ : _ ⊢ _) hm
      show _ ⊢ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ ra.toBitVec) ∗ _ ∗ ((_ ∗ _ ∗ (_ ∗ _ ∗ OldCells s.regs.r14.toBitVec x.nst ∗ _) ∗ _) ∗ _)
      xent
  case hback =>
    intro s2 b1 b2 b3 b4
    have hsp2 : s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by rw [b1]
    have g14 : s2.regs.r14 = s.regs.r14 := b2
    have g15 : s2.regs.r15 = s.regs.r15 := b3
    unfold LeftCells
    refine wpS_openE1 fun st' => wpS_openE1 fun img' => wpS_openE1 fun vi' => wpS_openE1 fun c' => wpS_pure1 fun hφ => ?_
    obtain ⟨hleft, hok', hvok', hvacc', hgr', hmemo', hmk'⟩ := hφ
    have hrD' : RdOK (s2.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hrD
    rw [show ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) = ((s2.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) by rw [g14]]
    xstep 2
    · xcut (.full c.wk.ents st' img' vi' c')
      · exact ⟨by rw [hsp2, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), g14.trans h14, g15.trans h15, b4, Kept.intro, hF, ⟨hleft, hok', hvok', by rw [← h14]; exact hvacc', hgr', hmemo'.ok⟩⟩
      · simp only [RCells, NWalk, Reg64s.get64] at hm ⊢
        rw [hsp2, g14, g15, ← hbx, show s.regs.rsp.toBitVec - 8#64 + 56#64 = s.regs.rsp.toBitVec + 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 8#64 + 48#64 = s.regs.rsp.toBitVec + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 8#64 + 40#64 = s.regs.rsp.toBitVec + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 8#64 + 32#64 = s.regs.rsp.toBitVec + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 8#64 + 24#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 8#64 + 16#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        rw [g14] at hm
        rw [← hbx] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RfvCode.code k)
    (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) (e : BitVec 32) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c' : NumSt) :
    (cuts V dm dd x R ra t).Region (TopOut V dm dd x R ra t) (.full e st' img' vi' c') := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hF, hL⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hfok, hsit, hdec, hno, hlim, hfam, h64, h80⟩, ⟨hacc, hvacc, hnacc, h532, h928, hwb⟩, hstk, hal, hdd⟩ := id hF
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hS := hacc.state
  rw [← h14] at hS
  have hwE : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS.sub 3908 4 (by lia)
  have hwM : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hS.sub 96 8 (by lia)
  have hrM : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr hwM
  have hR : RdOK s.regs.rsp.toBitVec 64 := by
    rw [hsp]
    exact StackOK.rd hstk hdd (j := 56) (n := 64) (by lia) (by lia)
  obtain ⟨Z, eZ, eZ'⟩ := numCells_two s.regs.r14.toBitVec c'
  simp only [NWalk]
  rw [eZ]
  xrun hk
  refine exit_runs fun m hm => Runs.done (Or.inl (Or.inr
    ⟨⟨st', img', vi', x.F, ⟨setMark (setEnts c' e) (c'.wk.mark - 1#64), x.nst.gen, x.nst.wb, x.nst.ws⟩, x.lim⟩, ⟨rfl, rfl, rfl, hL.grow, hL.left.run, rfl, rfl⟩, rfl, ?_, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_, ?_, ?_, ?_⟩))
  · apply UInt64.toBitVec_inj.mp
    show s.regs.rsp.toBitVec + 56#64 = _
    exact ht.symm
  · refine ConLecheX86.Prove.Kept.Tail.call_of_heap (by show (s.regs.rsp.toBitVec + 56#64).toNat % 16 = 8; rw [← ht]; exact hal) hdf (by lia) ?_
    simp only [rfvTopC, MachineData.noMem]
    rw [show s.regs.rsp.toBitVec + 56#64 = t.regs.rsp.toBitVec from ht.symm, ht, grant7q _ h80 hdd]
    simp only [TwoWalk, TwoCells]
    rw [eZ']
    refine Satisfies.mono (?_ : _ ⊢ _) hm
    show _ ⊢ ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ _ ∗ ((_ ∗ _ ∗ (_ ∗ _ ∗ OldCells s.regs.r14.toBitVec x.nst ∗ _) ∗ _) ∗ _)
    xent
  · refine ⟨hL.img, hL.vok, hfok.mono hL.left.ext, hsit, ConLecheX86.Link.isSome_decodeE_ext hL.left.ext hdec, ⟨setMark_ok (setEnts_ok hL.num _) _, hno.len, hno.fit, hno.stamps⟩, hlim, ?_, ?_, h80⟩
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec + 56#64).toNat → _
      show x.lim.toNat ≤ (s.regs.rsp.toBitVec + 56#64).toNat → (s.regs.rsp.toBitVec + 56#64).toNat + 48 + dm ≤ dd + x.lim.toNat
      rw [← ht]; exact hfam
    · show 64 ≤ (s.regs.rsp.toBitVec + 56#64).toNat
      rw [← ht]; exact h64
  · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∧ V.acc s.regs.r14.toBitVec vi' ∧ TwoAcc s.regs.r14.toBitVec _
    rw [h14, h15]
    exact ⟨StoreAcc2.of_geom hacc hL.grow.len hL.grow.tabs hL.grow.keep, hL.vacc, hnacc, h532, h928, hwb⟩
  · show StackAt (dd + 32) (s.regs.rsp.toBitVec + 56#64)
    rw [← ht]; exact hstk

/-! ## The door -/

theorem rfv_top_meets_code {k : Nat} (hk : XInfixAt RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : RfvCallees V dm) (hgo : MeetsW (goC V dm (dd - 32)) (RBack goRun (dd - 32)) (dd - 32) (Kraken.Labels.label! "ib_replace_fvars_go")) :
    MeetsW (rfvTopC V dm dd) (DoorB V dm dd) (dd + 32) (Kraken.Labels.label! "ib_replace_fvars__door") := by
  obtain ⟨kl, hleaf⟩ := hc.look.2
  rcases Nat.lt_or_ge (dd + 32) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk hc.clear x R ra t
      | .run c => r_run hk x R ra t c
      | .go c mw => r_go hk hleaf hgo x R ra t c mw
      | .full e st' img' vi' c' => r_full hk x R ra t e st' img' vi' c') .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hal, hdd⟩ hmem
  · exact MeetsW.of_large hdd _

end ConLecheX86.F2.Prove.F11.Rfv.TopM
