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

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

variable [XHost]

/-! ## The induction on the reservation -/

/-- **The three functions of the cycle at every reservation**, from the step at each reservation `dd` given all
smaller ones. -/
theorem rfv_induct {V : Tables2} {dm : Nat}
    (h : ∀ dd, RBelow V dm dd → (goC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_fvars_go") ∧
      (fvAtC V dm dd).Meets dd (Kraken.Labels.label! "ib_fv_map_at") ∧
      (holeC V dm dd).Meets dd (Kraken.Labels.label! "ib_nest_hole_img")) :
    ∀ dd, (goC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_fvars_go") ∧
      (fvAtC V dm dd).Meets dd (Kraken.Labels.label! "ib_fv_map_at") ∧
      (holeC V dm dd).Meets dd (Kraken.Labels.label! "ib_nest_hole_img") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact h dd (fun dd' h' => ih dd' h')

/-! ## The statement -/

theorem pre_eq (V : Tables2) (dm dd : Nat) (x : TA V) (t : MachineData) :
    (rfvTopC V dm dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗
      FvRO t.regs.rdi.toBitVec x.F) := rfl

theorem walkCells_eq (S lim : BitVec 64) (g : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) :
    WalkCells S lim g wbase ws =
      (((S + 56#64) ↦₆₄ lim) ∗ ((S + 532#64) ↦₃₂ g) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)) := rfl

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

theorem top_end {V : Tables2} {dm dd : Nat} {x : TA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (rfvTopC V dm dd).Outcome (dd + 32) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

theorem top_ret {V : Tables2} {dm dd : Nat} {x : TA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (hd : dd + 32 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ rfvKind → LiveFrom k x.gen x.ws gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 32)) (dd + 32) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ FvRO t.regs.rdi.toBitVec x.F) ∗ R)) :
    (rfvTopC V dm dd).Outcome (dd + 32) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro hres)))))

/-! ## The cut table -/

inductive Cut | entry | run (g : BitVec 32) (ws : List (BitVec 64))
  | go (g : BitVec 32) (ws : List (BitVec 64)) (mw : List (BitVec 64))

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (dm dd : Nat) (x : TA V) (t : MachineData) : Prop :=
  t.df = false ∧ (rfvTopC V dm dd).args x t ∧ (rfvTopC V dm dd).acc x t ∧ StackOK (dd + 32) t ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd + 32 < 2 ^ 64

/-- The walk's memo at the cut's generation and area (after walk_begin). -/
def Begun {V : Tables2} (x : TA V) (g : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ws.length = aWords ∧ MemoOK (RfvP x.F x.st) rfvKind g ws ∧ StampsLe g ws ∧
    ∀ k, k < 16 → k ≠ rfvKind → LiveFrom k x.gen x.ws g ws

def cuts (V : Tables2) (dm dd : Nat) (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_replace_fvars"
    | .run .. => "ib_replace_fvars__run"
    | .go .. => "ib_replace_fvars__go"
  pre
    | .entry => fun s => s = t ∧ TFacts V dm dd x t
    | .run g ws => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ TFacts V dm dd x t ∧ Begun x g ws
    | .go g ws mw => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧ s.regs.rbx = t.regs.rdi ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
        s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ TFacts V dm dd x t ∧ Begun x g ws ∧
        OpenF s.regs.rbx.toBitVec x.F mw ∧ LevelOK x.F s.regs.r12.toBitVec.toNat ∧
        s.regs.r12.toBitVec.toNat < 2 ^ 32 ∧ ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F s.regs.r12.toBitVec.toNat = x.F
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 32)) (dd + 32) ∗
        ((rfvTopC V dm dd).pre x t.noMem ∗ R))
    | .run g ws => fun s => SepProp.Satisfies (FvRO s.regs.rdi.toBitVec x.F ∗
        ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ g) ∗
        ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws) ∗ R))
    | .go g ws mw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dd) dd ∗
        (s.regs.rbx.toBitVec ↦₆₄ᵣ* mw) ∗ FvRest x.F mw ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ g) ∗
        ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws) ∗ R)
  meas
    | .entry => fun _ => 2
    | .run .. => fun _ => 1
    | .go .. => fun _ => 0

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RfvCode.code k)
    (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm dd x R ra t).Region ((rfvTopC V dm dd).Outcome (dd + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hfok, hsi, hdec, hlen, hwb, hsl, hlim, hfam, h32⟩,
    ⟨hacc, hvacc, h56, h532, h928, hwacc⟩, hstk, hal, hdd⟩ := id hF
  rw [pre_eq, walkCells_eq, grant5 _ hdd]
  xrun hk
  ·
    have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = false := by assumption
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at h4; lia
    have hb := memo_bump hsl hnc
    xcut (.run (x.gen + 1#32) x.ws)
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF, hlen,
        hb.1 _ rfvKind (by decide), hb.2.1, fun k hk _ => LiveFrom.bump hk hsl hnc⟩
    · xsep hm
  ·
    have hwr := memo_wrap hlen
    xcallHe hw with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ FvRO s.regs.rdi.toBitVec x.F ∗ R
    case hd => lia
    case hmem =>
      simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj]
      rw [sub8_8']
      xent
    case hal => exact al8 hal
    case hdf => exact hdf
    case hargs => exact ⟨hlen, hwb⟩
    case hacc => exact ⟨hwacc, h532, h928⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [sub8_8']
      exact stk_below hstk (by lia) hdd
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', hsi', -, -, -, -⟩ := hres
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hdi' hsi'
      simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
      xrun hk
      xcut (.run 1#32 (clearStamps x.ws))
      · exact ⟨rfl, hdi', hsi', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hF,
          (length_clearStamps _).trans hlen, hwr.1 _ rfvKind (by decide), hwr.2.1,
          fun k hk _ => LiveFrom.wrap hk hlen⟩
      · rw [hdi']
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_run {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RfvCode.code k)
    (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (cuts V dm dd x R ra t).Region ((rfvTopC V dm dd).Outcome (dd + 32) x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hsaved, hdf, hkept, hF, hB⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hfok, hsit, hdec, hlen, hwb, hsl, hlim, hfam, h32⟩,
    ⟨hacc, hvacc, h56, h532, h928, hwacc⟩, hstk, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := 8) (n := 8) (by lia) (by lia)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := 16) (n := 8) (by lia) (by lia)
  refine wpS_fvRO fun mw hof => ?_
  have hof' := hof
  obtain ⟨hml, hkw, hrd, hex⟩ := hof'
  xrun hk
  ·
    have ha : (mw.getD 0 0#64 == 0#64) = false := by assumption
    have hk0 : kindW x.F ≠ 0#64 := by
      intro h; rw [hkw, h] at ha; exact absurd ha (by decide)
    obtain ⟨hlv, hat⟩ := kind_ne hk0
    xcut (.go g ws mw)
    · exact ⟨by rw [hsp], hdi, hsi, hbp, h13, h14, h15, hdf, hkept, hF, hB, hof, hlv, by decide, hat⟩
    · rw [hbx, h12] at hm
      xsep hm
  ·
    xend
    exact top_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
  ·
    have ha : mw.getD 0 0#64 = 0#64 := by assumption
    have hb : mw.getD 3 0#64 >>> 32 = 0#64 := by assumption
    obtain ⟨ctx, prog, n, hFe⟩ := kind_zero (hkw ▸ ha)
    have hn : (mw.getD 3 0#64).toNat = n := by rw [hFe] at hex; exact hex
    have hlv : LevelOK x.F (mw.getD 3 0#64).toNat := by rw [hFe, hn]; exact Nat.le_refl n
    have hat : ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F (mw.getD 3 0#64).toNat = x.F := by rw [hFe, hn]; rfl
    xcut (.go g ws mw)
    · exact ⟨by rw [hsp], hdi, hsi, hbp, h13, h14, h15, hdf, hkept, hF, hB, hof, hlv, lt32_of_shr hb, hat⟩
    · rw [hbx, h12] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_go {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RfvCode.code k)
    (hgo : (goC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_fvars_go"))
    (x : TA V) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws mw : List (BitVec 64)) :
    (cuts V dm dd x R ra t).Region ((rfvTopC V dm dd).Outcome (dd + 32) x R ra t) (.go g ws mw) := by
  xenter hk
  obtain ⟨hsp, hbx, hsi, hbp, h13, h14, h15, hdf, hkept, hF, hB, hof, hlv, h12lt, hat⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hfok, hsit, hdec, hlen, hwb, hsl, hlim, hfam, h32⟩,
    ⟨hacc, hvacc, h56, h532, h928, hwacc⟩, hstk, hal, hdd⟩ := id hF
  obtain ⟨hwl, hmemo, hsg, hlive⟩ := id hB
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hsp, add16]
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = t.regs.rsi.toBitVec.toNat := by
    rw [hsi]; exact zext32 hsit
  xrun hk
  xcallHe hgo with (⟨x.st, x.img, x.vi, x.F, ws, x.wbase, g, x.lim⟩ : RA V) (frame := Fg)
  case Fg =>
    exact ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R
  case hd => lia
  case hmem =>
    simp only [goC, RCells, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [sub8_8']
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (fvRO_close hof)))))))
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    rw [hsp]; exact al8 (al16 hal)
  case hdf => exact hdf
  case hargs =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok, hfok, hlv, h12lt, hwl, hwb, hmemo, hsg, hlim, ?_⟩, ?_, ?_⟩
    · intro hl
      have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
        rw [hsp, sub_call32, toNat_sub32 h32]
      dsimp only at hl ⊢
      rw [e] at hl ⊢
      have := hfam (by lia)
      lia
    · rw [hrdi]; exact hsit
    · rw [hrdi]; exact hdec
  case hacc =>
    simp only [goC, RAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, h56, h532, h928, hwacc⟩
  case hstk =>
    show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [hsp, sub_call32]
    exact stk_below hstk (by lia) hdd
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (top_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
  case hret =>
    intro s' _
    simp only [goC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun ws' =>
      wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hst', hlive'⟩ := hφ
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact StackOK.rd hstk hdd (j := 16) (n := 8) (by lia) (by lia)
    have hr8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by
      rw [hsp, sub16_add8]; exact StackOK.rd hstk hdd (j := 8) (n := 8) (by lia) (by lia)
    have hr16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := by
      rw [← ht]; exact StackOK.ret hstk hdd
    xrun hk
    xend
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr' hst' hlive'
    rw [hat, hrdi] at hrun
    refine top_ret st' img' vi' g ws' hdd ?_ rfl ⟨rfl, hbp, rfl, h13, h14, h15⟩ hkept
      ⟨hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr', hlen', hst',
        fun k hk' hne => (hlive k hk' hne).trans (hlive' k hk' hne)⟩ ?_
    · show s.regs.rsp.toBitVec + 24#64 = _
      rw [ht, p24]
    · rw [ht, grant5 _ hdd, p16_8, p16_16, p16_24, p16_32, ← h14, ← h15, ← hbx]
      simp only [RCells, WalkCells] at hm
      replace hm := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
      simp only [WalkCells]
      xsep hm

/-! ## The top -/

/-- **`ib_replace_fvars` meets `rfvTopC`** (its last argument fact `32 ≤ rsp` is needed:
without it the statement is false, see the module header). -/
theorem rfv_top_meets_code {k : Nat} (hk : XInfixAt RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : RfvCallees V dm) (hgo : (goC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_fvars_go")) :
    (rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars") := by
  rcases Nat.lt_or_ge (dd + 32) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk hc.wrap x R ra t
      | .run g ws => r_run hk x R ra t g ws
      | .go g ws mw => r_go hk hgo x R ra t g ws mw) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hal, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.F11.Rfv.TopM
