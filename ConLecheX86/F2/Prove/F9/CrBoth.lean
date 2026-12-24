import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.CrBSpec
import ConLecheX86.F2.Prove.Walk.TwoWays

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.F2.Prove.Walk (testP two_ways)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
open ConLecheX86.Prove.Exit (GiveUpAt)

variable [XHost]

def crTopBoth : Contract GArgs where
  pre x t := TopCells x.toCArgs x.gen x.aws x.f t.regs.rsp.toBitVec ∗ (NumCells x.S x.nst ∗ Top.CellD x.S)
  args x t := crTopX.args x t ∧ x.aws.length = aWords ∧ StampsLe x.gen x.aws ∧ x.A.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ m : NumSt × BitVec 32 × List (BitVec 64), ∃∗ f' : Nat,
    ⌜(NumOK m.1 ∧ f' ≤ x.f) ∧ m.2.2.length = aWords ∧ StampsLe m.2.1 m.2.2⌝ ∗ (TopCells x.toCArgs m.2.1 m.2.2 f' t.regs.rsp.toBitVec ∗ (NumCells x.S m.1 ∗ Top.CellD x.S))
  res := crTopX.res
  ends := crTopX.ends
  acc x t := crTopX.acc x t ∧ WrOK (x.S + 532#64) 4 ∧ RdOK (x.S + 928#64) 8 ∧ WrOK x.A (8 * aWords)

def OldCells (x : CArgs) (gen : BitVec 32) (aws : List (BitVec 64)) : SepProp := ((x.S + 532#64) ↦₃₂ gen) ∗ ((x.S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* aws)

omit [XHost] in
theorem both_cells (x : GArgs) (c : NumSt) (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) (r : BitVec 64) :
    TopCells x.toCArgs gen aws f r ∗ (NumCells x.S c ∗ Top.CellD x.S) = (CrCells x c f r ∗ Top.CellD x.S) ∗ OldCells x.toCArgs gen aws := by
  unfold TopCells CrCells OldCells
  generalize NumCells x.S c = N
  generalize Top.CellD x.S = D
  ac_rfl

theorem both_of_old {e : Int64} (h : B.crTopX.Meets 0 e) : crTopBoth.Meets 0 e := by
  refine Contract.Meets.refine h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b1, b2, b3, -⟩ := hargs
  obtain ⟨⟨c1, c2, c3, c4, -, c6⟩, d1, d2, d3⟩ := hacc
  refine ⟨x.toCArgs, NumCells x.S x.nst ∗ Top.CellD x.S, entails_refl _, ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, a10, a11, b3, a12, a13⟩, ⟨c1, c2, c3, c4, d1, d2, d3, c6⟩, ?_, fun _ hr => hr, fun _ _ he => he⟩
  intro s
  rintro _ ⟨h1, h2, hd, rfl, ⟨g, aw, f, hh⟩, hT⟩
  dsimp only at hh
  rw [pure_sepConj] at hh
  refine ⟨(x.nst, g, aw), f, ?_⟩
  show (⌜_⌝ ∗ _).holds _
  rw [pure_sepConj]
  exact ⟨⟨⟨a9, hh.1.2.2⟩, hh.1.1, hh.1.2.1⟩, h1, h2, hd, rfl, hh.2, hT⟩

theorem both_of_door {e : Int64} (h : MeetsW Top.crTopD Top.BackD 0 e) (hB : B.crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve_b")) : crTopBoth.Meets 0 e := by
  have hw : MeetsW crTopBoth (fun x R ra t st => Top.BackD x (OldCells x.toCArgs x.gen x.aws ∗ R) ra t st) 0 e := by
    refine MeetsW.refine h ?_
    intro x t _ _ hargs hacc _
    refine ⟨x, OldCells x.toCArgs x.gen x.aws, Entails.of_eq (both_cells x x.nst x.gen x.aws x.f _), ⟨hargs.1, hargs.2.2.2.2⟩, hacc.1, ?_, fun _ hr => hr, fun _ _ he => he, fun _ _ hx => hx⟩
    intro s
    rintro _ ⟨h1, h2, hd, rfl, ⟨c, f, hh⟩, hT⟩
    dsimp only at hh
    rw [pure_sepConj] at hh
    refine ⟨(c, x.gen, x.aws), f, ?_⟩
    show (⌜_⌝ ∗ _).holds _
    rw [pure_sepConj]
    exact ⟨⟨hh.1, hargs.2.1, hargs.2.2.1⟩, Entails.of_eq (both_cells x c x.gen x.aws f _).symm _ ⟨h1, h2, hd, rfl, hh.2, hT⟩⟩
  refine hw.meets ?_
  intro x R ra t hargs hacc hstk st hX
  obtain ⟨hpc, hal, hrsp, hrdi, hsv, hdf, hkept, c, f, hno, hf, hm⟩ := hX
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b1, b2, b3, b4⟩ := hargs
  obtain ⟨⟨c1, c2, c3, c4, -, c6⟩, d1, d2, d3⟩ := hacc
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hsv
  let y : CArgs := { x.toCArgs with f := f }
  rw [hpc]
  refine ent_exitS_tail hB (x := y) (R := (NumCells x.S c ∗ Top.CellD x.S) ∗ R) (ra := ra) (s := st.data)
    (P := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (CrCells x c f t.regs.rsp.toBitVec ∗ (Top.CellD x.S ∗ (OldCells x.toCArgs x.gen x.aws ∗ R)))) (by decide) ?_ (by rw [hrsp]; exact hal) hdf
    ?_ ?_ ?_ ?_ st.data.dmem hm
  · rw [hrsp, memRegion_zero, emp_sepConj]
    refine sepConj_mono_right ?_
    show _ ⊢ TopCells x.toCArgs x.gen x.aws f st.data.regs.rsp.toBitVec ∗ ((NumCells x.S c ∗ Top.CellD x.S) ∗ R)
    rw [hrsp]
    refine Entails.of_eq ?_
    rw [← sepConj_assoc (TopCells _ _ _ _ _) _ R, both_cells]
    simp only [sepConj_assoc]
  · refine ⟨?_, ?_, ?_, a4, a5, a6, a7, a8, b1, b2, a10, ?_, b3, Nat.lt_of_le_of_lt hf a12, a13⟩
    · show st.data.regs.r14.toBitVec = x.S; rw [v5]; exact a1
    · show st.data.regs.r15.toBitVec = x.B; rw [v6]; exact a2
    · show st.data.regs.rdi.toBitVec.toNat = x.h; rw [hrdi]; exact a3
    · show x.lo.toNat + 32 ≤ st.data.regs.rsp.toBitVec.toNat; rw [hrsp]; exact a11
  · refine ⟨c1, c2, c3, c4, d1, d2, d3, ?_⟩
    show StackArea x.lo st.data.regs.rsp.toBitVec
    rw [hrsp]; exact c6
  · show StackAt 0 st.data.regs.rsp.toBitVec
    rw [hrsp]; exact hstk
  · intro m st' _ hout
    rcases hout with ⟨hpc', ⟨h1, h2, ⟨w1, w2, w3, w4, w5, w6⟩, hm'⟩, hk', hres⟩ | ⟨hend, hm'⟩
    · refine Or.inl ⟨hpc', ⟨h1.trans (by rw [show ({ st.data with dmem := m } : MachineData).regs.rsp = t.regs.rsp from hrsp]), h2,
        ⟨w1.trans v1, w2.trans v2, w3.trans v3, w4.trans v4, w5.trans v5, w6.trans v6⟩, ?_⟩, Kept.intro, hres⟩
      rw [show ({ st.data with dmem := m } : MachineData).regs.rsp = t.regs.rsp from hrsp] at hm'
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h' => h') (fun _ h' => Satisfies.mono ?_ h') h) hm'
      refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left ?_)
      rintro _ ⟨g1, g2, hd, rfl, ⟨gen, aw, f', hh⟩, hT⟩
      dsimp only at hh
      rw [pure_sepConj] at hh
      refine ⟨(c, gen, aw), f', ?_⟩
      show (⌜_⌝ ∗ _).holds _
      rw [pure_sepConj]
      refine ⟨⟨⟨hno, Nat.le_trans hh.1.2.2 hf⟩, hh.1.1, hh.1.2.1⟩, g1, g2, hd, rfl, ?_, hT⟩
      have h3 := hh.2
      rw [show ({ st.data with dmem := m } : MachineData).noMem.regs.rsp = t.regs.rsp from hrsp] at h3
      exact h3
    · refine Or.inr ⟨⟨GiveUpAt.trans (t := t.noMem) hend.1 v5 v6 Kept.intro, hend.2⟩, Satisfies.mono ?_ hm'⟩
      rw [← sepConj_assoc]
      exact sepConj_mono_left (entails_anyHeap _)

theorem both_two {k : Nat} (hk : XInfixAt (testP "consts_resolve" "consts_resolve_b" "consts_resolve__door") k) (hA : MeetsW Top.crTopD Top.BackD 0 (Kraken.Labels.label! "consts_resolve__door"))
    (hB : B.crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve_b")) : crTopBoth.Meets 0 (Kraken.Labels.label! "consts_resolve") := by
  refine two_ways hk ⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun x t h => ?_) (fun x t h hc => ?_)
    (both_of_door hA hB) (both_of_old hB)
  · rw [show t.regs.r14.toBitVec = x.S from h.1.1]
    have r : ∀ {A P C F : SepProp}, P = (C ∗ F) → (A ∗ P) = (C ∗ (A ∗ F)) := fun h => by rw [h, sepConj_left_comm]
    have l : ∀ {A P C F : SepProp}, P = (C ∗ F) → (P ∗ A) = (C ∗ (F ∗ A)) := fun h => by rw [h, sepConj_assoc]
    obtain ⟨Z, hZ⟩ : ∃ Z : SepProp, NumCells x.S x.nst = ((x.S + 96#64) ↦₆₄ x.nst.wk.mark) ∗ Z := by
      rw [NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
      exact ⟨_, r (r (r (r (l (r (r rfl))))))⟩
    exact ⟨_, _, Entails.of_eq (r (l hZ))⟩
  · rw [show t.regs.r14.toBitVec = x.S from h.1.1]
    exact RdOK.of_wr (hc.1.1.state.sub 96 8 (by decide))

end ConLecheX86.F2.Prove.F9.Cr
