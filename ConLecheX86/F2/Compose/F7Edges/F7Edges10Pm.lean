import ConLecheX86Text.Version14
import ConLecheX86.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-! ## The model side -/

theorem pgCode_bdec {v : Nat} (h : v ≤ 2) : ConLecheX86.F2.Prove.F7.DefeqC.pgCode (bdec v) = v := by
  rcases Nat.eq_zero_or_pos v with rfl | h1
  · rfl
  · rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl
    · rfl
    · rfl

/-! ## The knot's memory with the PAIR and the tower in front -/

def pgFrame (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64) (φ : Nat) (M : SepProp) : SepProp :=
  StoreCells2 B S x.img ∗ XCells S (K.xi x.kept) ∗ LGCells S (K.li x.kept) ∗
    T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    K.rest S B x.kept ∗ ConLecheX86.Prove.F7.LimitCell S lim ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗ M

/-- The knot's memory at `pm_get`, reordered: the PAIR's cells and the tower word in front. -/
theorem pre_pg (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64) (φ : Nat) (e : Bool) (M : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ M) =
      ((PairCells S (K.pi x.kept) ∗ ConLecheX86.Prove.Kept.TowerCell S e) ∗ pgFrame K S B x lim φ M) := by
  unfold ConLecheX86.F2.Prove.F7.KCells ConLecheX86.Prove.F7.KnotWords pgFrame
  rw [K.cells]
  show _ = ((PairCells S (K.pi x.kept) ∗ ConLecheX86.Prove.F7.TowerCell S e) ∗ _)
  rw [emp_sepConj]
  ac_rfl

/-! ## The bridge -/

theorem pmGetK_of_meets (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (nd : Nat)
    (h : ConLecheX86.Prove.Kept.PmGet.pmGetC.Meets 0 (Kraken.Labels.label! "pm_get")) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK V nd).Meets 0 (Kraken.Labels.label! "pm_get") := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi2, hla, hlb⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨hane, -, -, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hla
  obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlb
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, -⟩ := hacc
  obtain ⟨-, -, hpb⟩ := K.acc hka
  have hkr := K.krel hkept
  have hval := hkr.pair.get (by omega) ha32 hb32 y.e
  refine ⟨⟨K.pi y.x.kept, y.e, y.a.a, y.a.b⟩,
    pgFrame K y.S y.B y.x y.lim y.φ (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)), ?_,
    ⟨hkr.pair.ok, hdi, ha32, by rw [hsi2]; exact Nat.mod_eq_of_lt hb32⟩,
    ⟨by rw [h14]; exact RdOK.of_wr hS, RdOK.of_wr hpb.1⟩, ?_,
    fun _ h => h, fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (PairCells t.noMem.regs.r14.toBitVec (K.pi y.x.kept) ∗
        ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e) ∗ _
    rw [h14, pre_pg K]
    exact SepProp.entails_refl _
  · intro s
    show (⌜s.regs.rax.toBitVec.toNat = (K.pi y.x.kept).get y.e y.a.a y.a.b⌝ ∗
      (PairCells t.noMem.regs.r14.toBitVec (K.pi y.x.kept) ∗
        ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e)) ∗ _ ⊢ _
    rw [h14, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right (y.σ.getB y.e (y.a.a, y.a.b)) (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨rfl, ?_, hrep,
      ConLecheX86.F2.Compose.Bridge.Kept.kgeom_refl _, ConLecheX86.Compose.Bridge.Kept.ext_refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show s.regs.rax.toBitVec.toNat = ConLecheX86.F2.Prove.F7.DefeqC.pgCode (y.σ.getB y.e (y.a.a, y.a.b))
      rw [hr, ← hval, pgCode_bdec (ConLecheX86.Compose.F7Edges10.pair_get_le_two hkr.pair (by omega) ha32 hb32 y.e)]
    · rw [pre_pg K]
      exact SepProp.entails_refl _

theorem pmGetK_meets_f2 (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pm_get k) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK V nd).Meets 0 (Kraken.Labels.label! "pm_get") :=
  pmGetK_of_meets K nd (ConLecheX86.F2.Prove.Kept.PmGet.pm_get_meets_f2 hk)

end ConLecheX86.F2.Compose.F7Edges10
